theory TV_Derive_Link
imports TV_Derive
begin

definition enum_layout where
 "enum_layout g p ty labels fieldss \<longleftrightarrow>
   length labels = length fieldss \<and> distinct labels \<and>
   (case map_of (adt_table g) p of
      Some (IEnum _ _ _ _ _ variants) \<Rightarrow> map fst variants = labels
    | _ \<Rightarrow> False) \<and>
   list_all (\<lambda>(n,ts).
      (case ctor_for g (p @ [n]) ty of
         Some (FUnit,us,t) \<Rightarrow> ts=[] \<and> us=[] \<and> t=ty
       | Some (FTuple _,us,t) \<Rightarrow> ts\<noteq>[] \<and> us=ts \<and> t=ty
       | _ \<Rightarrow> False)) (zip labels fieldss)"

ML \<open>
structure TV_Derive_Link =
struct
open TV_Derive
fun camel name =
  let fun upper word = String.implode (Char.toUpper (String.sub (word,0)) :: tl (String.explode word))
  in space_implode "" (map upper (space_explode "_" (Long_Name.base_name name))) end

(* An outer datatype can use independently verified representations for
   non-recursive fields. Keep the type table and the ownership laws in sync. *)
fun setup_with (fields:field list) env module specs ctxt =
 let
  val initial = bit :: fields
  val _ = if has_duplicates (op =) (map #source initial @ map snd specs)
          then error "Duplicate source type in field or datatype registration" else ()
  val _ = if null specs orelse has_duplicates (op =) (map fst specs) orelse
               has_duplicates (op =) (map snd specs)
          then error "Expected distinct representation names and source types" else ()
  val g = Syntax.read_term ctxt env
  fun symbols (name,T) = let
     val (constructors,_,_) = info ctxt T
     val typename = camel (fst (dest_Type T))
   in (name,T,module :: typename :: map fst constructors) end
  val requests = map symbols specs
  val names = map (fn (_,_,ns) => HOLogic.mk_list @{typ string} (map HOLogic.mk_string ns)) requests
  val lookup = @{term "\<lambda>(g::genv) rows. map (\<lambda>ns.
    map (\<lambda>n. the (lookup_symbol (symbols g) (source_bytes n))) ns) rows"}
  val all = HOLogic.mk_list @{typ "string list"} names
  val ids = HOLogic.dest_list (Code_Evaluation.dynamic_value_strict ctxt (lookup $ g $ all))
  fun compile (((name,T as Type (_,params),_),names),row) (known,valid) =
   let fun previous t = case AList.lookup (op =) known t of SOME u => u | NONE => error ("unregistered field type " ^ Syntax.string_of_typ ctxt t)
       val (cases,_,_) = info ctxt T
       val (p,tags) = chop 2 (HOLogic.dest_list row)
       val owner = HOLogic.mk_list @{typ sym_id} p
       val ty = adt owner (map previous params)
       fun rust_type t = if t=T then @{term TyBox} $ ty else previous t
       fun args (_,fields) = HOLogic.mk_list @{typ ty} (map rust_type fields)
       val eq = @{term "\<lambda>(g::genv) ns is. map (\<lambda>n. lookup_symbol (symbols g) (source_bytes n)) ns = map Some is"}
          $ g $ names $ row
       val layout = @{term enum_layout} $ g $ owner $ ty $ HOLogic.mk_list @{typ sym_id} tags
           $ HOLogic.mk_list @{typ "ty list"} (map args cases)
       val data = (T,ty)
   in (data::known,(name,T,owner,tags,HOLogic.mk_conj (eq,layout))::valid) end
    | compile _ _ = error "not a datatype"
  val (_,backwards) = fold compile ((requests ~~ names) ~~ ids) (map (fn f => (#source f,#rust f)) initial,[])
  val verified = rev backwards
  val proposition = HOLogic.mk_Trueprop
    (foldr1 HOLogic.mk_conj (@{term check_definitions} $ g :: map #5 verified)) |> Envir.beta_norm
  val cert = Goal.prove ctxt [] [] proposition (fn {context,...} =>
     CONVERSION (Code_Runtime.dynamic_holds_conv context) 1 THEN resolve_tac context [@{thm TrueI}] 1)
  val _ = writeln ("LAYOUT " ^ Thm.string_of_thm ctxt cert)
  val (_,base) = Local_Theory.note ((Binding.name "verified_layout",[]),[cert]) ctxt
  fun introduce (name,T,owner,tags,_) (known,ctxt) =
    let val (value,next) = derive name T owner tags known ctxt in (value::known,next) end
 in snd (fold introduce verified (initial,base)) end

fun setup env module specs ctxt = setup_with [] env module specs ctxt
end
\<close>
end
