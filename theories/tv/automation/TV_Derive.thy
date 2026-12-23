theory TV_Derive
imports "RustLight_TV_Direct.TV_Certificate" "RustLight_TV_Direct.TV_Box_Ownership"
begin
text \<open>The configured field encodings must themselves have a proved ownership law.
  Only direct recursion via Box is generated. The recursor and its equations
  are obtained from Isabelle's datatype package.\<close>

ML \<open>
structure TV_Derive =
struct
type field = {source:typ,rust:term,encoding:term,law:thm}
val bit = {source= @{typ bool},rust= @{term TyBool},encoding= @{term bit_shape},law= @{thm bit_exclusive}}
fun get (known:field list) T = case find_first (fn {source,...} => source = T) known of
  SOME item => item | NONE => error "missing non-recursive field representation"
fun info ctxt (Type (name,params)) =
 let
  val sugar = case BNF_FP_Def_Sugar.fp_sugar_of ctxt name of
    SOME value => value | NONE => error ("not a registered datatype: " ^ name)
  val ctrs = #ctrs (#ctr_sugar (#fp_ctr_sugar sugar))
  val data = case #fp_co_induct_sugar sugar of SOME value => value
    | NONE => error ("no recursor: " ^ name)
  val recursor = #co_rec data
  fun fields (Const (name,ty)) =
    let val (args,result) = strip_type ty
        val (_,ps) = dest_Type result
    in (Long_Name.base_name name, map (Term.typ_subst_atomic (ps ~~ params)) args) end
   | fields _ = error "bad constructor"
 in (map fields ctrs,recursor,#co_rec_thms data) end
 | info _ _ = error "concrete datatype expected"

fun adt path args = Envir.beta_norm
  (@{term "\<lambda>p ts. TyAdt (PathRef p (Some p)) ts"} $ path $ HOLogic.mk_list @{typ ty} args)

fun encoding T owner known ((_,fields),tag) =
 let
  val xs = map_index (fn (i,ty) => Free ("arg" ^ string_of_int i,ty)) fields
  fun select (x,(k,subs,parts)) =
   if fastype_of x = T then
    let val child = Free ("sub" ^ string_of_int k,@{typ shape})
    in (k+1,child::subs,(@{term unique_box} $ child)::parts) end
   else (k,subs,(#encoding (get known (fastype_of x)) $ x)::parts)
  val (_,subs,parts) = fold (fn x => fn acc => select (x,acc)) xs (0,[],[])
  val body = @{term unique_ctor} $ owner $ tag $ HOLogic.mk_list @{typ shape} (rev parts)
 in fold_rev Term.lambda (xs @ rev subs) body end

fun derive name (T as Type (_,params)) owner ids (known:field list) ctxt =
 let
  val (spec,recursor,eqs) = info ctxt T
  val _ = if length ids = length spec andalso not (has_duplicates (op aconv) ids) then ()
     else error "constructor count or identity mismatch"
  val ty = adt owner (map (#rust o get known) params)
  val bodies = map (encoding T owner known) (spec ~~ ids)
  val recursor' = Const (fst (dest_Const recursor), fold_rev (curry (op -->)) (map fastype_of bodies) (T --> @{typ shape}))
  val rhs = list_comb (recursor',bodies)
  val ((enc,(_,def)),ctxt') = Local_Theory.define ((Binding.name name,NoSyn),
        ((Binding.name (name ^ "_def"),[]),rhs)) ctxt
  val x = Free ("candidate",T)
  val prop = HOLogic.mk_Trueprop (Envir.beta_norm
     (@{term "\<lambda>(P::shape). exclusive_shape P"} $ (enc $ x)))
  val laws = map #law known
  val _ = TV_Certificate.symbolic (Proof_Context.export ctxt (Proof_Context.init_global (Proof_Context.theory_of ctxt)) laws)
  val proof = Timeout.apply (Time.fromSeconds 120) (fn () => Goal.prove ctxt' ["candidate"] [] prop (fn {context,...} =>
    let val ss = put_simpset HOL_basic_ss context addsimps
         (def :: eqs @ laws @ @{thms ctor_exclusive box_exclusive list_all_simps simp_thms})
    in Induct.induct_tac context true [[SOME (NONE,(x,false))]] [] [] NONE [] 1
       THEN ALLGOALS (asm_full_simp_tac ss) end)) ()
  val _ = TV_Certificate.symbolic (Proof_Context.export ctxt' (Proof_Context.init_global (Proof_Context.theory_of ctxt')) [proof])
  val ((_,proofs),ctxt'') = Local_Theory.note ((Binding.name (name ^ "_exclusive"),[]),[proof]) ctxt'
  val law = the_single proofs
  val _ = writeln (space_implode "\t" ["DERIVED",name,Syntax.string_of_typ ctxt T,
      string_of_int (length spec),string_of_int (length (filter (fn t => t=T) (maps snd spec))),
      Thm.string_of_thm ctxt'' law])
 in ({source=T,rust=ty,encoding=enc,law=law},ctxt'') end
 | derive _ _ _ _ _ _ = error "concrete source datatype required"
end
\<close>
end
