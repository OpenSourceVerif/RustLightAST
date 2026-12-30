(* Generate ground judgments and quantified families. No tactic or proof oracle is used here. *)
structure TV_Goals =
struct
(* Register the projection from the active code_abstype certificate. It
   provides the source representation. All structurally legal Rust payloads
   remain in the target scope, including noncanonical public constructors. *)
structure Projections = Theory_Data
(
  type T = string Symtab.table
  val empty = Symtab.empty
  val merge = Symtab.merge (op =)
)
fun projections thy =
  Code.abstype_interpretation (fn (_,(_, {abstractor=(abs,_),projection,...})) =>
    Projections.map (Symtab.update (abs,projection))) thy |> Projections.get

exception Unsupported of string
fun check b msg = if b then () else error msg
fun digest t = SHA1.rep (SHA1.digest t)
fun rows p = map (space_explode "\t") (File.read_lines p)
fun one p = the_single (rows p)
fun output p fields = File.append p (space_implode "\t" fields ^ "\n")
fun path ns = HOLogic.mk_list @{typ string} (map HOLogic.mk_string (space_explode "::" ns))
val shapeT = @{typ shape}
val argsT = @{typ p4_args}
val shapes = HOLogic.mk_list shapeT
fun ctor ge name tag fields = @{term p4_ctor} $ ge $ path name $ HOLogic.mk_string tag $ shapes fields
fun exact v = @{term p4_exact} $ v
fun wrap ge name w = ctor ge name (List.last (space_explode "::" name)) [w]
fun int_of T x =
  if T = @{typ nat} then @{term "int :: nat => int"} $ x
  else if T = @{typ int} then x
  else if T = @{typ integer} then @{term int_of_integer} $ x
  else raise Unsupported "numeric_source"
fun numeric ge ty T x =
  let
    fun rep expected valid build =
      if expected <> T then raise Unsupported ("numeric_type:" ^ ty)
      else (valid,build (int_of T x))
    fun vbig z = exact (@{term VBigInt} $ z)
    fun machine name z = exact (@{term VInt} $ name $ z)
    fun bound t = @{term p4_machine} $ t
    val big = @{term "p4_big False"}
    val big_int = wrap ge "Rust_Source_BigInt::Integer"
  in case ty of
    "u128" => rep @{typ nat} (bound @{term U128}) (machine @{term U128})
  | "i128" => rep @{typ integer} (bound @{term I128}) (machine @{term I128})
  | "Rust_Numbers::Int" => rep @{typ int} (wrap ge ty (bound @{term I128}))
       (wrap ge ty o machine @{term I128})
  | "Rust_Source_BigInt::Nat" => rep @{typ nat} (wrap ge ty @{term "p4_big True"}) (wrap ge ty o vbig)
  | "Rust_Source_BigInt::Integer" => rep @{typ integer} (big_int big) (big_int o vbig)
  | "Rust_Source_BigInt::Int" => rep @{typ int} (wrap ge ty (big_int big))
       (wrap ge ty o big_int o vbig)
  | _ => raise Unsupported ("numeric_layout:" ^ ty)
  end

(* A pair of positive shape expressions. The target projection contains
   no source constructor, source quantifier, or source argument. Recursive
   references occur only through positive alternatives and owned fields. *)
fun compile thy projs ge table nodes expanded params input =
 let
  val next = Unsynchronized.ref 0
  val target = TV_Family.rust_ty ge nodes params
  fun var t = (next := !next + 1; Free ("p4_" ^ string_of_int (!next),t))
  fun close r b =
    if not (Term.exists_subterm (fn v => v aconv r) b) then b
    else let
      val T = fastype_of r
      val recursive_call = Term.exists_subterm
        (fn t => case strip_comb t of (Const (c,_),args) =>
            c = @{const_name p4_dyn} andalso exists (Term.exists_subterm (fn v => v aconv r)) args
          | _ => false) b
      val fixed = if recursive_call then @{const_name gfp} else @{const_name lfp}
    in Const (fixed,(T --> T) --> T) $ lambda r b end
  fun exists_field x body =
    Const (@{const_name p4_exists},(fastype_of x --> shapeT) --> shapeT) $ lambda x body
  fun alt [] = raise Unsupported "empty_datatype"
    | alt (h::ts) = fold (fn t => fn u => @{term p4_alt} $ u $ t) ts h
  fun go seen (T,ty) =
    case AList.lookup (op =) seen (T,ty) of SOME pair => pair
    | NONE =>
      let
        val x = var T
        val legal = var shapeT
        val interp = var (T --> shapeT)
        val loop = go (((T,ty),(legal,interp))::seen)
        val variants = Symtab.lookup_list table ty
        fun variant (owner,name,tag,c,fields) =
          let
            val _ = if owner = "unsupported" then raise Unsupported ("target_type:" ^ ty)
                    else if owner = "layout" orelse owner = "unmapped" then raise Unsupported ("layout:" ^ ty)
                    else ()
            val _ = if owner = fst (dest_Type T) then () else raise Unsupported ("source_layout:" ^ ty)
            val ((_,cs),abs) = Code.get_type thy owner

            val _ = check (sort_strings (map fst cs) = sort_strings (map #4 variants))
                      ("Constructor inventory mismatch for " ^ owner)
            val cT = Sign.the_const_type thy c
            val env = TV_Family.match_constructor thy c (body_type cT) T
            val U = Envir.subst_type env cT
            val Ts = binder_types U
            val _ = if length Ts <= length fields then () else raise Unsupported ("missing_field:" ^ ty)
            val (args,extra) = chop (length Ts) fields
            val _ = if forall (String.isPrefix "::std::marker::PhantomData<") extra then ()
                    else raise Unsupported ("hidden_field:" ^ ty)
            val hidden = map (K (exact @{term VUnit})) extra
            val (ds,rs) = split_list (map loop (Ts ~~ args))
            val ys = map var Ts
            val d = ctor ge name tag (ds @ hidden)
            fun rep zs = ctor ge name tag (map2 (fn r => fn y => r $ y) rs zs @ hidden)
            val relation = if abs then
                (case (Symtab.lookup projs c,Ts) of
                   (SOME proj,[V]) => rep [Const (proj,T --> V) $ x]
                 | _ => raise Unsupported ("abstract_type:" ^ owner))
              else fold_rev exists_field ys
                (@{term p4_guard} $ HOLogic.mk_eq (x,list_comb (Const (c,U),ys)) $ rep ys)
          in (d,relation) end
        fun marker name tag owner fields =
          let
            val _ = check (fst (dest_Type T) = owner) ("Marker mismatch " ^ ty)
            val v = ctor ge name tag (map (K (exact @{term VUnit})) fields)
            (* Unit structs and phantom-only structs carry no payload.
               The representation therefore retains every source candidate.
               A singleton datatype also identifies its unique constructor. *)
            fun erased () =
              if input then v else raise Unsupported ("opaque_result:" ^ ty)
            val b = case Ctr_Sugar.ctr_sugar_of (Proof_Context.init_global thy) owner of
                SOME {ctrs=[Const (k,typ)],...} =>
                  if null (binder_types typ) then
                    @{term p4_guard} $ HOLogic.mk_eq (x,Const (k,T)) $ v else erased ()
              | _ => erased ()
          in (v,b) end
        val (domain,body) = case variants of
           [("parameter",_,_,_,_)] =>
             (case AList.lookup (op =) params ty of
                SOME (U,t,r) => if U=T then (@{term p4_runtime} $ ge $ t,r $ x)
                  else raise Unsupported ("binder_mismatch:" ^ ty)
              | NONE => error ("Unbound parameter " ^ ty))
         | [("marker",name,tag,owner,fields)] =>
             if expanded then marker name tag owner fields else raise Unsupported "marker"
         | [("callable",_,_,_,types)] =>
             if expanded then
               let
                 val _ = if length (tl types) <= length (binder_types T) then ()
                         else raise Unsupported ("callback_arity:" ^ ty)
                 fun protected pair =
                   let val (d,r) = loop pair
                       val _ = if exists (fn (_,(_,i)) => Term.exists_subterm (fn v => v aconv i) r)
                           seen then raise Unsupported ("negative_recursion:" ^ ty) else ()
                   in (d,r) end
                 val callback = TV_Family.callback ge protected loop T types x
               in (@{term p4_runtime} $ ge $ target ty,callback) end
             else raise Unsupported "callback"
         |
           [("scalar",_,_,_,_)] =>
            if ty = "bool" andalso T = @{typ bool} then (@{term p4_bool},exact (@{term VBool} $ x))
            else if ty = "()" andalso T = @{typ unit} then (exact @{term VUnit},exact @{term VUnit})
            else numeric ge ty T x
         | [("numeric",_,_,_,_)] => numeric ge ty T x
         | [("box",_,_,_,[inner])] =>
             let val (d,r) = loop (T,inner) in (@{term p4_box} $ d,@{term p4_box} $ (r $ x)) end
         | [("tuple",_,_,_,[a,b])] =>
             let val (l,r) = HOLogic.dest_prodT T
                 val (d,p) = loop (l,a)
                 val (e,q) = loop (r,b)
             in (@{term p4_tuple} $ shapes [d,e],
                 @{term p4_tuple} $ shapes [p $ HOLogic.mk_fst x,q $ HOLogic.mk_snd x]) end
         | [] => raise Unsupported ("no_descriptor:" ^ ty)
         | _ => let val (ds,rs) = split_list (map variant variants) in (alt ds,alt rs) end
        val d = close legal domain
        val r = close interp (lambda x (Term.subst_atomic [(legal,d)] body))
      in (d,r) end
 in go [] end

fun split 0 x = []
  | split 1 x = [x]
  | split n x = HOLogic.mk_fst x :: split (n-1) (HOLogic.mk_snd x)
fun triple ge entry f types codecs =
 let
  val T = fastype_of f
  val Ts = binder_types T
  val U = body_type T
  val A = HOLogic.mk_tupleT Ts
  val x = Free ("input",A)
  val xs = split (length Ts) x
  val (ret,params) = (hd types,tl types)
  val _ = if length params = length Ts then () else raise Unsupported "arity_or_closure"
  fun parameter ((t,p),y) =
    let val loan = String.isPrefix "&" p
        val ty = if loan then unprefix "&" p else p
        val (d,r) = codecs (t,ty)
        fun pair a = HOLogic.mk_prod (if loan then @{term True} else @{term False},a)
    in (pair d,pair (r $ y)) end
  val (ds,rs) = split_list (map parameter ((Ts ~~ params) ~~ xs))
  val (d,r) = codecs (U,ret)
  val args = HOLogic.mk_list @{typ "bool * shape"}
  val dom = args ds
  val _ = check (null (Term.add_frees dom []) andalso null (Term.add_frees d [])) "Open target scope"
  val specT = Term.typ_subst_atomic [(@{typ "'a"},A),(@{typ "'b"},U)] @{typ "('a,'b) fn_spec"}
  val spec = Const (@{const_name p4_spec},argsT --> (A --> argsT) --> shapeT --> (U --> shapeT) --> specT)
               $ dom $ lambda x (args rs) $ d $ r
  val scope = @{term p4_calls} $ dom
  fun coverage c = Const (c,@{typ call_scope} --> specT --> HOLogic.boolT) $ scope $ spec
  val refine = Const (@{const_name fn_refinement},@{typ genv} --> @{typ path_id} --> (A --> U) --> specT --> HOLogic.boolT)
    $ ge $ (@{term p4_path} $ ge $ path entry) $ lambda x (list_comb (f,xs)) $ spec
 in [("R",refine),("T",coverage @{const_name target_covered}),("S",coverage @{const_name source_covered})] end

val import = @{code p4_import}
fun define_env key pkg thy =
  let
    val octets = Rustlight_Import.octets
    val files = Rustlight_Import.inputs (Path.explode pkg)
       |> map (fn (ps,f) => (map octets ps,octets (File.read f)))
    val raw = the (import files)
    val crate = Pattern.rewrite_term thy
      [Logic.dest_equals (Thm.prop_of @{thm Word_eq_word_of_int[THEN eq_reflection]})] [] raw
    val rhs = @{term build_genv} $ crate
    val name = Binding.name ("library_" ^ String.translate (fn #"-" => "_" | c => String.str c) key)
    val ((ge,(_,eq)),ctxt) = Local_Theory.define ((name,NoSyn),((Binding.empty,[]),rhs)) (Named_Target.theory_init thy)
    val ((global,def),extended) = Local_Theory.exit_result_global
      (fn phi => fn (v,th) => (Morphism.term phi v,Morphism.thm phi th)) ((ge,eq),ctxt)
    val _ = check (null (Term.add_frees (Thm.prop_of def) [])) "Free library definition"
  in (global,Proof_Context.init_global extended) end

fun source [name,"hol"] = Thy_Info.get_theory name
  | source [file,idx] =
    let val results = Thy_Info.use_theories (Options.default ()) "Rust" [(file,Position.none)]
        val (_,segments) = the_single (filter (fn (thy,_) =>
          Context.theory_base_name thy = Path.implode (Path.base (Path.explode file))) results)
        val {command,state,...} = nth segments (Value.parse_int idx)
        val _ = check (Toplevel.name_of command = "export_code") "Wrong source command"
    in Toplevel.theory_of state end
  | source _ = error "Invalid source"
fun run () =
 let
  val folder = Path.dir (Path.explode (getenv "P4_WORK"))
  fun run_record id =
   let
    fun file n = folder + Path.basic id + Path.basic n
    val src = source (one (file "context.tsv"))
    val thy = Theory.begin_theory ("Bindings",Position.none) [src,Thy_Info.get_theory "Draft.P4_Goals"]
    val projs = Lazy.lazy (fn () => projections thy)
    fun stage k =
     let
      fun at n = file (k ^ "." ^ n)
      val (key,pkg) = case one (at "package") of [a,b] => (a,b) | _ => error "Invalid package"
      fun layout (t::kind::name::tag::c::fs) = Symtab.cons_list (t,(kind,name,tag,c,fs))
        | layout _ = error "Invalid descriptor"
      val table = fold layout (rows (at "layout")) Symtab.empty
      fun node (key::name::args) = (key,(name,args)) | node _ = error "Invalid type"
      val nodes = Symtab.make (map node (rows (at "nodes")))
      val methods = rows (at "methods")
      fun bound (i::v::cs) = (i,(v,cs))
        | bound _ = error "Invalid class requirements"
      val bounds = map bound (rows (at "bounds"))
      val lib = Lazy.lazy (fn () => define_env key pkg thy)
      fun entry (ordinal::c::sha::target::flag::formals::types) =
        let
          val T = Sign.the_const_type src c
          val _ = check (digest (YXML.string_of_body (Term_XML.Encode.typ T)) = sha) ("Changed source type " ^ c)
          val f = Const (c,T)
          val _ = Thm.cterm_of (Proof_Context.init_global src) f
          val polymorphic = not (null (Term.add_tvarsT T []) andalso null (Term.add_tfreesT T []))
          val _ = check (flag = "generic" orelse flag = "method" orelse (flag = "ground" andalso not polymorphic)) "Erased source quantifier"
          fun emit extra =
            let
              val (ge,ctxt) = Lazy.force lib
              val codecs = compile src (Lazy.force projs) ge table nodes
              val ids = if formals="" then [] else space_explode "," formals
              val required = map snd (filter (fn (i,_) => i = ordinal) bounds)
              val _ = check (map fst required = (if flag="method" then [] else ids)) "Bounds mismatch"
              val (fixed,params,classes,original) = TV_Family.bind src c ids T required extra
              val ts = map (#2 o snd) params
              val reps = map (#3 o snd) params
              fun describe (TFree (v,s)) = v ^ "::" ^ space_implode "+" s
                | describe _ = error "Missing sort"
              val names = map2 (fn (n,(t,_,_)) => fn u => n ^ "=" ^ describe u ^ ">" ^ describe t)
                params original
              fun family () =
                let
                  val (admit,ready,call) = if flag="method"
                    then TV_Family.method ge target (the_single ts) else TV_Family.entry ge target ts
                  val spec = TV_Family.spec_with (codecs true params true) (codecs true params false) (fastype_of fixed) types
                  val (a,b,d) = TV_Family.judgments call fixed spec
                  val (model,laws) = TV_Family.model src ge (codecs true) methods c required params
                  val _ = check (forall (fn (v,t) => t = TV_Family.tyT andalso
                       member (op =) ts (Free (v,t))) (Term.add_frees admit [])) "Source-dependent admission"
                  val profile = if null params then "dynamic" else flag
                  val sides = if null params then [] else [("A",admit),("P",ready),("M",model)]
                in (profile,laws,classes,[("R",a),("T",b),("S",d)] @ sides) end
              val (profile,laws,classes,obligations) = if null params then
                (("ground",[],Logic.true_prop,triple ge target f types (codecs false [] false))
                  handle Unsupported _ => family ()) else family ()
              fun certify (tag,p) =
                let
                  val allowed = if member (op =) ["D","N","X","L"] tag then []
                                else if member (op =) ["J","A","P"] tag then ts else ts @ reps
                  val _ = check (forall (fn z => member (op =) allowed (Free z)) (Term.add_frees p [])
                      andalso not (Term.is_schematic p)) ("Open " ^ tag ^ " " ^ c ^ " " ^ commas (map fst (Term.add_frees p [])))
                  val t = Thm.term_of (Thm.cterm_of ctxt p)
                  val (encode,decode) = if profile="ground" then (Term_XML.Encode.term_raw,Term_XML.Decode.term_raw)
                                        else (TV_Archive.encode,TV_Archive.decode)
                  val bytes = YXML.string_of_body (encode t)
                  val dest = at (ordinal ^ "." ^ tag ^ ".yxml")
                  val _ = File.write dest bytes
                  val restored = decode (YXML.parse_body (File.read dest))
                  val _ = check (Thm.term_of (Thm.cterm_of ctxt restored) aconv t) "Raw term changed on replay"
                in (digest bytes, restored) end
              fun certify_bool (tag,b) = certify (tag,HOLogic.mk_Trueprop b)
              val terms = map certify_bool obligations
              val sealed = if null params then [] else
                let val actual = TV_Family.seal ts reps (map (HOLogic.dest_Trueprop o snd) terms)
                    val expected = TV_Family.seal ts reps (map snd obligations)
                    val _ = check (eq_list (fn ((n,x),(m,y)) => n=m andalso x aconv y) (actual,expected))
                                  "Bundle changed on replay"
                in certify ("L",classes) :: map certify_bool actual end
              val hashes = map fst (terms @ sealed)
              val header = [ordinal,profile,space_implode "," names,space_implode "," laws]
              val checksum = digest (space_implode "\t" (header @ hashes))
              val _ = output (at "binders") (header @ [checksum])
            in profile :: hashes end
          val status = TV_Family.with_sorts emit handle Unsupported reason => [reason,"","",""]
        in output (at "results") ([ordinal,c,sha,target] @ status) end
        | entry _ = error "Invalid task"
     in List.app entry (rows (at "entries")) end
   in List.app stage ["1","2"]; writeln ("DONE " ^ id) end
 in List.app run_record (File.read_lines (Path.explode (getenv "P4_WORK") + Path.basic "jobs")) end
end
