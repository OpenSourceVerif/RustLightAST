(* The same symbolic instance and interpretation are used by every call
   in an obligation bundle. The source type binders are outside HOL. *)
structure TV_Family =
struct
val tyT = @{typ ty}
val shapeT = @{typ shape}
val argsT = @{typ p4_args}
val boolT = HOLogic.boolT
val callT = @{typ "nat => rval list => rval action"}
fun specT A B = Term.typ_subst_atomic [(@{typ "'a"},A),(@{typ "'b"},B)] @{typ "('a,'b) fn_spec"}
(* space_explode takes one character. A Rust path is a list of symbols,
   and the method or constructor name is a separate final component. *)
fun segments ns =
  let val names = String.tokens (fn c => c = #":") ns
  in if not (null names) andalso space_implode "::" names = ns then names
     else error ("Invalid qualified Rust path " ^ quote ns) end
fun path ns = HOLogic.mk_list @{typ string} (map HOLogic.mk_string (segments ns))
fun tylist us = HOLogic.mk_list tyT us
fun ands [] = @{term True}
  | ands terms = foldr1 HOLogic.mk_conj terms
fun method ge target t =
  let
    val (tr,n) = split_last (segments target)
    val p = @{term p4_path} $ ge $ path (space_implode "::" tr)
    val sym = @{term p4_symbol} $ ge $ HOLogic.mk_string n
  in (@{term p4_admit_method} $ ge $ p $ t $ sym,
      @{term p4_ready_method} $ ge $ p $ t $ sym,
      @{term p4_method_call} $ ge $ p $ t $ sym) end

fun entry ge target ts =
  let val p = @{term p4_path} $ ge $ path target
      val args = tylist ts
  in (@{term p4_admit} $ ge $ p $ args,
      HOLogic.mk_not (HOLogic.mk_eq (@{term prepare_call} $ ge $ p $ args, @{term "None :: call_body option"})),
      @{term p4_entry_call} $ ge $ p $ args) end

fun rust_ty ge table params =
 let
   fun build key =
     let val (name,args) = the (Symtab.lookup table key)
         val ts = map build args
     in case (name,ts) of
        ("bool",[]) => @{term TyBool}
      | ("()",[]) => @{term TyUnit}
      | ("u128",[]) => @{term "TyInt U128"}
      | ("i128",[]) => @{term "TyInt I128"}
      | ("tuple",_) => @{term TyTuple} $ tylist ts
      | ("::std::boxed::Box",[t]) => @{term TyBox} $ t
      | ("::std::marker::PhantomData",[t]) => @{term TyPhantom} $ t
      | ("callable",ret::xs) => @{term TyRc} $ (@{term TyDynFn} $ tylist xs $ ret)
      | _ => (case AList.lookup (op =) params name of
          SOME (_,t,_) => t
        | NONE => if String.isSubstring "::" name then @{term p4_adt} $ ge $ path name $ tylist ts
                  else error ("Unknown type variable " ^ name))
     end
 in build end

fun split 0 x = []
  | split 1 x = [x]
  | split n x = HOLogic.mk_fst x :: split (n-1) (HOLogic.mk_snd x)
fun spec_with codecs result T types =
 let
   val (ret,params) = (hd types,tl types)
   val n = length params
   val Ts = take n (binder_types T)
   val _ = if length Ts=n then () else error "Too many target parameters"
   val U = drop n (binder_types T) ---> body_type T
   val A = HOLogic.mk_tupleT Ts
   val x = Free ("input",A)
   val xs = split n x
   fun arg ((t,p),y) =
     let val shared = String.isPrefix "&" p
         val ty = if shared then unprefix "&" p else p
         val (d,r) = codecs (t,ty)
         fun pair a = HOLogic.mk_prod (if shared then @{term True} else @{term False},a)
     in (pair d,pair (r $ y)) end
   val (ds,rs) = split_list (map arg ((Ts ~~ params) ~~ xs))
   val (d,r) = result (U,ret)
   val args = HOLogic.mk_list @{typ "bool * shape"}
   val dom = args ds
   val _ = if forall (fn (_,t) => t=tyT) (Term.add_frees dom []) then ()
           else error "Source-dependent target domain"
   val s = Const (@{const_name p4_extended},argsT --> (A --> argsT) --> shapeT --> (U --> shapeT) --> specT A U)
         $ dom $ lambda x (args rs) $ d $ r
 in (A,U,fn f => lambda x (list_comb (f,xs)),s,@{term p4_scope} $ dom) end

fun callback ge args result T types f =
 let val (A,U,apply,s,_) = spec_with args result T types
 in Const (@{const_name p4_dyn},@{typ genv} --> specT A U --> (A --> U) --> shapeT)
    $ ge $ s $ apply f end

fun judgments call f (A,B,apply,s,scope) =
 let
   val r = Const (@{const_name p4_refine},callT --> (A --> B) --> specT A B --> boolT)
     $ call $ apply f $ s
   fun cover name = Const (name,@{typ call_scope} --> specT A B --> boolT) $ scope $ s
 in (r, cover @{const_name target_covered}, cover @{const_name source_covered}) end

(* The Rust serializer enumerates variables by a right-to-left traversal
   of the declared type. Each use is also checked at its layout leaf. *)
fun variables (Type (_,ts)) = distinct (op =) (maps variables (rev ts))
  | variables t = [t]

(* Internal constants for class instances can have their sorts erased.
   Recover them from the HOL declaration and the registered arity, never
   from the bounds of the Rust program under test. *)
fun source_type src c T =
 let
   val decl = Sign.the_const_constraint src c
   val _ = if Term.strip_sortsT decl = Term.strip_sortsT T then ()
           else error ("Changed constant constraint " ^ c)
   val dependencies = case Axclass.inst_of_param src c of
      NONE => []
    | SOME (param,tyco) =>
        let
          val cl = the (Axclass.class_of_param src param)
          val Type (owner,us) = the_single (Sign.const_typargs src (param,T))
          val _ = if tyco=owner then () else error ("Wrong source instance " ^ c)
        in us ~~ Sign.arity_sorts src tyco [cl] end
   fun fix (TVar (index as (v,i),sort)) =
        let val extra = maps snd (filter (fn (TVar (j,_),_) => index=j | _ => false) dependencies)
            val constraints = Sign.minimize_sort src (sort @ extra @ [@{class type}])
        in TFree (if i=0 then v else v ^ "_" ^ string_of_int i,constraints) end
     | fix t = t
 in Term.map_atyps fix decl end

(* A code constructor may need more than either public signature.
   Infer the missing obligations structurally, before emitting any term. *)
exception Need_Sorts of (string * sort) list
fun match_constructor thy c result actual =
  Sign.typ_match thy (result,actual) Vartab.empty
  handle Type.TYPE_MATCH =>
    let
      fun need (TFree (v,s),sort) =
            if Sign.subsort thy (s,sort) then [] else [(v,sort)]
        | need (Type (name,ts),sort) = maps need (ts ~~ Sign.arity_sorts thy name sort)
        | need _ = error ("Schematic argument of " ^ c)
      val env = Type.raw_match (result,actual) Vartab.empty
      val extra = maps (fn (_,(sort,t)) => need (t,sort)) (Vartab.dest env)
    in if null extra then error ("Constructor mismatch " ^ c) else raise Need_Sorts extra end

fun with_sorts emit =
  let fun run extra = emit extra handle Need_Sorts more =>
        let val next = distinct (op =) (extra @ more)
        in if length next > length extra then run next else error "Unresolved constructor sorts" end
  in run [] end

fun bind src c ids T bounds extra =
 let
   val U = source_type src c T
   val vs = variables U
   val _ = if length vs=length ids then () else error ("Wrong generic arity " ^ c)
   (* The additional classes have to be established on the original
      source types in L. Only downstream of L may the codecs use them. *)
   fun qualify (name,orig as TFree (v,sort)) =
         let val required = the_default [] (AList.lookup (op =) bounds name)
             val required = required @ maps snd (filter (fn (w,_) => v=w) extra)
             val t = TFree (v,Sign.minimize_sort src (sort @ required))
         in ((orig,t),Logic.mk_of_sort (orig,distinct (op =) (sort @ required))) end
     | qualify _ = error "Unbound type parameter"
   val (subst,laws) = split_list (map qualify (ids ~~ vs))
   fun param (name,(_,t)) = (name,(t,Free ("rust_" ^ name,tyT),Free ("rep_" ^ name,t --> shapeT)))
 in (Const (c,Term.typ_subst_atomic subst U),map param (ids ~~ subst),
     Logic.mk_conjunction_balanced (flat laws),vs) end

fun method_source src c T =
  let val U = Sign.the_const_type src c
      val _ = if length (variables U) = 1 then () else error ("Non-unary class parameter " ^ c)
  in Const (c,Term.map_atyps (K T) U) end

fun model src ge compile methods root bounds params =
 let
   fun obligation (name,(T as TFree (_,sort),t,r)) =
        let
          val dispatch = if name="Self" then sort else the (AList.lookup (op =) bounds name)
          val rep = Const (@{const_name p4_rep},@{typ genv} --> tyT --> (T --> shapeT) --> boolT)
                      $ ge $ t $ r
          fun one (cl::c::target::types) =
            if c=root orelse not (Sign.subsort src (dispatch,[cl])) then NONE else
            let
              val (_,ready,call) = method ge target t
              val f = method_source src c T
              val codecs = compile [("Self",(T,t,r))]
              val (refine,_,_) = judgments call f (spec_with (codecs true) (codecs false) (fastype_of f) types)
            in SOME (name ^ "=" ^ cl ^ "." ^ c ^ "@" ^ target,ands [ready,refine]) end
            | one _ = error "Missing class metadata"
          val laws = map_filter one methods
          val all_ops = maps (map fst o #params o Axclass.get_info src)
            (filter (can (Axclass.get_info src)) (Sign.complete_sort src dispatch))
          val missing = subtract (op =) (root :: map (fn xs => nth xs 1) methods) all_ops
          val _ = if null missing then () else error ("Missing dispatch for " ^ root ^ " " ^ commas missing)
        in (rep,map fst laws,map snd laws) end
     | obligation _ = error "Expected a type binder"
   val facts = map obligation params
 in (ands (map #1 facts @ maps #3 facts),maps #2 facts) end

fun bind_all name xs body =
  fold_rev (fn x => fn p => Const (name,(fastype_of x --> boolT) --> boolT) $ lambda x p) xs body

(* Type choice is a binder in the outer task, never a HOL value.
   J is the target branch at the chosen source types, X the converse
   at arbitrary source types. The two branches share the same template. *)
fun seal ts reps [r,t,s,a,d,m] =
  let
    val some = bind_all @{const_name Ex}
    val all = bind_all @{const_name All}
    val ready = all ts (HOLogic.mk_imp (a,d))
    val nonempty = some ts a
    val joint = some reps (ands [m,r,t,s])
    val converse = some ts (ands [a,d,joint])
  in [("D",ready),("N",nonempty),("J",joint),("X",converse)] end
  | seal _ _ _ = error "Incomplete family"
end
