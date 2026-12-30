theory RL_Typing
  imports RL_Resolve
begin

datatype binding_access = AccessShared | AccessUninit | AccessMut

type_synonym local_types = "(ident \<times> (binding_access \<times> ty)) list"

fun binding_access_of :: "mut \<Rightarrow> binding_access" where
  "binding_access_of Shared = AccessShared"
| "binding_access_of Mut = AccessMut"

fun replace_access :: "binding_access \<Rightarrow> binding_access \<Rightarrow> binding_access" where
  "replace_access AccessShared access = access"
| "replace_access access _ = access"

fun uninitialized_bindings :: "expr option \<Rightarrow> local_types \<Rightarrow> local_types" where
  "uninitialized_bindings None bs = map (\<lambda>(x,(access,t)). (x,(replace_access access AccessUninit,t))) bs"
| "uninitialized_bindings (Some _) bs = bs"

text \<open>This checker covers type checking and static writability. It does not
  perform borrow checking (moves, aliasing, lifetimes, or initialization through
  control-flow joins). The straight-line update below handles direct assignment
  statements. Rust's borrow checker still checks programs passed to rustc; the
  evaluator can report a stuck read of a moved or uninitialized place.\<close>

fun after_assignment :: "expr \<Rightarrow> local_types \<Rightarrow> local_types" where
  "after_assignment (Expr (EAssign (Expr (EVar x) _) _) _) env =
     map (\<lambda>(y,(access,t)). (y,(if x = y \<and> access = AccessUninit then AccessShared else access,t))) env"
| "after_assignment _ env = env"
type_synonym ty_context = "(tyvar_id \<times> ty) list"

text \<open>Integer suffixes are primitive, but an unqualified type name can
  denote a declaration or import with the same spelling.\<close>
fun written_primitive_name :: "ty \<Rightarrow> string option" where
  "written_primitive_name TyBool = Some ''bool''"
| "written_primitive_name (TyInt i) = Some (integer_type_text i)"
| "written_primitive_name _ = None"

definition primitive_fallback_known :: "genv \<Rightarrow> path_id \<Rightarrow> sym_id list \<Rightarrow> bool" where
  "primitive_fallback_known ge m ids = (let
      qualified = qualified_candidate (symbols ge);
      non_type = (\<lambda>p. p \<in> set (module_paths ge) \<or> map_of (fn_table ge) p \<noteq> None
         \<or> map_of (const_table ge) p \<noteq> None);
      explicit = (\<lambda>scope. list_all (\<lambda>(key,target). key \<notin> set (map (\<lambda>n. scope @ [n]) ids)
         \<or> (case qualified scope target of None \<Rightarrow> False | Some p \<Rightarrow> non_type p)) (use_table ge));
      glob = (\<lambda>target. case qualified m target of None \<Rightarrow> False | Some p \<Rightarrow>
         p \<in> set (loaded_modules ge) \<and> explicit p
         \<and> \<not> list_ex (\<lambda>(scope,_). scope = p) (glob_imports ge))
     in explicit m \<and> list_all (\<lambda>(scope,target). scope \<noteq> m \<or> glob target) (glob_imports ge))"

definition resolve_written_primitive :: "genv \<Rightarrow> path_id \<Rightarrow> ty \<Rightarrow> ty option" where
  "resolve_written_primitive ge m t = (case written_primitive_name t of None \<Rightarrow> Some t
     | Some name \<Rightarrow>
       (let ids = List.map_filter (symbol (symbols ge)) [name, ''r#'' @ name];
            hits = remdups (concat (map (\<lambda>n. lookup_path_hits ge (type_namespace ge) m [n]) ids))
        in case hits of
          [path] \<Rightarrow> Some (TyAdt (PathRef path (Some path)) [])
        | [] \<Rightarrow> if primitive_fallback_known ge m ids then Some t else None
        | _ \<Rightarrow> None))"

section \<open>Type arguments of a Rust invocation\<close>

definition formal_ids :: "gparam list \<Rightarrow> tyvar_id list" where
  "formal_ids gs = [n. GPType n _ \<leftarrow> gs]"

fun adt_formals :: "item \<Rightarrow> gparam list" where
  "adt_formals (IEnum _ _ _ gs _ _) = gs"
| "adt_formals (IStruct _ _ _ gs _ _) = gs"
| "adt_formals _ = []"

definition type_args :: "gparam list \<Rightarrow> ty list \<Rightarrow> ty_context option" where
  "type_args gs ts = (let ns = formal_ids gs in
     if distinct ns \<and> length ns = length ts then Some (zip ns ts) else None)"

fun instantiated_type :: "nat \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> ty_context \<Rightarrow> ty option \<Rightarrow> ty \<Rightarrow> ty option" where
  "instantiated_type fuel ge m theta self written = (case fuel of 0 \<Rightarrow> None | Suc k \<Rightarrow> do {
     t \<leftarrow> resolve_written_primitive ge m written;
     let sub = instantiated_type k ge m theta self;
     case t of
       TySelf \<Rightarrow> self
     | TyVar i \<Rightarrow> map_of theta i
     | TyAdt p ts \<Rightarrow> (let local_arg = (case (written_path p,ts,resolved_path p) of
            ([n],[],None) \<Rightarrow> map_of theta n | _ \<Rightarrow> None)
        in case local_arg of Some u \<Rightarrow> Some u | None \<Rightarrow> do {
           q \<leftarrow> (case resolved_path p of Some q \<Rightarrow> Some q | None \<Rightarrow>
             lookup_path ge (type_namespace ge) m (written_path p));
           us \<leftarrow> ty_map_options sub ts;
           case map_of (alias_table ge) q of Some u \<Rightarrow> do {
               gs \<leftarrow> map_of (alias_params ge) q; env \<leftarrow> type_args gs us;
               instantiated_type k ge (butlast q) env None u }
           | None \<Rightarrow> do { i \<leftarrow> map_of (adt_table ge) q; type_args (adt_formals i) us;
               Some (TyAdt (PathRef q (Some q)) us) } })
     | TyTuple ts \<Rightarrow> map_option TyTuple (ty_map_options sub ts)
     | TyDynFn ts u \<Rightarrow> do { vs \<leftarrow> ty_map_options sub ts; v \<leftarrow> sub u; Some (TyDynFn vs v) }
     | TyRef _ mode u \<Rightarrow> map_option (TyRef None mode) (sub u)
     | TyBox u \<Rightarrow> map_option TyBox (sub u)
     | TyRc u \<Rightarrow> map_option TyRc (sub u)
     | TyContainer p kind u \<Rightarrow> (if standard_container ge m p kind then
           map_option (container_type kind) (sub u)
         else instantiated_type k ge m theta self (TyAdt (source_path p) [u]))
     | TyPhantom u \<Rightarrow> map_option TyPhantom (sub u)
     | TyArray u n \<Rightarrow> map_option (\<lambda>a. TyArray a n) (sub u)
     | TySlice u \<Rightarrow> map_option TySlice (sub u)
     | TyInfer \<Rightarrow> None | TyBigInt \<Rightarrow> (if bigint_module ge = Some m then Some t else None)
     | _ \<Rightarrow> Some t })"

definition type_at :: "genv \<Rightarrow> path_id \<Rightarrow> ty_context \<Rightarrow> ty option \<Rightarrow> ty \<Rightarrow> ty option" where
  "type_at ge m theta self t = instantiated_type
    (Suc (size t + sum_list (map (\<lambda>(p,u). Suc (size u)) (alias_table ge)))) ge m theta self t"

fun ground_type :: "ty \<Rightarrow> bool" where
  "ground_type (TyVar _) = False" | "ground_type TyInfer = False"
| "ground_type TySelf = False"
| "ground_type (TyContainer _ _ _) = False"
| "ground_type (TyAdt p ts) = (resolved_path p \<noteq> None \<and> list_all ground_type ts)"
| "ground_type (TyTuple ts) = list_all ground_type ts"
| "ground_type (TyDynFn ts t) = (list_all ground_type ts \<and> ground_type t)"
| "ground_type (TyRef _ _ t) = ground_type t"
| "ground_type (TyBox t) = ground_type t" | "ground_type (TyRc t) = ground_type t"
| "ground_type (TyArray t _) = ground_type t" | "ground_type (TySlice t) = ground_type t"
| "ground_type (TyPhantom t) = ground_type t" | "ground_type _ = True"

fun semantic_ty :: "nat \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> ty \<Rightarrow> ty option" where
  "semantic_ty 0 ge m t = None"
| "semantic_ty (Suc k) ge m written = do {
    t \<leftarrow> resolve_written_primitive ge m written;
    let sub = semantic_ty k ge m;
    case t of
      TyAdt p [] \<Rightarrow> do {
        q \<leftarrow> (case resolved_path p of Some q \<Rightarrow> Some q | None \<Rightarrow>
           lookup_path ge (type_namespace ge) m (written_path p));
        case map_of (alias_table ge) q of Some u \<Rightarrow> semantic_ty k ge (butlast q) u
          | None \<Rightarrow> (if map_of (adt_table ge) q = None then None
                     else Some (TyAdt (PathRef q (Some q)) [])) }
    | TyTuple ts \<Rightarrow> map_option TyTuple (ty_map_options sub ts)
    | TyBox u \<Rightarrow> map_option TyBox (sub u)
    | TyRc u \<Rightarrow> map_option TyRc (sub u)
    | TyContainer p kind u \<Rightarrow> (if kind = CPhantom \<or> \<not> standard_container ge m p kind then None
        else map_option (container_type kind) (sub u))
    | TyRef l mode u \<Rightarrow> map_option (TyRef None mode) (sub u)
    | _ \<Rightarrow> (if wf_mono_ty t then Some t else None) }"

definition decl_type :: "genv \<Rightarrow> path_id \<Rightarrow> ty \<Rightarrow> ty option" where
  "decl_type ge m t = semantic_ty (Suc (size t + sum_list (map (\<lambda>(p,u). Suc (size u)) (alias_table ge)))) ge m t"

fun field_types :: "fields \<Rightarrow> ty list" where
  "field_types FUnit = []"
| "field_types (FTuple fs) = map snd fs"
| "field_types (FNamed fs) = map (snd \<circ> snd) fs"

fun signature_type :: "genv \<Rightarrow> path_id \<Rightarrow> fn_decl \<Rightarrow> ty option" where
  "signature_type ge m (FnDecl a v (FnSig n gs args ret ws) body) = (if gs \<noteq> [] \<or> ws \<noteq> [] then None
    else do { ts \<leftarrow> ty_map_options (decl_type ge m \<circ> snd) args; t \<leftarrow> decl_type ge m (case_option TyUnit id ret);
              Some (TyDynFn ts t) })"

definition ctor_sig :: "genv \<Rightarrow> path_id \<Rightarrow> (fields \<times> ty list \<times> ty) option" where
  "ctor_sig ge p = do { (adt,fs) \<leftarrow> map_of (ctor_table ge) p;
    ts \<leftarrow> ty_map_options (\<lambda>raw. case decl_type ge (butlast adt) raw of
       Some t \<Rightarrow> Some t | None \<Rightarrow> type_at ge (butlast adt) [] None raw) (field_types fs);
    Some (fs,ts,TyAdt (PathRef adt (Some adt)) []) }"

definition applied_ctor :: "genv \<Rightarrow> path_id \<Rightarrow> ty list \<Rightarrow> (fields \<times> ty list \<times> ty) option" where
  "applied_ctor ge p us = do { (adt,fs) \<leftarrow> map_of (ctor_table ge) p;
     i \<leftarrow> map_of (adt_table ge) adt; theta \<leftarrow> type_args (adt_formals i) us;
     ts \<leftarrow> ty_map_options (type_at ge (butlast adt) theta None) (field_types fs);
     Some (fs,ts,TyAdt (PathRef adt (Some adt)) us) }"

definition ctor_for :: "genv \<Rightarrow> path_id \<Rightarrow> ty \<Rightarrow> (fields \<times> ty list \<times> ty) option" where
  "ctor_for ge p t = (case t of TyAdt _ [] \<Rightarrow> ctor_sig ge p | TyAdt _ us \<Rightarrow> applied_ctor (pattern_env ge p) p us
     | TyPhantom _ \<Rightarrow> if p = [] then Some (FUnit,[],t) else None | _ \<Rightarrow> None)"

definition global_type :: "genv \<Rightarrow> path_id \<Rightarrow> ty option" where
  "global_type ge p = (case function_context ge p of Some (defining_env,m,f) \<Rightarrow> signature_type defining_env m f
    | None \<Rightarrow> (case map_of (const_table ge) p of Some (t,_) \<Rightarrow> decl_type ge (butlast p) t
       | None \<Rightarrow> do { (fs,ts,t) \<leftarrow> ctor_sig ge p;
                     case fs of FUnit \<Rightarrow> Some t | FTuple _ \<Rightarrow> Some (TyDynFn ts t) | _ \<Rightarrow> None }))"

fun int_ty_bits :: "int_ty \<Rightarrow> nat" where
  "int_ty_bits U8 = 8" | "int_ty_bits I8 = 8" | "int_ty_bits U16 = 16" | "int_ty_bits I16 = 16"
| "int_ty_bits U32 = 32" | "int_ty_bits I32 = 32" | "int_ty_bits U64 = 64" | "int_ty_bits I64 = 64"
| "int_ty_bits U128 = 128" | "int_ty_bits I128 = 128" | "int_ty_bits Usize = 64" | "int_ty_bits Isize = 64"

definition signed_int_ty :: "int_ty \<Rightarrow> bool" where
  "signed_int_ty i = (i \<in> {I8,I16,I32,I64,I128,Isize})"

definition int_in_range :: "int_ty \<Rightarrow> int \<Rightarrow> bool" where
  "int_in_range i n = (let low = (if signed_int_ty i then - (2 ^ (int_ty_bits i - 1)) else 0)
     in low \<le> n \<and> n < low + 2 ^ int_ty_bits i)"

fun lit_in_range :: "bool \<Rightarrow> ty \<Rightarrow> lit \<Rightarrow> bool" where
  "lit_in_range neg (TyInt i) (LInt n suffix) = ((suffix = None \<or> suffix = Some i) \<and>
     (if neg then signed_int_ty i \<and> int_in_range i (- n) else int_in_range i n))"
| "lit_in_range _ _ _ = False"

fun lit_type :: "ty option \<Rightarrow> lit \<Rightarrow> ty option" where
  "lit_type hint (LInt n suffix) = (let t = TyInt (case suffix of Some i \<Rightarrow> i
       | None \<Rightarrow> (case hint of Some (TyInt i) \<Rightarrow> i | _ \<Rightarrow> I32))
     in if lit_in_range False t (LInt n suffix) then Some t else None)"
| "lit_type hint (LBool _) = Some TyBool"
| "lit_type hint LUnit = Some TyUnit"
| "lit_type hint (LByte _) = Some (TyInt U8)"
| "lit_type hint _ = None"

fun project_ty :: "genv \<Rightarrow> ty \<Rightarrow> member \<Rightarrow> ty option" where
  "project_ty ge (TyTuple ts) (TupleIdx i) = at_index ts i"
| "project_ty ge (TyAdt p args) field = do {
     q \<leftarrow> resolved_path p; (fs,ts,t) \<leftarrow> applied_ctor ge q args;
     case (fs,field) of (FTuple _,TupleIdx i) \<Rightarrow> at_index ts i
       | (FNamed gs,NamedField n) \<Rightarrow> map_of (zip (map (fst \<circ> snd) gs) ts) n | _ \<Rightarrow> None }"
| "project_ty ge (TyRef _ _ t) field = project_ty ge t field"
| "project_ty ge (TyBox t) field = project_ty ge t field"
| "project_ty ge (TyRc t) field = project_ty ge t field"
| "project_ty ge _ _ = None"

fun ctor_pattern_args :: "fields \<Rightarrow> pat list option \<Rightarrow> pat list option" where
  "ctor_pattern_args FUnit None = Some []"
| "ctor_pattern_args (FTuple _) (Some ps) = Some ps"
| "ctor_pattern_args _ _ = None"

lemma ctor_for_mono [simp]: "ctor_for ge q (TyAdt p []) = ctor_sig ge q"
  by (simp add: ctor_for_def)

text \<open>A structural pattern applied to a reference first adjusts the
  scrutinee and the default binding mode. A plain binder does neither.\<close>
fun structural_pat where
  "structural_pat (PTuple _) = True" | "structural_pat (PCtor _ _) = True"
| "structural_pat (PStruct _ _ _) = True" | "structural_pat (PLit _) = True"
| "structural_pat (PRange _ _ _) = True" | "structural_pat _ = False"

fun adjust_binding where
  "adjust_binding (Some Shared) m = Some Shared"
| "adjust_binding _ m = Some m"

fun binding_ty where
  "binding_ty None t = t"
| "binding_ty (Some m) t = TyRef None m t"

fun check_pat :: "nat \<Rightarrow> genv \<Rightarrow> mut option \<Rightarrow> pat \<Rightarrow> ty \<Rightarrow> local_types option" where
  "check_pat 0 ge mode0 p t = None"
| "check_pat (Suc k) ge mode0 p t = (let sub = check_pat k ge mode0;
      many = (\<lambda>ps ts. if length ps = length ts then
        map_option concat (ty_map_options (\<lambda>(q,u). sub q u) (zip ps ts)) else None)
    in if structural_pat p \<and> (case t of TyRef _ _ _ \<Rightarrow> True | _ \<Rightarrow> False) then
        (case t of TyRef _ m u \<Rightarrow> check_pat k ge (adjust_binding mode0 m) p u | _ \<Rightarrow> None)
       else case p of PWild \<Rightarrow> Some []
     | PVar mode (Local s uid) \<Rightarrow> Some [(Local s uid,(binding_access_of mode,binding_ty mode0 t))]
     | PAt mode (Local s uid) q \<Rightarrow> map_option ((#) (Local s uid,(binding_access_of mode,binding_ty mode0 t))) (sub q t)
     | PLit l \<Rightarrow> (if lit_type (Some t) l = Some t then Some [] else None)
     | PRef mode q \<Rightarrow> (case t of TyRef _ mut u \<Rightarrow> if mode = mut then sub q u else None | _ \<Rightarrow> None)
     | PTuple ps \<Rightarrow> (case t of TyTuple ts \<Rightarrow> many ps ts | _ \<Rightarrow> None)
     | PCtor path ps \<Rightarrow> do { q \<leftarrow> resolved_path path; (fs,ts,out) \<leftarrow> ctor_for ge q t;
         args \<leftarrow> ctor_pattern_args fs ps; if out = t then many args ts else None }
     | PStruct path ps rest \<Rightarrow> do { q \<leftarrow> resolved_path path; (fs,ts,out) \<leftarrow> ctor_for ge q t;
         case fs of FNamed gs \<Rightarrow> (if t = out \<and> distinct (map fst ps) \<and> (rest \<or> length gs = length ps)
           then map_option concat (ty_map_options (\<lambda>(n,pat). do {
             typ \<leftarrow> map_of (zip (map (fst \<circ> snd) gs) ts) n; sub pat typ }) ps) else None) | _ \<Rightarrow> None }
     | POr (q # qs) \<Rightarrow> do { bs \<leftarrow> sub q t; bss \<leftarrow> ty_map_options (\<lambda>r. sub r t) qs;
         if list_all (\<lambda>cs. set cs = set bs) bss then Some bs else None }
     | PRange lo kind hi \<Rightarrow> (if (case t of TyInt _ \<Rightarrow> True | _ \<Rightarrow> False) \<and>
         list_all (\<lambda>l. lit_type (Some t) l = Some t) (option_list lo @ option_list hi) then Some [] else None)
     | _ \<Rightarrow> None)"

definition pattern_types :: "genv \<Rightarrow> pat \<Rightarrow> ty \<Rightarrow> local_types option" where
  "pattern_types ge p t = check_pat (Suc (size p + size t)) ge None p t"

fun comparison :: "bop \<Rightarrow> bool" where
  "comparison OpEq = True" | "comparison OpNe = True" | "comparison OpLt = True"
| "comparison OpGt = True" | "comparison OpLe = True" | "comparison OpGe = True" | "comparison _ = False"

fun integer_ty :: "ty \<Rightarrow> bool" where "integer_ty (TyInt _) = True" | "integer_ty _ = False"

text \<open>Only structural equality of Copy data is primitive here. Overloaded
  equality on user types must dispatch to its actual implementation.\<close>
fun structural_eq_ty :: "ty \<Rightarrow> bool" where
  "structural_eq_ty TyUnit = True"
| "structural_eq_ty TyBool = True"
| "structural_eq_ty (TyInt _) = True"
| "structural_eq_ty (TyArray t _) = structural_eq_ty t"
| "structural_eq_ty (TyTuple ts) = (length ts \<le> 12 \<and> list_all structural_eq_ty ts)"
| "structural_eq_ty _ = False"

definition binary_type :: "bop \<Rightarrow> ty \<Rightarrow> ty \<Rightarrow> ty option" where
  "binary_type op a b = (if op \<in> {OpShl,OpShr} then (if integer_ty a \<and> integer_ty b then Some a else None)
    else if a \<noteq> b then None
    else if op \<in> {OpAnd,OpOr} then (if a = TyBool then Some TyBool else None)
    else if op \<in> {OpEq,OpNe} then (if structural_eq_ty a then Some TyBool else None)
    else if comparison op then (if a = TyBool \<or> integer_ty a then Some TyBool else None)
    else if integer_ty a \<or> (a = TyBool \<and> op \<in> {OpBitAnd,OpBitOr,OpBitXor}) then Some a else None)"

definition wrapped_binary :: "genv \<Rightarrow> bop \<Rightarrow> ty \<Rightarrow> ty \<Rightarrow> ty option" where
  "wrapped_binary ge op a b = (if bigint_module ge = None then None
    else if a = TyRef None Shared TyBigInt \<and> a = b \<and> op = OpDiv then Some TyBigInt
    else if a = TyBigInt \<and> b = TyInt Usize \<and> op = OpShl then Some a
    else if a \<noteq> b then None else do {
       s \<leftarrow> wrapped_name ge a;
       if comparison op then Some TyBool
       else if op \<in> {OpAdd,OpSub,OpMul} \<or>
            (s \<noteq> ''Nat'' \<and> op \<in> {OpBitAnd,OpBitOr,OpBitXor}) \<or>
            (a = TyBigInt \<and> op \<in> {OpDiv,OpRem}) then Some a else None })"

definition wrapped_unary :: "genv \<Rightarrow> uop \<Rightarrow> ty \<Rightarrow> bool" where
  "wrapped_unary ge op t = (op \<in> {OpNeg,OpNot} \<and>
     (case wrapped_name ge t of None \<Rightarrow> False | Some s \<Rightarrow> s \<noteq> ''Nat''))"

fun deref_type :: "ty \<Rightarrow> ty option" where
  "deref_type (TyBox t) = Some t" | "deref_type (TyRc t) = Some t"
| "deref_type (TyRef _ _ t) = Some t" | "deref_type _ = None"

fun derives :: "derive \<Rightarrow> item \<Rightarrow> bool" where
  "derives d (IStruct attrs _ _ _ _ _) = list_ex (\<lambda>a. case a of Derive ds \<Rightarrow> d \<in> set ds | _ \<Rightarrow> False) attrs"
| "derives d (IEnum attrs _ _ _ _ _) = list_ex (\<lambda>a. case a of Derive ds \<Rightarrow> d \<in> set ds | _ \<Rightarrow> False) attrs"
| "derives _ _ = False"

fun cloneable :: "genv \<Rightarrow> ty \<Rightarrow> bool" where
  "cloneable ge TyUnit = True" | "cloneable ge TyBool = True" | "cloneable ge (TyInt _) = True"
| "cloneable ge (TyRef _ Shared _) = True" | "cloneable ge (TyRc _) = True"
| "cloneable ge (TyBox t) = cloneable ge t"
| "cloneable ge (TyTuple ts) = list_all (cloneable ge) ts"
| "cloneable ge (TyAdt p args) = (case Option.bind (resolved_path p) (map_of (adt_table ge)) of
      None \<Rightarrow> GivenClone (TyAdt p args) \<in> set (given_bounds ge) | Some i \<Rightarrow> derives DClone i \<and> list_all (cloneable ge) args)"
| "cloneable ge (TyArray u _) = cloneable ge u"
| "cloneable ge (TyPhantom _) = True"
| "cloneable ge (TyDynFn _ _) = True"
| "cloneable ge TyBigInt = (bigint_module ge \<noteq> None)"
| "cloneable ge _ = False"

fun has_inherent_clone :: "genv \<Rightarrow> ty \<Rightarrow> bool" where
  "has_inherent_clone ge (TyRef _ _ t) = has_inherent_clone ge t"
| "has_inherent_clone ge (TyBox t) = has_inherent_clone ge t"
| "has_inherent_clone ge (TyRc t) = has_inherent_clone ge t"
| "has_inherent_clone ge (TyAdt p args) =
     (Option.bind (resolved_path p) (\<lambda>q. map_of (fn_table ge) (q @ [SYM_CLONE])) \<noteq> None)"
| "has_inherent_clone ge _ = False"

fun builtin_clone_result :: "genv \<Rightarrow> ty \<Rightarrow> ty option" where
  "builtin_clone_result ge (TyRef l mode t) = (if cloneable ge t then Some t
     else if mode = Shared then Some (TyRef l Shared t) else builtin_clone_result ge t)"
| "builtin_clone_result ge t = (if cloneable ge t then Some t else None)"

definition clone_result :: "genv \<Rightarrow> ty \<Rightarrow> ty option" where
  "clone_result ge t = (if has_inherent_clone ge t then None else builtin_clone_result ge t)"

fun var_type :: "genv \<Rightarrow> local_types \<Rightarrow> ident \<Rightarrow> ty option" where
  "var_type ge env (Global s q) = global_type ge q"
| "var_type ge env x = map_option snd (map_of env x)"

text \<open>The first flag records whether the path can use an owned or uniquely
  borrowed mutable reference. The second records whether the place itself is
  writable. An immutable local can own a writable mutable reference.\<close>

fun deref_write_access :: "ty \<Rightarrow> (bool \<times> bool) \<Rightarrow> (bool \<times> bool)" where
  "deref_write_access (TyRef _ mode _) (accessible,_) =
     (let writable = accessible \<and> mode = Mut in (writable,writable))"
| "deref_write_access (TyBox _) access = access"
| "deref_write_access _ _ = (False,False)"

fun field_write_access :: "ty \<Rightarrow> (bool \<times> bool) \<Rightarrow> (bool \<times> bool)" where
  "field_write_access (TyRef l mode t) access =
     field_write_access t (deref_write_access (TyRef l mode t) access)"
| "field_write_access (TyBox t) access = field_write_access t access"
| "field_write_access (TyRc _) _ = (False,False)"
| "field_write_access _ access = access"

fun place_access :: "local_types \<Rightarrow> expr \<Rightarrow> bool \<times> bool" where
  "place_access env (Expr node ann) = (case node of
     EVar x \<Rightarrow> (case map_option fst (map_of env x) of
       Some AccessMut \<Rightarrow> (True,True) | Some AccessShared \<Rightarrow> (True,False) | _ \<Rightarrow> (False,False))
   | EIndex e _ \<Rightarrow> (case typeof_expr e of
       Some t \<Rightarrow> field_write_access t (place_access env e) | None \<Rightarrow> (False,False))
   | EField e _ \<Rightarrow> (case typeof_expr e of
       Some t \<Rightarrow> field_write_access t (place_access env e) | None \<Rightarrow> (False,False))
   | EUnOp OpDeref e \<Rightarrow> (case typeof_expr e of
       Some t \<Rightarrow> deref_write_access t (place_access env e) | None \<Rightarrow> (False,False))
   | EBoxNew _ _ \<Rightarrow> (True,True)
   | _ \<Rightarrow> (True,False))"

definition compound_writable :: "local_types \<Rightarrow> expr \<Rightarrow> bool" where
  "compound_writable env e = snd (place_access env e)"

fun assign_writable :: "local_types \<Rightarrow> expr \<Rightarrow> bool" where
  "assign_writable env (Expr node ann) = (case node of
     EVar x \<Rightarrow> map_option fst (map_of env x) \<in> {Some AccessMut, Some AccessUninit}
   | EIndex _ _ \<Rightarrow> compound_writable env (Expr node ann)
   | EField _ _ \<Rightarrow> compound_writable env (Expr node ann)
   | EUnOp OpDeref _ \<Rightarrow> compound_writable env (Expr node ann)
   | _ \<Rightarrow> False)"

text \<open>Inference shares the surface tree. Only its annotation slots and the local
  environment carry temporary type variables.\<close>

datatype ivar_kind = IKGeneral | IKInt
datatype obligation = ObField ty member ty | ObDeref ty ty | ObClone ty ty
  | ObUnOp uop ty | ObBinOp bop ty ty ty | ObCast ty ty
  | ObLitRange bool int "int_ty option" ty

record istate =
  next_ivar :: nat
  ivar_kinds :: "(nat \<times> ivar_kind) list"
  ivar_subst :: "(nat \<times> ty) list"
  obligations :: "obligation list"
  instance_checks :: "(genv \<times> expr) list"
  write_checks :: "(bool \<times> local_types \<times> expr) list"

definition empty_istate :: istate where
  "empty_istate = \<lparr>next_ivar = 0, ivar_kinds = [], ivar_subst = [], obligations = [], instance_checks = [], write_checks = []\<rparr>"

datatype 'a infer = Infer (run_infer: "istate \<Rightarrow> ('a \<times> istate) option")

definition pure_i :: "'a \<Rightarrow> 'a infer" where
  "pure_i x = Infer (\<lambda>s. Some (x,s))"

definition lift_i :: "'a option \<Rightarrow> 'a infer" where
  "lift_i x = Infer (\<lambda>s. map_option (\<lambda>v. (v,s)) x)"

definition bind_i :: "'a infer \<Rightarrow> ('a \<Rightarrow> 'b infer) \<Rightarrow> 'b infer" where
  "bind_i a f = Infer (\<lambda>s. Option.bind (run_infer a s) (\<lambda>(x,s'). run_infer (f x) s'))"

adhoc_overloading Monad_Syntax.bind == bind_i

fun list_i :: "('a \<Rightarrow> 'b infer) \<Rightarrow> 'a list \<Rightarrow> 'b list infer" where
  "list_i f [] = pure_i []"
| "list_i f (x # xs) = do { y \<leftarrow> f x; ys \<leftarrow> list_i f xs; pure_i (y # ys) }"

fun opt_i :: "('a \<Rightarrow> 'b infer) \<Rightarrow> 'a option \<Rightarrow> 'b option infer" where
  "opt_i f None = pure_i None"
| "opt_i f (Some x) = do { y \<leftarrow> f x; pure_i (Some y) }"

definition guard_i :: "bool \<Rightarrow> unit infer" where
  "guard_i ok = lift_i (if ok then Some () else None)"

definition fresh_ivar :: "ivar_kind \<Rightarrow> ty infer" where
  "fresh_ivar kind = Infer (\<lambda>s. do {
    let n = next_ivar s; v \<leftarrow> checked_index n;
    Some (TyVar v,s\<lparr>next_ivar := Suc n, ivar_kinds := (n,kind) # ivar_kinds s\<rparr>) })"

fun resolve_ty_fuel :: "nat \<Rightarrow> (nat \<times> ty) list \<Rightarrow> ty \<Rightarrow> ty" where
  "resolve_ty_fuel fuel sub t = (case fuel of 0 \<Rightarrow> t | Suc k \<Rightarrow>
    (let visit = resolve_ty_fuel k sub in case t of
       TyVar v \<Rightarrow> (case map_of sub (index_value v) of None \<Rightarrow> t | Some u \<Rightarrow> visit u)
     | TyRef _ mode u \<Rightarrow> TyRef None mode (visit u)
     | TyBox u \<Rightarrow> TyBox (visit u) | TyRc u \<Rightarrow> TyRc (visit u)
     | TyTuple ts \<Rightarrow> TyTuple (map visit ts)
     | TyArray u n \<Rightarrow> TyArray (visit u) n | TySlice u \<Rightarrow> TySlice (visit u)
     | TyPhantom u \<Rightarrow> TyPhantom (visit u)
     | TyAdt p ts \<Rightarrow> TyAdt p (map visit ts)
     | TyDynFn ts u \<Rightarrow> TyDynFn (map visit ts) (visit u)
     | _ \<Rightarrow> t))"

definition subst_size :: "istate \<Rightarrow> nat" where
  "subst_size s = sum_list (map (\<lambda>(_,t). Suc (size t)) (ivar_subst s))"

definition resolve_ivar :: "istate \<Rightarrow> ty \<Rightarrow> ty" where
  "resolve_ivar s t = resolve_ty_fuel (Suc (size t + subst_size s)) (ivar_subst s) t"

fun occurs_ivar :: "tyvar_id \<Rightarrow> ty \<Rightarrow> bool" where
  "occurs_ivar v (TyVar w) = (v = w)"
| "occurs_ivar v (TyRef _ _ t) = occurs_ivar v t"
| "occurs_ivar v (TyBox t) = occurs_ivar v t"
| "occurs_ivar v (TyRc t) = occurs_ivar v t"
| "occurs_ivar v (TyTuple ts) = list_ex (occurs_ivar v) ts"
| "occurs_ivar v (TyAdt _ ts) = list_ex (occurs_ivar v) ts"
| "occurs_ivar v (TyDynFn ts t) = (list_ex (occurs_ivar v) ts \<or> occurs_ivar v t)"
| "occurs_ivar v (TyArray u _) = occurs_ivar v u"
| "occurs_ivar v (TySlice u) = occurs_ivar v u"
| "occurs_ivar v (TyPhantom u) = occurs_ivar v u"
| "occurs_ivar _ _ = False"

definition kind_of :: "istate \<Rightarrow> tyvar_id \<Rightarrow> ivar_kind option" where
  "kind_of s v = map_of (ivar_kinds s) (index_value v)"

definition bind_ivar :: "tyvar_id \<Rightarrow> ty \<Rightarrow> istate \<Rightarrow> istate option" where
  "bind_ivar v t s = (if occurs_ivar v t then None else
     case kind_of s v of None \<Rightarrow> None | Some kind \<Rightarrow>
       if kind = IKGeneral \<or> integer_ty t \<or> (case t of TyVar w \<Rightarrow> kind_of s w = Some IKInt | _ \<Rightarrow> False)
       then Some (s\<lparr>ivar_subst := (index_value v,t) # ivar_subst s\<rparr>) else None)"

fun unify_ty_fuel :: "nat \<Rightarrow> ty \<Rightarrow> ty \<Rightarrow> istate \<Rightarrow> istate option" where
  "unify_ty_fuel fuel a b s = (case fuel of 0 \<Rightarrow> None | Suc k \<Rightarrow>
    (let x = resolve_ivar s a; y = resolve_ivar s b;
         sub = unify_ty_fuel k;
         many = (\<lambda>xs ys. if length xs = length ys then fold
           (\<lambda>(u,v) state. Option.bind state (sub u v)) (zip xs ys) (Some s) else None)
     in if x = y then Some s else case (x,y) of
       (TyVar v,TyVar w) \<Rightarrow> (if kind_of s v = Some IKInt then bind_ivar w x s else bind_ivar v y s)
     | (TyVar v,_) \<Rightarrow> bind_ivar v y s | (_,TyVar w) \<Rightarrow> bind_ivar w x s
     | (TyRef _ mode u,TyRef _ mode' v) \<Rightarrow> (if mode = mode' then sub u v s else None)
     | (TyBox u,TyBox v) \<Rightarrow> sub u v s | (TyRc u,TyRc v) \<Rightarrow> sub u v s
     | (TyArray u i,TyArray v j) \<Rightarrow> (if i = j then sub u v s else None)
     | (TySlice u,TySlice v) \<Rightarrow> sub u v s | (TyPhantom u,TyPhantom v) \<Rightarrow> sub u v s
     | (TyTuple us,TyTuple vs) \<Rightarrow> many us vs
     | (TyAdt p us,TyAdt q vs) \<Rightarrow> (if resolved_path p \<noteq> None \<and> resolved_path p = resolved_path q then many us vs else None)
     | (TyDynFn us u,TyDynFn vs v) \<Rightarrow> Option.bind (many us vs) (sub u v)
     | _ \<Rightarrow> None))"

definition unify_ty :: "ty \<Rightarrow> ty \<Rightarrow> unit infer" where
  "unify_ty a b = Infer (\<lambda>s. map_option (Pair ())
    (unify_ty_fuel (Suc (size a + size b + subst_size s)) a b s))"

definition current_ty :: "ty \<Rightarrow> ty infer" where
  "current_ty t = Infer (\<lambda>s. Some (resolve_ivar s t,s))"

definition coerce_ty :: "ty \<Rightarrow> ty \<Rightarrow> unit infer" where
  "coerce_ty actual expected = do { a \<leftarrow> current_ty actual;
     if a = TyNever then pure_i () else unify_ty a expected }"

definition expect_ty :: "ty \<Rightarrow> ty option \<Rightarrow> unit infer" where
  "expect_ty t want = (case want of None \<Rightarrow> pure_i () | Some u \<Rightarrow> coerce_ty t u)"

definition annotate_i :: "ty option \<Rightarrow> ekind \<Rightarrow> ty \<Rightarrow> expr infer" where
  "annotate_i want node t = do { expect_ty t want; pure_i (Expr node (Some t)) }"

datatype obligation_status = Pending | Invalid | Solved "unit infer"

fun type_equation :: "ty option \<Rightarrow> ty \<Rightarrow> obligation_status" where
  "type_equation None out = Invalid"
| "type_equation (Some t) out = Solved (unify_ty t out)"

fun projection_pending :: "ty \<Rightarrow> bool" where
  "projection_pending (TyVar _) = True"
| "projection_pending (TyRef _ _ t) = projection_pending t"
| "projection_pending (TyBox t) = projection_pending t"
| "projection_pending (TyRc t) = projection_pending t"
| "projection_pending _ = False"

fun pending_ty :: "ty \<Rightarrow> bool" where
  "pending_ty (TyVar _) = True" | "pending_ty _ = False"

fun clone_probe :: "istate \<Rightarrow> ty \<Rightarrow> ty" where
  "clone_probe s (TyVar v) = (if kind_of s v = Some IKInt then TyInt I32 else TyVar v)"
| "clone_probe s (TyRef l mode t) = TyRef l mode (clone_probe s t)"
| "clone_probe s (TyBox t) = TyBox (clone_probe s t)"
| "clone_probe s (TyTuple ts) = TyTuple (map (clone_probe s) ts)"
| "clone_probe s t = t"

text \<open>The probe tests cloneability without binding integer variables. When
  dereferencing a receiver, retain its original, still inferable type.\<close>

fun clone_candidate :: "genv \<Rightarrow> istate \<Rightarrow> ty \<Rightarrow> ty option" where
  "clone_candidate ge s (TyRef l mode t) = (if cloneable ge (clone_probe s t) then Some t
     else if mode = Shared then Some (TyRef l Shared t) else clone_candidate ge s t)"
| "clone_candidate ge s t = (if cloneable ge (clone_probe s t) then Some t else None)"

fun clone_pending :: "ty \<Rightarrow> bool" where
  "clone_pending (TyVar _) = True"
| "clone_pending (TyRef _ _ t) = clone_pending t"
| "clone_pending (TyBox t) = clone_pending t"
| "clone_pending (TyTuple ts) = list_ex clone_pending ts"
| "clone_pending _ = False"

fun obligation_step :: "genv \<Rightarrow> istate \<Rightarrow> obligation \<Rightarrow> obligation_status" where
  "obligation_step ge s (ObField a f out) = (let t = resolve_ivar s a in
      if projection_pending t then Pending else type_equation (project_ty ge t f) out)"
| "obligation_step ge s (ObDeref a out) = (let t = resolve_ivar s a in
      if pending_ty t then Pending else type_equation (deref_type t) out)"
| "obligation_step ge s (ObClone a out) = (let t = resolve_ivar s a in
      if has_inherent_clone ge t then Invalid else if clone_pending (clone_probe s t) then Pending
      else type_equation (clone_candidate ge s t) out)"
| "obligation_step ge s (ObUnOp op a) = (let t = resolve_ivar s a in
      if pending_ty t then Pending else
      if wrapped_unary ge op t \<or> (case t of TyInt i \<Rightarrow> op = OpNot \<or> (op = OpNeg \<and> signed_int_ty i)
           | TyBool \<Rightarrow> op = OpNot | _ \<Rightarrow> False) then Solved (pure_i ()) else Invalid)"
| "obligation_step ge s (ObBinOp op a b out) = (let t = resolve_ivar s a; u = resolve_ivar s b in
      if pending_ty t \<or> pending_ty u then Pending else type_equation (case wrapped_binary ge op t u of
          Some r \<Rightarrow> Some r | None \<Rightarrow> binary_type op t u) out)"
| "obligation_step ge s (ObCast a b) = (let t = resolve_ivar s a in
      if pending_ty t then Pending
      else if (integer_ty t \<or> t = TyBool) \<and> integer_ty b then Solved (pure_i ()) else Invalid)"
| "obligation_step ge s (ObLitRange neg n suffix a) = (let t = resolve_ivar s a in
      if pending_ty t then Pending else if lit_in_range neg t (LInt n suffix)
      then Solved (pure_i ()) else Invalid)"

definition defer_i :: "obligation \<Rightarrow> unit infer" where
  "defer_i ob = Infer (\<lambda>s. Some ((),s\<lparr>obligations := ob # obligations s\<rparr>))"

definition solve_or_defer :: "genv \<Rightarrow> obligation \<Rightarrow> unit infer" where
  "solve_or_defer ge ob = Infer (\<lambda>s. run_infer
     (case obligation_step ge s ob of Pending \<Rightarrow> defer_i ob | Invalid \<Rightarrow> lift_i None | Solved action \<Rightarrow> action) s)"

fun solve_obligations :: "nat \<Rightarrow> genv \<Rightarrow> istate \<Rightarrow> istate option" where
  "solve_obligations fuel ge s = (case fuel of 0 \<Rightarrow> Some s | Suc k \<Rightarrow> do {
     (_,s') \<leftarrow> run_infer (list_i (solve_or_defer ge) (obligations s)) (s\<lparr>obligations := []\<rparr>);
     if length (obligations s') = length (obligations s) then Some s'
     else solve_obligations k ge s' })"

definition fallback_ints :: "istate \<Rightarrow> istate" where
  "fallback_ints s = fold (\<lambda>(n,kind) state.
     if kind = IKInt \<and> map_of (ivar_subst state) n = None
     then state\<lparr>ivar_subst := (n,TyInt I32) # ivar_subst state\<rparr> else state)
     (ivar_kinds s) s"

fun fill_annotation :: "istate \<Rightarrow> expr \<Rightarrow> expr" where
  "fill_annotation s (Expr node ann) = Expr node (map_option (resolve_ivar s) ann)"

definition defer_write :: "bool \<Rightarrow> local_types \<Rightarrow> expr \<Rightarrow> unit infer" where
  "defer_write compound env e = Infer (\<lambda>s. Some ((),s\<lparr>write_checks := (compound,env,e) # write_checks s\<rparr>))"

definition finish_inference :: "genv \<Rightarrow> istate \<Rightarrow> istate option" where
  "finish_inference ge s = do {
     solved \<leftarrow> solve_obligations (Suc (length (obligations s))) ge s;
     final \<leftarrow> solve_obligations (Suc (length (obligations solved))) ge (fallback_ints solved);
     if obligations final = [] \<and> list_all (\<lambda>(compound,env,e).
       (if compound then compound_writable else assign_writable) env (map_expr (fill_annotation final) e))
       (write_checks final) then Some final else None }"

fun concrete_slot :: "expr \<Rightarrow> bool list \<Rightarrow> bool" where
  "concrete_slot (Expr node ann) children = (list_all id children \<and>
     (case ann of None \<Rightarrow> False | Some t \<Rightarrow> mono_annotation node t))"

fun infer_int :: "bool \<Rightarrow> int \<Rightarrow> int_ty option \<Rightarrow> ty infer" where
  "infer_int neg n suffix = do {
     t \<leftarrow> (case suffix of None \<Rightarrow> fresh_ivar IKInt | Some i \<Rightarrow> pure_i (TyInt i));
     defer_i (ObLitRange neg n suffix t); pure_i t }"

fun infer_lit :: "lit \<Rightarrow> ty infer" where
  "infer_lit (LInt n suffix) = infer_int False n suffix"
| "infer_lit l = lift_i (lit_type None l)"

fun infer_pat :: "nat \<Rightarrow> genv \<Rightarrow> mut option \<Rightarrow> pat \<Rightarrow> ty \<Rightarrow> local_types infer" where
  "infer_pat fuel ge mode0 p t = (case fuel of 0 \<Rightarrow> lift_i None | Suc k \<Rightarrow>
    (let sub = infer_pat k ge mode0;
         many = (\<lambda>ps ts. do { guard_i (length ps = length ts);
           bs \<leftarrow> list_i (\<lambda>(q,u). sub q u) (zip ps ts); pure_i (concat bs) })
     in do { actual \<leftarrow> current_ty t;
       if structural_pat p \<and> (case actual of TyRef _ _ _ \<Rightarrow> True | _ \<Rightarrow> False) then
         (case actual of TyRef _ m u \<Rightarrow> infer_pat k ge (adjust_binding mode0 m) p u | _ \<Rightarrow> lift_i None)
       else case p of PWild \<Rightarrow> pure_i []
     | PVar mode (Local s uid) \<Rightarrow> pure_i [(Local s uid,(binding_access_of mode,binding_ty mode0 t))]
     | PAt mode (Local s uid) q \<Rightarrow> do { bs \<leftarrow> sub q t; pure_i ((Local s uid,(binding_access_of mode,binding_ty mode0 t)) # bs) }
     | PLit l \<Rightarrow> do { u \<leftarrow> infer_lit l; unify_ty u t; pure_i [] }
     | PRef mode q \<Rightarrow> do { u \<leftarrow> fresh_ivar IKGeneral; unify_ty t (TyRef None mode u); sub q u }
     | PTuple ps \<Rightarrow> do { ts \<leftarrow> list_i (\<lambda>_. fresh_ivar IKGeneral) ps; unify_ty t (TyTuple ts); many ps ts }
     | PCtor path ps \<Rightarrow> do { q \<leftarrow> lift_i (resolved_path path); a \<leftarrow> current_ty t; (fs,ts,out) \<leftarrow> lift_i (ctor_for ge q a);
         args \<leftarrow> lift_i (ctor_pattern_args fs ps); unify_ty out t; many args ts }
     | PStruct path ps rest \<Rightarrow> do { q \<leftarrow> lift_i (resolved_path path); a \<leftarrow> current_ty t; (fs,ts,out) \<leftarrow> lift_i (ctor_for ge q a);
         unify_ty t out;
         case fs of FNamed gs \<Rightarrow> do {
           guard_i (distinct (map fst ps) \<and> (rest \<or> length gs = length ps));
           bs \<leftarrow> list_i (\<lambda>(n,pat). do {
             typ \<leftarrow> lift_i (map_of (zip (map (fst \<circ> snd) gs) ts) n); sub pat typ }) ps;
           pure_i (concat bs) } | _ \<Rightarrow> lift_i None }
     | POr (q # qs) \<Rightarrow> do { bs \<leftarrow> sub q t; bss \<leftarrow> list_i (\<lambda>r. sub r t) qs;
         bs' \<leftarrow> list_i (\<lambda>(n,(mode,u)). do { v \<leftarrow> current_ty u; pure_i (n,(mode,v)) }) bs;
         list_i (\<lambda>cs. do {
           ds \<leftarrow> list_i (\<lambda>(n,(mode,u)). do { v \<leftarrow> current_ty u; pure_i (n,(mode,v)) }) cs;
           guard_i (set ds = set bs') }) bss; pure_i bs }
     | PRange lo kind hi \<Rightarrow> do { u \<leftarrow> fresh_ivar IKInt; unify_ty t u;
         list_i (\<lambda>l. do { v \<leftarrow> infer_lit l; unify_ty u v }) (option_list lo @ option_list hi);
         pure_i [] }
     | _ \<Rightarrow> lift_i None }))"

definition infer_pattern :: "genv \<Rightarrow> pat \<Rightarrow> ty \<Rightarrow> local_types infer" where
  "infer_pattern ge p t = do { u \<leftarrow> current_ty t; infer_pat (Suc (size p + size u)) ge None p u }"

fun expect_types :: "('a \<Rightarrow> ty option \<Rightarrow> 'b infer) \<Rightarrow> 'a list \<Rightarrow> ty list \<Rightarrow> 'b list infer" where
  "expect_types visit xs ts = do { guard_i (length xs = length ts);
     list_i (\<lambda>(x,t). visit x (Some t)) (zip xs ts) }"

definition join_branches :: "ty list \<Rightarrow> ty infer" where
  "join_branches ts = do { us \<leftarrow> list_i current_ty ts;
     case filter (\<lambda>t. t \<noteq> TyNever) us of [] \<Rightarrow> pure_i TyNever
     | t # rest \<Rightarrow> do { list_i (unify_ty t) rest; pure_i t } }"

text \<open>A cast target is a hint for a bare integer literal. Like rustc's
  cast expectation, it reaches through unary arithmetic and block tails,
  while ordinary operands such as variables and binary expressions keep
  their independently inferred types.\<close>

fun cast_literal_hint :: "nat \<Rightarrow> expr \<Rightarrow> bool" where
  "cast_literal_hint fuel (Expr node ann) = (case fuel of 0 \<Rightarrow> False | Suc k \<Rightarrow>
     (case node of ELit (LInt _ None) \<Rightarrow> True
      | EUnOp op e \<Rightarrow> op \<noteq> OpDeref \<and> cast_literal_hint k e
      | EBlock (Body _ tail) \<Rightarrow> (case tail of None \<Rightarrow> False | Some e \<Rightarrow> cast_literal_hint k e)
      | _ \<Rightarrow> False))"

record inference =
  infer_node_at :: "genv \<Rightarrow> path_id \<Rightarrow> local_types \<Rightarrow> ty \<Rightarrow> expr \<Rightarrow> ty option \<Rightarrow> expr infer"
  infer_body_at :: "genv \<Rightarrow> path_id \<Rightarrow> local_types \<Rightarrow> ty \<Rightarrow> blk \<Rightarrow> ty option \<Rightarrow> (blk \<times> ty) infer"

fun infer_decl_with :: "inference \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> fn_decl \<Rightarrow> fn_decl option" where
  "infer_decl_with prev ge m (FnDecl attrs v (FnSig n gs args rt ws) b) = (if gs = [] \<and> ws = [] then do {
    env \<leftarrow> ty_map_options (\<lambda>(p,t). do { u \<leftarrow> decl_type ge m t; pattern_types ge p u }) args;
    ret \<leftarrow> decl_type ge m (case_option TyUnit id rt);
    let scope = enter_block ge m b;
    ((body,_),s) \<leftarrow> run_infer (do {
      (body,t) \<leftarrow> infer_body_at prev scope m (concat env) ret b (Some ret);
      coerce_ty t ret; pure_i (body,t) }) empty_istate;
    final \<leftarrow> finish_inference scope s;
    let typed = map_blk (fill_annotation final) body;
    if list_all id (fold_blk concrete_slot typed)
    then Some (FnDecl attrs v (FnSig n gs args rt ws) typed) else None } else None)"

fun infer_node :: "inference \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> local_types \<Rightarrow> ty \<Rightarrow> expr \<Rightarrow> ty option \<Rightarrow> expr infer" where
  "infer_node prev ge m env ret (Expr node ann) want = (let
     visit = infer_node_at prev ge m env ret;
     body = (\<lambda>bs b expected. infer_body_at prev (enter_block ge m b) m (bs @ env) ret b expected);
     finish = annotate_i want;
     typ = lift_i \<circ> typeof_expr;
     branches = (\<lambda>bs b alt. do {
       (b',t) \<leftarrow> body bs b (if alt = None then Some TyUnit else None);
       y \<leftarrow> opt_i (\<lambda>e. visit e None) alt;
       u \<leftarrow> (case y of None \<Rightarrow> pure_i TyUnit | Some e \<Rightarrow> typ e);
       out \<leftarrow> join_branches [t,u]; pure_i (b',y,out) })
   in case node of
      ELit l \<Rightarrow> do { t \<leftarrow> infer_lit l; finish node t }
    | EVar x \<Rightarrow> do { t \<leftarrow> lift_i (var_type ge env x); finish node t }
    | EPath p [] \<Rightarrow> do { q \<leftarrow> lift_i (resolved_path p); t \<leftarrow> lift_i (global_type ge q); finish node t }
    | ECall f [] args \<Rightarrow> do { g \<leftarrow> visit f None; a \<leftarrow> typ g; u \<leftarrow> current_ty a;
        case u of TyDynFn ts t \<Rightarrow> do { xs \<leftarrow> expect_types visit args ts; finish (ECall g [] xs) t }
         | _ \<Rightarrow> lift_i None }
    | ECtor p [] args \<Rightarrow> do { q \<leftarrow> lift_i (resolved_path p); (fs,ts,t) \<leftarrow> lift_i (ctor_sig ge q);
         xs \<leftarrow> expect_types visit args ts; finish (ECtor p [] xs) t }
    | EStruct p [] fs \<Rightarrow> do { q \<leftarrow> lift_i (resolved_path p); (fields,ts,t) \<leftarrow> lift_i (ctor_sig ge q);
        case fields of FNamed gs \<Rightarrow> do {
          guard_i (distinct (map fst fs) \<and> length fs = length gs);
          xs \<leftarrow> list_i (\<lambda>(n,e). do { u \<leftarrow> lift_i (map_of (zip (map (fst \<circ> snd) gs) ts) n);
            x \<leftarrow> visit e (Some u); pure_i (n,x) }) fs; finish (EStruct p [] xs) t } | _ \<Rightarrow> lift_i None }
    | EMethod e n [] [] _ \<Rightarrow> do { guard_i (n = SYM_CLONE); x \<leftarrow> visit e None; t \<leftarrow> typ x;
          u \<leftarrow> fresh_ivar IKGeneral; solve_or_defer ge (ObClone t u);
          finish (EMethod x n [] [] (Some [SYM_CLONE])) u }
    | ETuple es \<Rightarrow> do { xs \<leftarrow> (case want of Some (TyTuple ts) \<Rightarrow> expect_types visit es ts
                       | _ \<Rightarrow> list_i (\<lambda>e. visit e None) es);
          ts \<leftarrow> list_i typ xs; finish (ETuple xs) (TyTuple ts) }
    | EField e f \<Rightarrow> do { x \<leftarrow> visit e None; t \<leftarrow> typ x; u \<leftarrow> fresh_ivar IKGeneral;
         solve_or_defer ge (ObField t f u); finish (EField x f) u }
    | EBinOp op l r \<Rightarrow> (let shift = (op \<in> {OpShl,OpShr}); logic = (op \<in> {OpAnd,OpOr});
          expected = (if logic then Some TyBool else None)
        in do { x \<leftarrow> visit l expected; a \<leftarrow> typ x; y \<leftarrow> visit r expected; b \<leftarrow> typ y;
                (if shift \<or> logic then pure_i () else unify_ty a b);
                t \<leftarrow> (if op = OpDiv \<and> bigint_module ge \<noteq> None then fresh_ivar IKGeneral
                  else pure_i (if logic \<or> comparison op then TyBool else a));
                defer_i (ObBinOp op a b t); finish (EBinOp op x y) t })
    | EUnOp OpNeg (Expr (ELit (LInt n suffix)) _) \<Rightarrow> do { t \<leftarrow> infer_int True n suffix;
         defer_i (ObUnOp OpNeg t); finish (EUnOp OpNeg (Expr (ELit (LInt n suffix)) (Some t))) t }
    | EUnOp op e \<Rightarrow> do { x \<leftarrow> visit e None; t \<leftarrow> typ x;
        u \<leftarrow> (if op = OpDeref then do { u \<leftarrow> fresh_ivar IKGeneral; solve_or_defer ge (ObDeref t u); pure_i u }
              else do { defer_i (ObUnOp op t); pure_i t });
        finish (EUnOp op x) u }
    | ECast e t \<Rightarrow> do { b \<leftarrow> lift_i (decl_type ge m t);
          x \<leftarrow> visit e (if integer_ty b \<and> cast_literal_hint (Suc (size e)) e then Some b else None);
          a \<leftarrow> typ x; defer_i (ObCast a b); finish (ECast x t) b }
    | EBorrow mode e \<Rightarrow> do { x \<leftarrow> visit e (case want of Some (TyRef _ _ u) \<Rightarrow> Some u | _ \<Rightarrow> None);
         t \<leftarrow> typ x; finish (EBorrow mode x) (TyRef None mode t) }
    | EIdentity p ts e \<Rightarrow> do {
        guard_i (standard_path ge m p [''std'',''convert'',''identity''] False \<and> length ts \<le> 1);
        us \<leftarrow> lift_i (ty_map_options (decl_type ge m) ts);
        x \<leftarrow> visit e (case us of [u] \<Rightarrow> Some u | _ \<Rightarrow> want);
        t \<leftarrow> typ x; finish (EIdentity p ts x) t }
    | EBoxNew path e \<Rightarrow> do { x \<leftarrow> visit e (case want of Some (TyBox t) \<Rightarrow> Some t | _ \<Rightarrow> None);
         t \<leftarrow> typ x; finish (EBoxNew path x) (TyBox t) }
    | ERcNew path e \<Rightarrow> do { x \<leftarrow> visit e (case want of Some (TyRc t) \<Rightarrow> Some t | _ \<Rightarrow> None);
         t \<leftarrow> typ x; finish (ERcNew path x) (TyRc t) }
    | EPanic msg \<Rightarrow> do { guard_i (standard_panic_macro ge m); finish node TyNever }
    | EBlock b \<Rightarrow> do { (b',t) \<leftarrow> body [] b want; finish (EBlock b') t }
    | EIf c b alt \<Rightarrow> do { x \<leftarrow> visit c (Some TyBool); (b',y,t) \<leftarrow> branches [] b alt;
         finish (EIf x b' y) t }
    | EIfLet p e b alt \<Rightarrow> do { x \<leftarrow> visit e None; a \<leftarrow> typ x; bs \<leftarrow> infer_pattern ge p a;
         (b',y,t) \<leftarrow> branches bs b alt; finish (EIfLet p x b' y) t }
    | EMatch e arms \<Rightarrow> do { x \<leftarrow> visit e None; t \<leftarrow> typ x;
         ys \<leftarrow> list_i (\<lambda>arm. case arm of Arm p g rhs \<Rightarrow> do { bs \<leftarrow> infer_pattern ge p t;
            let sub = infer_node_at prev ge m (bs @ env) ret;
            guard \<leftarrow> opt_i (\<lambda>c. sub c (Some TyBool)) g;
            y \<leftarrow> sub rhs None; u \<leftarrow> typ y; pure_i (Arm p guard y,u) }) arms;
         u \<leftarrow> join_branches (map snd ys); finish (EMatch x (map fst ys)) u }
    | EAssign e rhs \<Rightarrow> do { x \<leftarrow> visit e None; t \<leftarrow> typ x;
         y \<leftarrow> visit rhs (Some t); defer_write False env x; finish (EAssign x y) TyUnit }
    | EAssignOp op e rhs \<Rightarrow> do { guard_i (compound_operator op); x \<leftarrow> visit e None; t \<leftarrow> typ x;
         y \<leftarrow> visit rhs (if op \<in> {OpShl,OpShr} then None else Some t); u \<leftarrow> typ y;
         defer_i (ObBinOp op t u t); defer_write True env x; finish (EAssignOp op x y) TyUnit }
    | _ \<Rightarrow> lift_i None)"

text \<open>The printing frontend preserves source annotations. The execution
  frontend records the resolved local type while Self is still in scope.\<close>
fun infer_body_with :: "bool \<Rightarrow> (inference \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> fn_decl \<Rightarrow> fn_decl option) \<Rightarrow>
  (genv \<Rightarrow> path_id \<Rightarrow> ty \<Rightarrow> ty option) \<Rightarrow> inference \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> local_types \<Rightarrow> ty \<Rightarrow> blk \<Rightarrow> ty option \<Rightarrow> (blk \<times> ty) infer" where
  "infer_body_with typed check_local norm prev ge m env ret (Body [] tail) want = (case tail of None \<Rightarrow> pure_i (Body [] None, TyUnit)
    | Some e \<Rightarrow> do { x \<leftarrow> infer_node_at prev ge m env ret e want; t \<leftarrow> lift_i (typeof_expr x); pure_i (Body [] (Some x),t) })"
| "infer_body_with typed check_local norm prev ge m env ret (Body (s # ss) tail) want = (let visit = infer_node_at prev ge m env ret in do {
    (s',env',abrupt) \<leftarrow> (case s of SLet p ann init \<Rightarrow> do {
       expected \<leftarrow> opt_i (lift_i \<circ> norm ge m) ann;
       x \<leftarrow> opt_i (\<lambda>e. visit e expected) init;
       t \<leftarrow> lift_i (case expected of Some t \<Rightarrow> Some t | None \<Rightarrow> Option.bind x typeof_expr);
       bs \<leftarrow> infer_pattern ge p t; pure_i (SLet p (if typed then expected else ann) x,uninitialized_bindings x bs @ env,False) }
     | SExpr e semi \<Rightarrow> do { x \<leftarrow> visit e None; pure_i (SExpr x semi,after_assignment x env,typeof_expr x = Some TyNever) }
     | SReturn e \<Rightarrow> do { guard_i (e \<noteq> None \<or> ret = TyUnit);
         x \<leftarrow> opt_i (\<lambda>e. visit e (Some ret)) e; pure_i (SReturn x,env,True) }
     | SMacro _ \<Rightarrow> lift_i None
     | SLocalFn f \<Rightarrow> do { g \<leftarrow> lift_i (check_local prev ge m f); pure_i (SLocalFn g,env,False) }
     | SBreak \<Rightarrow> pure_i (SBreak,env,True)
     | SContinue \<Rightarrow> pure_i (SContinue,env,True));
    (b,u) \<leftarrow> infer_body_at prev ge m env' ret (Body ss tail) want;
    pure_i (case b of Body stmts e \<Rightarrow> (Body (s' # stmts) e, if abrupt then TyNever else u)) })"

abbreviation infer_body where "infer_body \<equiv> infer_body_with False infer_decl_with decl_type"

definition inference_step :: "inference \<Rightarrow> inference" where
  "inference_step prev = \<lparr>infer_node_at = infer_node prev, infer_body_at = infer_body prev\<rparr>"

primrec inference_fuel :: "nat \<Rightarrow> inference" where
  "inference_fuel 0 = \<lparr>infer_node_at = (\<lambda>_ _ _ _ _ _. lift_i None),
                        infer_body_at = (\<lambda>_ _ _ _ _ _. lift_i None)\<rparr>"
| "inference_fuel (Suc k) = inference_step (inference_fuel k)"

fun infer_fn :: "genv \<Rightarrow> path_id \<Rightarrow> fn_decl \<Rightarrow> fn_decl option" where
  "infer_fn ge m (FnDecl a v sig b) = infer_decl_with (inference_fuel (Suc (2 * size b + 2))) ge m (FnDecl a v sig b)"

fun infer_leaf :: "genv \<Rightarrow> path_id \<Rightarrow> item \<Rightarrow> item option" where
  "infer_leaf ge m (IFn f) = map_option IFn (infer_fn ge m f)"
| "infer_leaf ge m (IConst v n t e) = do { u \<leftarrow> decl_type ge m t;
     (x,s) \<leftarrow> run_infer (infer_node_at (inference_fuel (Suc (2 * size e + 2))) ge m [] u e (Some u)) empty_istate;
     final \<leftarrow> finish_inference ge s;
     let typed = map_expr (fill_annotation final) x;
     if fold_expr concrete_slot typed then Some (IConst v n t typed) else None }"
| "infer_leaf ge m (IImpl a [] None t [] fs) = (if list_all is_method fs then map_option (IImpl a [] None t [] \<circ> map IFn) (ty_map_options (infer_fn ge m) (impl_functions fs)) else None)"
| "infer_leaf ge m i = (if wf_mono_item i then Some i else None)"

fun infer_nested :: "nat \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> item \<Rightarrow> item option" where
  "infer_nested 0 ge m i = None"
| "infer_nested (Suc k) ge m i = (case i of IMod v n (Some xs) \<Rightarrow>
       map_option (IMod v n \<circ> Some) (ty_map_options (infer_nested k ge (m @ [n])) xs)
     | IAttributed attrs x \<Rightarrow> map_option (IAttributed attrs) (infer_nested k ge m x)
     | IModuleLints lints xs \<Rightarrow> map_option (IModuleLints lints) (ty_map_options (infer_nested k ge m) xs)
     | _ \<Rightarrow> infer_leaf ge m i)"

definition infer_item :: "genv \<Rightarrow> path_id \<Rightarrow> item \<Rightarrow> item option" where
  "infer_item ge m i = infer_nested (Suc (size i)) ge m i"

fun infer_crate :: "genv \<Rightarrow> crate \<Rightarrow> crate option" where
  "infer_crate ge (Crate tab ms) = map_option (Crate tab) (ty_map_options
    (\<lambda>md. case md of Module m xs \<Rightarrow> map_option (Module m) (ty_map_options (infer_item ge m) xs)) ms)"


text \<open>Checking reads the annotations on the candidate tree. Each expression must
  carry its inferred type, each variable must belong to the current scope, and
  each call must agree with its declaration. Only the empty type-variable
  context is admitted for monomorphic programs.\<close>

definition accepts :: "ty \<Rightarrow> ty \<Rightarrow> bool" where "accepts expected actual = (actual = expected \<or> actual = TyNever)"

fun call_types :: "expr list \<Rightarrow> ty list \<Rightarrow> bool" where
  "call_types [] [] = True"
| "call_types (e # es) (t # ts) = ((case typeof_expr e of Some u \<Rightarrow> accepts t u | None \<Rightarrow> False) \<and> call_types es ts)"
| "call_types _ _ = False"

fun stmt_flow :: "stmt \<Rightarrow> bool" where
  "stmt_flow (SReturn _) = True"
| "stmt_flow (SExpr e _) = (typeof_expr e = Some TyNever)"
| "stmt_flow _ = False"

fun block_type :: "blk \<Rightarrow> ty option" where
  "block_type (Body ss tail) = (if list_ex stmt_flow ss then Some TyNever
    else case tail of None \<Rightarrow> Some TyUnit | Some e \<Rightarrow> typeof_expr e)"

fun annotated_rule :: "genv \<Rightarrow> path_id \<Rightarrow> local_types \<Rightarrow> ekind \<Rightarrow> ty \<Rightarrow> bool" where
  "annotated_rule ge m env (ELit l) t = (lit_type (Some t) l = Some t)"
| "annotated_rule ge m env (EVar x) t = (var_type ge env x = Some t)"
| "annotated_rule ge m env (EPath p ts) t = (ts = [] \<and> Option.bind (resolved_path p) (global_type ge) = Some t)"
| "annotated_rule ge m env (ETuple xs) t = (map_option TyTuple (ty_map_options typeof_expr xs) = Some t)"
| "annotated_rule ge m env (ECall f ts args) t = (ts = [] \<and>
      (case typeof_expr f of Some (TyDynFn ps u) \<Rightarrow> t = u \<and> call_types args ps | _ \<Rightarrow> False))"
| "annotated_rule ge m env (ECtor p ts xs) t = (ts = [] \<and> (case Option.bind (resolved_path p) (ctor_sig ge) of
      Some (FTuple _,us,u) \<Rightarrow> u = t \<and> call_types xs us | Some (FUnit,[],u) \<Rightarrow> u = t \<and> xs = [] | _ \<Rightarrow> False))"
| "annotated_rule ge m env (EStruct p ts fs) t = (ts = [] \<and> (case Option.bind (resolved_path p) (ctor_sig ge) of
      Some (FNamed gs,us,u) \<Rightarrow> u = t \<and> distinct (map fst fs) \<and> length fs = length gs \<and>
        list_all (\<lambda>(n,e). case map_of (zip (map (fst \<circ> snd) gs) us) n of None \<Rightarrow> False
                             | Some v \<Rightarrow> call_types [e] [v]) fs | _ \<Rightarrow> False))"
| "annotated_rule ge m env (EField e f) t = (Option.bind (typeof_expr e) (\<lambda>u. project_ty ge u f) = Some t)"
| "annotated_rule ge m env (EUnOp op e) t = (case typeof_expr e of Some u \<Rightarrow>
     (case op of OpDeref \<Rightarrow> deref_type u = Some t | OpNot \<Rightarrow> u = t \<and> (integer_ty u \<or> u = TyBool)
      | OpNeg \<Rightarrow> u = t \<and> u \<in> TyInt ` {I8,I16,I32,I64,I128,Isize}) | _ \<Rightarrow> False)"
| "annotated_rule ge m env (EBinOp op l r) t = ((do { a \<leftarrow> typeof_expr l; b \<leftarrow> typeof_expr r; binary_type op a b }) = Some t)"
| "annotated_rule ge m env (ECast e u) t = (decl_type ge m u = Some t \<and> integer_ty t \<and>
      (case typeof_expr e of Some a \<Rightarrow> integer_ty a \<or> a = TyBool | _ \<Rightarrow> False))"
| "annotated_rule ge m env (EBorrow mode e) t = (map_option (TyRef None mode) (typeof_expr e) = Some t)"
| "annotated_rule ge m env (EMethod e n ts args target) t = (n = SYM_CLONE \<and> ts = [] \<and> args = [] \<and>
     target = Some [SYM_CLONE] \<and> Option.bind (typeof_expr e) (clone_result ge) = Some t)"
| "annotated_rule ge m env (EBoxNew path e) t = (standard_new ge m path CBox \<and> map_option TyBox (typeof_expr e) = Some t)"
| "annotated_rule ge m env (ERcNew path e) t = (standard_new ge m path CRc \<and> map_option TyRc (typeof_expr e) = Some t)"
| "annotated_rule ge m env (EIdentity p ts e) t = (typeof_expr e = Some t \<and>
     standard_path ge m p [''std'',''convert'',''identity''] False \<and>
     (ts = [] \<or> (case ts of [u] \<Rightarrow> decl_type ge m u = Some t | _ \<Rightarrow> False)))"
| "annotated_rule ge m env (EPanic msg) t = (standard_panic_macro ge m \<and> t = TyNever)"
| "annotated_rule ge m env (EBlock b) t = (block_type b = Some t)"
| "annotated_rule ge m env (EIf c b alt) t = (call_types [c] [TyBool] \<and>
     (case block_type b of Some u \<Rightarrow> accepts t u | _ \<Rightarrow> False) \<and>
     (case alt of None \<Rightarrow> t = TyUnit | Some e \<Rightarrow> call_types [e] [t]))"
| "annotated_rule ge m env (EIfLet p e b alt) t =
     ((case block_type b of Some u \<Rightarrow> accepts t u | _ \<Rightarrow> False) \<and>
      (case alt of None \<Rightarrow> t = TyUnit | Some e \<Rightarrow> call_types [e] [t]))"
| "annotated_rule ge m env (EMatch e arms) t = (arms \<noteq> [] \<and> list_all
     (\<lambda>arm. case arm of Arm _ _ body \<Rightarrow> call_types [body] [t]) arms)"
| "annotated_rule ge m env (EAssign e rhs) t = (t = TyUnit \<and> assign_writable env e \<and>
     (case typeof_expr e of Some u \<Rightarrow> call_types [rhs] [u] | _ \<Rightarrow> False))"
| "annotated_rule ge m env (EAssignOp op e rhs) t = (t = TyUnit \<and> compound_operator op \<and> compound_writable env e \<and>
     (case (typeof_expr e, typeof_expr rhs) of (Some u, Some v) \<Rightarrow> binary_type op u v = Some u
      | _ \<Rightarrow> False))"
| "annotated_rule ge m env _ t = False"

fun check_decl_with :: "(genv \<Rightarrow> path_id \<Rightarrow> local_types \<Rightarrow> ty \<Rightarrow> stmt list \<Rightarrow> expr option \<Rightarrow> bool) \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> fn_decl \<Rightarrow> bool" where
  "check_decl_with test ge m (FnDecl attrs v (FnSig n gs args rt ws) (Body ss tail)) =
     (gs = [] \<and> ws = [] \<and> (case ty_map_options (\<lambda>(p,t). do { u \<leftarrow> decl_type ge m t; pattern_types ge p u }) args of
       None \<Rightarrow> False | Some bs \<Rightarrow> (case decl_type ge m (case_option TyUnit id rt) of None \<Rightarrow> False | Some ret \<Rightarrow>
          test (enter_block ge m (Body ss tail)) m (concat bs) ret ss tail \<and>
          (case block_type (Body ss tail) of None \<Rightarrow> False | Some t \<Rightarrow> accepts ret t))))"

fun check_expr :: "nat \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> local_types \<Rightarrow> ty \<Rightarrow> expr \<Rightarrow> bool"
and check_stmts :: "nat \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> local_types \<Rightarrow> ty \<Rightarrow> stmt list \<Rightarrow> expr option \<Rightarrow> bool" where
  "check_expr 0 ge m env ret e = False"
| "check_expr (Suc k) ge m env ret (Expr node ann) = (let check = check_expr k ge m env ret;
    block = (\<lambda>b. case b of Body ss tail \<Rightarrow> check_stmts k (enter_block ge m b) m env ret ss tail)
    in (case ann of None \<Rightarrow> False | Some t \<Rightarrow> annotated_rule ge m env node t) \<and> (case node of
       ETuple es \<Rightarrow> list_all check es | ECtor _ _ es \<Rightarrow> list_all check es
     | EStruct _ _ fs \<Rightarrow> list_all (check \<circ> snd) fs | EField e _ \<Rightarrow> check e
     | EUnOp OpNeg (Expr (ELit (LInt n suffix)) inner_ann) \<Rightarrow>
         (case ann of Some (TyInt i) \<Rightarrow> inner_ann = ann \<and> lit_in_range True (TyInt i) (LInt n suffix)
          | _ \<Rightarrow> False)
     | EUnOp _ e \<Rightarrow> check e | EBinOp _ a b \<Rightarrow> check a \<and> check b | ECast e _ \<Rightarrow> check e
     | EBorrow _ e \<Rightarrow> check e | ECall f ts args \<Rightarrow> check f \<and> list_all check args
     | EMethod e _ _ _ _ \<Rightarrow> check e | EBoxNew path e \<Rightarrow> check e | ERcNew path e \<Rightarrow> check e | EIdentity _ _ e \<Rightarrow> check e
     | EBlock b \<Rightarrow> block b | EIf e b alt \<Rightarrow> check e \<and> block b \<and> all_opt check alt
     | EIfLet p e (Body ss tail) alt \<Rightarrow> check e \<and> all_opt check alt \<and>
         (case Option.bind (typeof_expr e) (pattern_types ge p) of None \<Rightarrow> False | Some bs \<Rightarrow>
           check_stmts k (enter_block ge m (Body ss tail)) m (bs @ env) ret ss tail)
     | EMatch e arms \<Rightarrow> check e \<and> (case typeof_expr e of None \<Rightarrow> False | Some u \<Rightarrow> list_all
         (\<lambda>arm. case arm of Arm p g body \<Rightarrow> (case pattern_types ge p u of None \<Rightarrow> False | Some bs \<Rightarrow>
           let sub = check_expr k ge m (bs @ env) ret in sub body \<and>
             all_opt (\<lambda>c. sub c \<and> call_types [c] [TyBool]) g)) arms)
     | EAssign a b \<Rightarrow> check a \<and> check b
     | EAssignOp _ a b \<Rightarrow> check a \<and> check b | _ \<Rightarrow> True))"
| "check_stmts 0 ge m env ret ss tail = False"
| "check_stmts (Suc k) ge m env ret [] tail = all_opt (check_expr k ge m env ret) tail"
| "check_stmts (Suc k) ge m env ret (s # ss) tail = (let check = check_expr k ge m env ret;
     next = (\<lambda>bs. check_stmts k ge m (bs @ env) ret ss tail) in case s of
       SLet p a init \<Rightarrow> (let expected = (case a of None \<Rightarrow> Option.bind init typeof_expr | Some t \<Rightarrow> decl_type ge m t)
         in case expected of None \<Rightarrow> False | Some t \<Rightarrow> all_opt (\<lambda>e. check e \<and> call_types [e] [t]) init \<and>
              (case pattern_types ge p t of Some bs \<Rightarrow> next (uninitialized_bindings init bs) | None \<Rightarrow> False))
     | SExpr e _ \<Rightarrow> check e \<and> check_stmts k ge m (after_assignment e env) ret ss tail
     | SReturn e \<Rightarrow> (case e of None \<Rightarrow> ret = TyUnit | Some x \<Rightarrow> check x \<and> call_types [x] [ret]) \<and> next []
     | SLocalFn (FnDecl a v (FnSig n [] args result []) (Body stmts expr)) \<Rightarrow>
         (case ty_map_options (\<lambda>(p,t). do { u \<leftarrow> decl_type ge m t; pattern_types ge p u }) args of None \<Rightarrow> False
          | Some bs \<Rightarrow> (case decl_type ge m (case_option TyUnit id result) of None \<Rightarrow> False | Some out \<Rightarrow>
             check_stmts k (enter_block ge m (Body stmts expr)) m (concat bs) out stmts expr \<and>
             (case block_type (Body stmts expr) of None \<Rightarrow> False | Some t \<Rightarrow> accepts out t))) \<and> next []
     | _ \<Rightarrow> False)"

inductive wt_expr :: "ty_context \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> local_types \<Rightarrow> ty \<Rightarrow> expr \<Rightarrow> ty \<Rightarrow> bool" where
  checked_expression: "check_expr k ge m env ret e \<Longrightarrow> typeof_expr e = Some t \<Longrightarrow> wt_expr [] ge m env ret e t"

inductive wt_stmt :: "ty_context \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> local_types \<Rightarrow> ty \<Rightarrow> stmt \<Rightarrow> bool" where
  checked_statement: "check_stmts k ge m env ret [s] None \<Longrightarrow> wt_stmt [] ge m env ret s"

fun check_fn :: "genv \<Rightarrow> path_id \<Rightarrow> fn_decl \<Rightarrow> bool" where
  "check_fn ge m (FnDecl a v sig b) = check_decl_with (check_stmts (Suc (2 * size b + 2))) ge m (FnDecl a v sig b)"

fun check_item :: "genv \<Rightarrow> path_id \<Rightarrow> item \<Rightarrow> bool" where
  "check_item ge m (IFn f) = check_fn ge m f"
| "check_item ge m (IConst v n t e) = (case decl_type ge m t of None \<Rightarrow> False | Some u \<Rightarrow>
     check_expr (Suc (2 * size e + 2)) ge m [] u e \<and> call_types [e] [u])"
| "check_item ge m (IMod _ _ (Some _)) = False"
| "check_item ge m (IImpl a gs tr t ws fs) = (gs = [] \<and> tr = None \<and> wf_mono_ty t \<and> ws = [] \<and> list_all is_method fs \<and> list_all (check_fn ge m) (impl_functions fs))"
| "check_item ge m i = wf_mono_item i"

fun check_module :: "genv \<Rightarrow> module \<Rightarrow> bool" where
  "check_module ge md = (wf_mono_module md \<and> list_all (\<lambda>(q,i). check_item ge q i) (module_items md))"

inductive wt_crate :: "genv \<Rightarrow> crate \<Rightarrow> bool" where
  checked_modules: "list_all (check_module ge) ms \<Longrightarrow> wt_crate ge (Crate tab ms)"

fun elaborate_crate :: "genv \<Rightarrow> crate \<Rightarrow> crate option" where
  "elaborate_crate ge c = (case certify_surface c (infer_crate ge c) of None \<Rightarrow> None | Some (Crate tab ms) \<Rightarrow>
      if list_all (check_module ge) ms then Some (Crate tab ms) else None)"

theorem elaborate_sound: "elaborate_crate ge c = Some c' \<Longrightarrow> wt_crate ge c'"
  by (auto split: option.splits crate.splits if_splits intro: wt_crate.intros)

end
