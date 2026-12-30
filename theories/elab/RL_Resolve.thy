theory RL_Resolve
  imports RL_Env
begin

datatype 'a fresh = Fresh (run_fresh: "nat \<Rightarrow> ('a \<times> nat) option")

definition pure_f :: "'a \<Rightarrow> 'a fresh" where
  "pure_f x = Fresh (\<lambda>n. Some (x,n))"

definition lift_f :: "'a option \<Rightarrow> 'a fresh" where
  "lift_f x = Fresh (\<lambda>n. map_option (\<lambda>v. (v,n)) x)"

definition bind_f :: "'a fresh \<Rightarrow> ('a \<Rightarrow> 'b fresh) \<Rightarrow> 'b fresh" where
  "bind_f a f = Fresh (\<lambda>n. Option.bind (run_fresh a n) (\<lambda>(x,k). run_fresh (f x) k))"

adhoc_overloading Monad_Syntax.bind == bind_f

fun list_f :: "('a \<Rightarrow> 'b fresh) \<Rightarrow> 'a list \<Rightarrow> 'b list fresh" where
  "list_f f [] = pure_f []"
| "list_f f (x # xs) = do { y \<leftarrow> f x; ys \<leftarrow> list_f f xs; pure_f (y # ys) }"

fun opt_f :: "('a \<Rightarrow> 'b fresh) \<Rightarrow> 'a option \<Rightarrow> 'b option fresh" where
  "opt_f f None = pure_f None"
| "opt_f f (Some x) = do { y \<leftarrow> f x; pure_f (Some y) }"

definition fresh_local :: "sym_id \<Rightarrow> ast_index fresh" where
  "fresh_local s = Fresh (\<lambda>n. map_option (\<lambda>i. (i, Suc n)) (checked_index n))"

type_synonym scope = "(sym_id \<times> ast_index) list"

definition value_paths :: "genv \<Rightarrow> unit path_table" where
  "value_paths ge = map (\<lambda>p. (p,())) (map fst (fn_table ge) @ [p. (p,_,fs) \<leftarrow> ctor_table ge, (case fs of FNamed _ \<Rightarrow> False | _ \<Rightarrow> True)] @ map fst (const_table ge))"

definition resolve_ref :: "genv \<Rightarrow> 'a path_table \<Rightarrow> path_id \<Rightarrow> path_ref \<Rightarrow> path_ref fresh" where
  "resolve_ref ge tbl m p = lift_f (map_option (\<lambda>q. PathRef (written_path p) (Some q))
     (lookup_path ge tbl m (written_path p)))"

fun local_symbol :: "ident \<Rightarrow> sym_id option" where
  "local_symbol (Raw s) = Some s"
| "local_symbol (Local s u) = Some s"
| "local_symbol _ = None"

definition resolve_ident :: "genv \<Rightarrow> path_id \<Rightarrow> scope \<Rightarrow> ident \<Rightarrow> ident fresh" where
  "resolve_ident ge m env x = (let get = (\<lambda>s. case map_of env s of Some y \<Rightarrow> Some (Local s y)
      | None \<Rightarrow> map_option (Global s) (case local_fn_path ge s of Some p \<Rightarrow> Some p | None \<Rightarrow> lookup_path ge (value_paths ge) m [s]))
    in lift_f (case x of Raw s \<Rightarrow> get s | Local s _ \<Rightarrow> get s | Global s _ \<Rightarrow> get s | Gen _ \<Rightarrow> None))"

definition option_pattern :: "genv \<Rightarrow> path_id \<Rightarrow> path_id \<Rightarrow> path_id option" where
  "option_pattern ge m path = (case (path, checked_option (symbols ge)) of
    ([n], Some (p,none,some)) \<Rightarrow>
      (if late_types ge \<and> (n = none \<or> n = some) \<and>
          lookup_path_hits ge (value_paths ge) m [n] = [] \<and>
          external_crate_is_visible ge m (name_text (symbols ge) n)
       then Some (p @ [n]) else None)
    | _ \<Rightarrow> None)"

definition pattern_constructor :: "genv \<Rightarrow> path_id \<Rightarrow> path_ref \<Rightarrow> path_ref fresh" where
  "pattern_constructor ge m path = (case option_pattern ge m (written_path path) of
       Some q \<Rightarrow> pure_f (PathRef (written_path path) (Some q))
     | None \<Rightarrow> resolve_ref ge (ctor_table ge) m path)"

definition bare_pattern_ctor :: "genv \<Rightarrow> path_id \<Rightarrow> sym_id \<Rightarrow> path_id option" where
  "bare_pattern_ctor ge m s = (case option_pattern ge m [s] of Some q \<Rightarrow> Some q | None \<Rightarrow> do { p \<leftarrow> lookup_path ge (value_paths ge) m [s];
     (_,fs) \<leftarrow> map_of (ctor_table ge) p;
     case fs of FNamed _ \<Rightarrow> None | _ \<Rightarrow> Some p })"

primrec mark_pattern :: "genv \<Rightarrow> path_id \<Rightarrow> pat \<Rightarrow> pat" where
  "mark_pattern ge m PWild = PWild"
| "mark_pattern ge m (PRawIdent s) = (if late_types ge \<and> standard_container ge m [s] CPhantom
     then PCtor (PathRef [s] (Some [])) None else case bare_pattern_ctor ge m s of None \<Rightarrow> PVar Shared (Raw s)
     | Some p \<Rightarrow> PCtor (PathRef [s] (Some p)) None)"
| "mark_pattern ge m (PVar k x) = PVar k x"
| "mark_pattern ge m (PAt k x p) = PAt k x (mark_pattern ge m p)"
| "mark_pattern ge m (PLit l) = PLit l"
| "mark_pattern ge m (PRef k p) = PRef k (mark_pattern ge m p)"
| "mark_pattern ge m (PTuple ps) = PTuple (map (mark_pattern ge m) ps)"
| "mark_pattern ge m (PCtor p ps) = PCtor p (map_option (map (mark_pattern ge m)) ps)"
| "mark_pattern ge m (PAssocUnit p ts n) = PAssocUnit p ts n"
| "mark_pattern ge m (PStruct p fs rest) = PStruct p (map (map_prod id (mark_pattern ge m)) fs) rest"
| "mark_pattern ge m (POr ps) = POr (map (mark_pattern ge m) ps)"
| "mark_pattern ge m (PRange lo k hi) = PRange lo k hi"

definition bound_ident :: "scope \<Rightarrow> ident \<Rightarrow> ident fresh" where
  "bound_ident env x = lift_f (Option.bind (local_symbol x) (\<lambda>s. map_option (Local s) (map_of env s)))"

definition require_f :: "bool \<Rightarrow> unit fresh" where
  "require_f ok = lift_f (if ok then Some () else None)"

definition can_bind_name :: "genv \<Rightarrow> path_id \<Rightarrow> ident \<Rightarrow> bool" where
  "can_bind_name ge m x = (case local_symbol x of None \<Rightarrow> False | Some n \<Rightarrow>
     (case lookup_path_hits ge (value_paths ge) m [n] of [] \<Rightarrow> True | [p] \<Rightarrow>
        map_of (const_table ge) p = None \<and> map_of (ctor_table ge) p = None | _ \<Rightarrow> False))"

fun ctor_pat_shape :: "fields \<Rightarrow> pat list option \<Rightarrow> bool" where
  "ctor_pat_shape FUnit None = True"
| "ctor_pat_shape (FTuple ts) (Some ps) = (length ts = length ps)"
| "ctor_pat_shape _ _ = False"

fun bind_pat :: "nat \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> scope \<Rightarrow> pat \<Rightarrow> pat fresh" where
  "bind_pat 0 ge m env p = lift_f None"
| "bind_pat (Suc k) ge m env p = (let sub = bind_pat k ge m env;
      ctor = pattern_constructor ge m
    in case p of
      PVar u x \<Rightarrow> do { require_f (can_bind_name ge m x); y \<leftarrow> bound_ident env x; pure_f (PVar u y) }
    | PAt u x q \<Rightarrow> do { require_f (can_bind_name ge m x); y \<leftarrow> bound_ident env x; r \<leftarrow> sub q; pure_f (PAt u y r) }
    | PRef u q \<Rightarrow> do { r \<leftarrow> sub q; pure_f (PRef u r) }
    | PTuple ps \<Rightarrow> do { qs \<leftarrow> list_f sub ps; pure_f (PTuple qs) }
    | PCtor path ps \<Rightarrow> (if late_types ge \<and> standard_container ge m (written_path path) CPhantom
         then do { require_f (ps = None); pure_f (PCtor (PathRef (written_path path) (Some [])) None) }
         else do { target \<leftarrow> ctor path;
        (_,shape) \<leftarrow> lift_f (Option.bind (resolved_path target) (\<lambda>p. map_of (ctor_table (pattern_env ge p)) p));
        require_f (ctor_pat_shape shape ps); qs \<leftarrow> opt_f (list_f sub) ps; pure_f (PCtor target qs) })
    | PAssocUnit path ts n \<Rightarrow> do {
        target \<leftarrow> ctor (source_path (written_path path @ [n]));
        (_,shape) \<leftarrow> lift_f (Option.bind (resolved_path target) (map_of (ctor_table ge)));
        require_f (shape = FUnit); pure_f (PCtor target None) }
    | PStruct path fs rest \<Rightarrow> do { target \<leftarrow> ctor path;
        (_,shape) \<leftarrow> lift_f (Option.bind (resolved_path target) (map_of (ctor_table ge)));
        require_f (case shape of FNamed members \<Rightarrow> distinct (map fst fs) \<and>
          list_all (\<lambda>n. n \<in> set (map (fst \<circ> snd) members)) (map fst fs) \<and>
          (rest \<or> length members = length fs) | _ \<Rightarrow> False);
        gs \<leftarrow> list_f (\<lambda>(n,q). do { r \<leftarrow> sub q; pure_f (n,r) }) fs; pure_f (PStruct target gs rest) }
    | POr ps \<Rightarrow> do { qs \<leftarrow> list_f sub ps;
        require_f (case map pat_bindings qs of [] \<Rightarrow> False | bs # bss \<Rightarrow>
          distinct bs \<and> list_all (\<lambda>xs. distinct xs \<and> set xs = set bs) bss);
        pure_f (POr qs) }
    | _ \<Rightarrow> pure_f p)"

definition resolve_pattern :: "genv \<Rightarrow> path_id \<Rightarrow> pat \<Rightarrow> pat fresh" where
  "resolve_pattern ge m p = (let q = mark_pattern ge m p;
     names = remdups (List.map_filter local_symbol (pat_bindings q))
   in do { ids \<leftarrow> list_f fresh_local names; bound \<leftarrow> bind_pat (Suc (size q)) ge m (zip names ids) q;
           require_f (distinct (pat_bindings bound)); pure_f bound })"

definition bindings :: "pat \<Rightarrow> scope" where
  "bindings p = List.map_filter (\<lambda>x. case x of Local s uid \<Rightarrow> Some (s,uid) | _ \<Rightarrow> None) (pat_bindings p)"

fun resolve_type :: "nat \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> ty \<Rightarrow> ty fresh" where
  "resolve_type 0 ge m t = lift_f None"
| "resolve_type (Suc k) ge m t = (let sub = resolve_type k ge m in case t of
     TyAdt p [] \<Rightarrow> do { q \<leftarrow> resolve_ref ge (type_namespace ge) m p;
                         pure_f (TyAdt q []) }
   | TyTuple ts \<Rightarrow> do { us \<leftarrow> list_f sub ts; pure_f (TyTuple us) }
   | TyBox a \<Rightarrow> do { b \<leftarrow> sub a; pure_f (TyBox b) }
   | TyRc a \<Rightarrow> do { b \<leftarrow> sub a; pure_f (TyRc b) }
   | TyContainer p k a \<Rightarrow> (if k = CPhantom \<or> \<not> standard_container ge m p k then lift_f None
       else do { b \<leftarrow> sub a; pure_f (TyContainer p k b) })
   | TyRef l u a \<Rightarrow> do { b \<leftarrow> sub a; pure_f (TyRef l u b) }
   | _ \<Rightarrow> (if wf_mono_ty t then pure_f t else lift_f None))"

definition resolved_ty :: "genv \<Rightarrow> path_id \<Rightarrow> ty \<Rightarrow> ty fresh" where
  "resolved_ty ge m t = (if late_types ge then pure_f t else resolve_type (Suc (size t)) ge m t)"

fun resolve_decl_with :: "(genv \<Rightarrow> path_id \<Rightarrow> scope \<Rightarrow> blk \<Rightarrow> blk fresh) \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> fn_decl \<Rightarrow> fn_decl fresh" where
  "resolve_decl_with visit ge m (FnDecl a v (FnSig n gs params ret ws) b) = do {
     args \<leftarrow> list_f (\<lambda>(p,t). do { q \<leftarrow> resolve_pattern ge m p; u \<leftarrow> resolved_ty ge m t; pure_f (q,u) }) params;
     require_f (distinct (concat (map (map fst \<circ> bindings \<circ> fst) args)));
     out \<leftarrow> opt_f (resolved_ty ge m) ret;
     body \<leftarrow> visit (enter_block ge m b) m (concat (map (bindings \<circ> fst) args)) b;
     pure_f (FnDecl a v (FnSig n gs args out ws) body) }"

text \<open>Resolve each let-chain operand in its prefix scope. The else branch
  is resolved in the original scope and is never captured by a new binder.\<close>
fun resolve_conditions ::
  "(scope \<Rightarrow> expr \<Rightarrow> expr fresh) \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> scope \<Rightarrow> (pat option \<times> expr) list \<Rightarrow>
    ((pat option \<times> expr) list \<times> scope) fresh" where
  "resolve_conditions visit ge m env [] = pure_f ([],env)"
| "resolve_conditions visit ge m env ((p,c)#cs) = do {
     x \<leftarrow> visit env c; q \<leftarrow> opt_f (resolve_pattern ge m) p;
     (ys,env') \<leftarrow> resolve_conditions visit ge m (case_option [] bindings q @ env) cs;
     pure_f ((q,x)#ys,env') }"

text \<open>Recognize imported standard functions after checking lexical
  shadowing. The empty resolved path is reserved for built-in values. It
  cannot be the path of a declared item, including a block function.\<close>
fun written_callee :: "expr \<Rightarrow> (path_id \<times> ty list) option" where
  "written_callee (Expr (EVar (Raw n)) _) = Some ([n],[])"
| "written_callee (Expr (EPath p ts) _) = Some (written_path p,ts)"
| "written_callee _ = None"

definition primitive_qualifier :: "genv \<Rightarrow> path_id \<Rightarrow> path_id \<Rightarrow> int_ty option" where
  "primitive_qualifier ge m p = (case path_names (symbols ge) p of
      [s,n] \<Rightarrow> if external_crate_is_visible ge m s then
        (if s = ''u128'' then Some U128 else if s = ''i128'' then Some I128
         else if s = ''u32'' then Some U32 else None) else None
    | _ \<Rightarrow> None)"

definition primitive_checked_op :: "genv \<Rightarrow> path_id \<Rightarrow> path_id \<Rightarrow> bool" where
  "primitive_checked_op ge m p = (primitive_qualifier ge m p \<in> {Some U128,Some I128} \<and>
    last (path_names (symbols ge) p) \<in> {''checked_add'',''checked_sub'',''checked_mul'',
      ''checked_neg'',''checked_abs'',''checked_div'',''saturating_sub''})"

definition primitive_max :: "genv \<Rightarrow> path_id \<Rightarrow> path_id \<Rightarrow> bool" where
  "primitive_max ge m p = (primitive_qualifier ge m p = Some U32 \<and>
     last (path_names (symbols ge) p) = ''MAX'')"

definition standard_call :: "genv \<Rightarrow> path_id \<Rightarrow> scope \<Rightarrow> expr \<Rightarrow> expr list \<Rightarrow> ekind option" where
  "standard_call ge m env f xs = do {
      (p,ts) \<leftarrow> written_callee f;
      let std = standard_value ge m env p;
      if std [''std'',''convert'',''identity''] then
         (case xs of [x] \<Rightarrow> Some (EIdentity p ts x) | _ \<Rightarrow> None)
      else if late_types ge \<and> ts = [] then
        (if std [''std'',''ops'',''Not'',''not''] then
           (case xs of [x] \<Rightarrow> Some (EUnOp OpNot x) | _ \<Rightarrow> None)
         else if number_factory ge m p \<or> primitive_checked_op ge m p \<or> std [''std'',''string'',''String'',''from''] \<or>
             std [''std'',''string'',''String'',''new''] \<or> std [''std'',''panic'',''panic_any''] \<or>
             (path_names (symbols ge) p = [''char'',''from''] \<and> external_crate_is_visible ge m ''char'')
         then Some (ECall (Expr (EPath (PathRef p (Some [])) []) None) [] xs)
         else None) else None }"

definition builtin_value :: "genv \<Rightarrow> path_id \<Rightarrow> scope \<Rightarrow> path_id \<Rightarrow> bool" where
  "builtin_value ge m env p = (late_types ge \<and>
     (number_constant ge m p \<or> primitive_max ge m p \<or> path_names (symbols ge) p = [''Self''] \<or> standard_value ge m env p [''std'',''marker'',''PhantomData'']))"

fun resolve_expr :: "nat \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> scope \<Rightarrow> expr \<Rightarrow> expr fresh"
and resolve_block :: "nat \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> scope \<Rightarrow> blk \<Rightarrow> blk fresh" where
  "resolve_expr 0 ge m env e = lift_f None"
| "resolve_expr (Suc k) ge m env (Expr node ann) = (let sub = resolve_expr k ge m env;
    typ = resolved_ty ge m; ctor = resolve_ref ge (ctor_table ge) m in do {
    node' \<leftarrow> (case node of
       ELit l \<Rightarrow> pure_f (ELit l)
     | EVar x \<Rightarrow> (case x of Raw n \<Rightarrow>
         (if builtin_value ge m env [n] then pure_f (EPath (PathRef [n] (Some [])) [])
          else do { y \<leftarrow> resolve_ident ge m env x; pure_f (EVar y) })
         | _ \<Rightarrow> do { y \<leftarrow> resolve_ident ge m env x; pure_f (EVar y) })
     | EPath p ts \<Rightarrow> (if builtin_value ge m env (written_path p) then
           pure_f (EPath (PathRef (written_path p) (Some [])) ts)
         else do {
           q \<leftarrow> (case written_path p of [n] \<Rightarrow> (case local_fn_path ge n of
             Some r \<Rightarrow> pure_f (PathRef [n] (Some r)) | None \<Rightarrow> resolve_ref ge (value_paths ge) m p)
             | _ \<Rightarrow> resolve_ref ge (value_paths ge) m p);
           pure_f (EPath q ts) })
     | EAssocPath p ts n \<Rightarrow> do { q \<leftarrow> resolve_ref ge (value_paths ge) m (source_path (written_path p @ [n])); pure_f (EPath q ts) }
     | EArray es \<Rightarrow> do { xs \<leftarrow> list_f sub es; pure_f (EArray xs) }
     | EIndex a i \<Rightarrow> do { x \<leftarrow> sub a; y \<leftarrow> sub i; pure_f (EIndex x y) }
     | ELoop b \<Rightarrow> do { b' \<leftarrow> resolve_block k (enter_block ge m b) m env b; pure_f (ELoop b') }
     | EWhile c b \<Rightarrow> do { x \<leftarrow> sub c; b' \<leftarrow> resolve_block k (enter_block ge m b) m env b; pure_f (EWhile x b') }
     | ETraitCall tr t n ts es \<Rightarrow> do { path \<leftarrow> lift_f (lookup_path ge (trait_table ge) m tr);
         xs \<leftarrow> list_f sub es; pure_f (ETraitCall path t n ts xs) }
     | EClosure mv args ret e \<Rightarrow> do {
         params \<leftarrow> list_f (\<lambda>(p,t). do { q \<leftarrow> resolve_pattern ge m p; pure_f (q,t) }) args;
         let bs = concat (map (bindings \<circ> fst) params);
         require_f (distinct (map fst bs));
         x \<leftarrow> resolve_expr k ge m (bs @ env) e; pure_f (EClosure mv params ret x) }
     | ECtor p ts es \<Rightarrow> do { q \<leftarrow> ctor p; xs \<leftarrow> list_f sub es; pure_f (ECtor q ts xs) }
     | EStruct p ts fs \<Rightarrow> do { q \<leftarrow> ctor p; xs \<leftarrow> list_f (\<lambda>(n,e). do { x \<leftarrow> sub e; pure_f (n,x) }) fs;
         pure_f (EStruct q ts xs) }
     | ETuple es \<Rightarrow> do { xs \<leftarrow> list_f sub es; pure_f (ETuple xs) }
     | EField e f \<Rightarrow> do { x \<leftarrow> sub e; pure_f (EField x f) }
     | EUnOp op e \<Rightarrow> do { x \<leftarrow> sub e; pure_f (EUnOp op x) }
     | EBinOp op l r \<Rightarrow> do { a \<leftarrow> sub l; b \<leftarrow> sub r; pure_f (EBinOp op a b) }
     | ECast e t \<Rightarrow> do { x \<leftarrow> sub e; u \<leftarrow> typ t; pure_f (ECast x u) }
     | EBorrow u e \<Rightarrow> do { x \<leftarrow> sub e; pure_f (EBorrow u x) }
     | ECall f ts es \<Rightarrow> do { xs \<leftarrow> list_f sub es;
          case (if ts = [] then standard_call ge m env f xs else None) of Some k \<Rightarrow> pure_f k
          | None \<Rightarrow> do { g \<leftarrow> sub f; pure_f (ECall g ts xs) } }
     | EMethod e n ts es target \<Rightarrow> do { x \<leftarrow> sub e; xs \<leftarrow> list_f sub es; pure_f (EMethod x n ts xs None) }
     | EIdentity p ts e \<Rightarrow> (if standard_path ge m p [''std'', ''convert'', ''identity''] False
         then do { us \<leftarrow> list_f typ ts; x \<leftarrow> sub e; pure_f (EIdentity p us x) }
         else lift_f None)
     | EBoxNew p e \<Rightarrow> (if standard_new ge m p CBox
         then do { x \<leftarrow> sub e; pure_f (EBoxNew p x) } else lift_f None)
     | ERcNew p e \<Rightarrow> (if standard_new ge m p CRc
         then do { x \<leftarrow> sub e; pure_f (ERcNew p x) } else lift_f None)
     | EPanic msg \<Rightarrow> (if standard_panic_macro ge m then pure_f (EPanic msg) else lift_f None)
     | EBlock b \<Rightarrow> do { b' \<leftarrow> resolve_block k (enter_block ge m b) m env b; pure_f (EBlock b') }
     | EIf e b alt \<Rightarrow> do { x \<leftarrow> sub e; b' \<leftarrow> resolve_block k (enter_block ge m b) m env b; a \<leftarrow> opt_f sub alt; pure_f (EIf x b' a) }
     | EIfLetChain cs b alt \<Rightarrow> do {
         (qs,env') \<leftarrow> resolve_conditions (resolve_expr k ge m) ge m env cs;
         b' \<leftarrow> resolve_block k (enter_block ge m b) m env' b;
         a \<leftarrow> opt_f sub alt; pure_f (EIfLetChain qs b' a) }
     | EIfLet p e b alt \<Rightarrow> do {
         x \<leftarrow> sub e; q \<leftarrow> resolve_pattern ge m p;
         b' \<leftarrow> resolve_block k (enter_block ge m b) m (bindings q @ env) b;
         a \<leftarrow> opt_f sub alt; pure_f (EIfLet q x b' a) }
     | EMatch e arms \<Rightarrow> do { x \<leftarrow> sub e; ys \<leftarrow> list_f (\<lambda>arm. case arm of Arm p guard body \<Rightarrow> do {
          q \<leftarrow> resolve_pattern ge m p; let visit = resolve_expr k ge m (bindings q @ env);
          g \<leftarrow> opt_f visit guard; y \<leftarrow> visit body; pure_f (Arm q g y) }) arms; pure_f (EMatch x ys) }
     | EAssign l r \<Rightarrow> do { a \<leftarrow> sub l; b \<leftarrow> sub r; pure_f (EAssign a b) }
     | EAssignOp op l r \<Rightarrow> do { a \<leftarrow> sub l; b \<leftarrow> sub r; pure_f (EAssignOp op a b) });
    pure_f (Expr node' None) })"
| "resolve_block 0 ge m env b = lift_f None"
| "resolve_block (Suc k) ge m env (Body [] tail) = do {
     e \<leftarrow> opt_f (resolve_expr k ge m env) tail; pure_f (Body [] e) }"
| "resolve_block (Suc k) ge m env (Body (s # ss) tail) = (let sub = resolve_expr k ge m env in do {
     (stmt,scope') \<leftarrow> (case s of SLet p ann init \<Rightarrow> do {
        x \<leftarrow> opt_f sub init; q \<leftarrow> resolve_pattern ge m p; t \<leftarrow> opt_f (resolved_ty ge m) ann;
        pure_f (SLet q t x, bindings q @ env) }
      | SExpr e semi \<Rightarrow> do { x \<leftarrow> sub e; pure_f (SExpr x semi,env) }
      | SReturn e \<Rightarrow> do { x \<leftarrow> opt_f sub e; pure_f (SReturn x,env) }
      | SBreak \<Rightarrow> pure_f (SBreak,env) | SContinue \<Rightarrow> pure_f (SContinue,env)
      | SMacro _ \<Rightarrow> lift_f None
      | SLocalFn f \<Rightarrow> do {
          require_f (list_all (\<lambda>g. function_name f \<noteq> function_name g) [g. SLocalFn g \<leftarrow> ss]);
          g \<leftarrow> resolve_decl_with (resolve_block k) ge m f; pure_f (SLocalFn g,env) });
     b \<leftarrow> resolve_block k ge m scope' (Body ss tail);
     pure_f (case b of Body rest e \<Rightarrow> Body (stmt # rest) e) })"

fun resolve_function :: "genv \<Rightarrow> path_id \<Rightarrow> fn_decl \<Rightarrow> fn_decl fresh" where
  "resolve_function ge m (FnDecl a v sig b) =
     resolve_decl_with (resolve_block (Suc (2 * size b + 2))) ge m (FnDecl a v sig b)"

fun resolve_fields :: "genv \<Rightarrow> path_id \<Rightarrow> fields \<Rightarrow> fields fresh" where
  "resolve_fields ge m FUnit = pure_f FUnit"
| "resolve_fields ge m (FTuple fs) = do { xs \<leftarrow> list_f (\<lambda>(v,t). do { u \<leftarrow> resolved_ty ge m t; pure_f (v,u) }) fs; pure_f (FTuple xs) }"
| "resolve_fields ge m (FNamed fs) = do { xs \<leftarrow> list_f (\<lambda>(v,n,t). do { u \<leftarrow> resolved_ty ge m t; pure_f (v,n,u) }) fs; pure_f (FNamed xs) }"

fun resolve_leaf :: "genv \<Rightarrow> path_id \<Rightarrow> item \<Rightarrow> item fresh" where
  "resolve_leaf ge m (IFn f) = do { g \<leftarrow> resolve_function ge m f; pure_f (IFn g) }"
| "resolve_leaf ge m (IConst v n t e) = do { u \<leftarrow> resolved_ty ge m t;
     x \<leftarrow> resolve_expr (Suc (2 * size e + 2)) ge m [] e; pure_f (IConst v n u x) }"
| "resolve_leaf ge m (IEnum a v n g w vs) = do { xs \<leftarrow> list_f (\<lambda>(s,fs). do {
     gs \<leftarrow> resolve_fields ge m fs; pure_f (s,gs) }) vs; pure_f (IEnum a v n g w xs) }"
| "resolve_leaf ge m (IStruct a v n g w fs) = do { gs \<leftarrow> resolve_fields ge m fs; pure_f (IStruct a v n g w gs) }"
| "resolve_leaf ge m (IAlias v n g w t) = do { u \<leftarrow> resolved_ty ge m t; pure_f (IAlias v n g w u) }"
| "resolve_leaf ge m (IUse v u) = pure_f (IUse v u)"
| "resolve_leaf ge m (IMod v n None) = pure_f (IMod v n None)"
| "resolve_leaf ge m (IImpl a [] None t [] fs) = (if list_all is_method fs then do { u \<leftarrow> resolved_ty ge m t;
     gs \<leftarrow> list_f (resolve_function ge m) (impl_functions fs); pure_f (IImpl a [] None u [] (map IFn gs)) } else lift_f None)"
| "resolve_leaf ge m _ = lift_f None"

fun resolve_nested :: "nat \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> item \<Rightarrow> item fresh" where
  "resolve_nested 0 ge m i = lift_f None"
| "resolve_nested (Suc k) ge m i = (case i of IMod v n (Some xs) \<Rightarrow> do {
      ys \<leftarrow> list_f (resolve_nested k ge (m @ [n])) xs; pure_f (IMod v n (Some ys)) }
    | IAttributed attrs x \<Rightarrow> do { y \<leftarrow> resolve_nested k ge m x; pure_f (IAttributed attrs y) }
    | IModuleLints lints xs \<Rightarrow> do {
        ys \<leftarrow> list_f (resolve_nested k ge m) xs; pure_f (IModuleLints lints ys) }
    | _ \<Rightarrow> resolve_leaf ge m i)"

definition resolve_item :: "genv \<Rightarrow> path_id \<Rightarrow> item \<Rightarrow> item fresh" where
  "resolve_item ge m i = resolve_nested (Suc (size i)) ge m i"

fun resolve_modules :: "genv \<Rightarrow> crate \<Rightarrow> crate option" where
  "resolve_modules ge (Crate tab ms) = (if list_all wf_mono_module ms \<and> distinct (map fst (value_paths ge)) \<and>
     distinct (map fst (use_table ge)) then map_option (\<lambda>(xs,n). Crate tab xs) (run_fresh
    (list_f (\<lambda>md. case md of Module m items \<Rightarrow> do { xs \<leftarrow> list_f (resolve_item ge m) items; pure_f (Module m xs) }) ms) 0) else None)"


definition resolve_crate :: "genv \<Rightarrow> crate \<Rightarrow> crate option" where
  "resolve_crate ge c = certify_surface c (resolve_modules ge c)"

fun global_mentions :: "expr \<Rightarrow> path_id list \<Rightarrow> path_id list" where
  "global_mentions (Expr (EVar (Global _ p)) _) ps = p # ps"
| "global_mentions (Expr (EPath p _) _) ps = option_list (resolved_path p) @ ps"
| "global_mentions _ ps = ps"

definition references :: "expr \<Rightarrow> path_id list list \<Rightarrow> path_id list" where
  "references e children = global_mentions e (concat children)"

fun resolved_edges :: "item \<Rightarrow> path_id list" where
  "resolved_edges (IFn f) = concat (fold_fn_decl references f)"
| "resolved_edges (IConst _ _ _ e) = fold_expr references e"
| "resolved_edges _ = []"

definition dependencies :: "genv \<Rightarrow> path_id \<Rightarrow> path_id list option" where
  "dependencies ge p = (let m = fn_module ge p;
     decl = (case map_of (fn_table ge) p of Some f \<Rightarrow> Some (IFn f)
       | None \<Rightarrow> map_option (\<lambda>(t,e). IConst Priv (last p) t e) (map_of (const_table ge) p))
    in case decl of Some i \<Rightarrow> (if wf_mono_item i then
          map_option (filter (\<lambda>q. \<not> is_block_path ge q) \<circ> resolved_edges \<circ> fst) (run_fresh (resolve_item ge m i) 0) else None)
       | None \<Rightarrow> (if map_of (ctor_table ge) p = None then None else Some []))"

fun reachable_paths :: "nat \<Rightarrow> genv \<Rightarrow> path_id list \<Rightarrow> path_id list \<Rightarrow> path_id list option" where
  "reachable_paths k ge seen [] = Some seen"
| "reachable_paths 0 ge seen (p # ps) = None"
| "reachable_paths (Suc k) ge seen (p # ps) = do {
     ds \<leftarrow> dependencies ge p;
     let more = filter (\<lambda>q. q \<notin> set (p # seen @ ps)) (remdups ds);
     reachable_paths k ge (p # seen) (ps @ more) }"

fun keep_selected :: "path_id list \<Rightarrow> path_id \<Rightarrow> item \<Rightarrow> bool" where
  "keep_selected ps m (IFn f) = (m @ [function_name f] \<in> set ps)"
| "keep_selected ps m (IConst v n t e) = (m @ [n] \<in> set ps)"
| "keep_selected ps m i = wf_mono_item i"

fun select_item :: "nat \<Rightarrow> genv \<Rightarrow> path_id list \<Rightarrow> path_id \<Rightarrow> item \<Rightarrow> item option" where
  "select_item 0 ge ps m i = None"
| "select_item (Suc k) ge ps m i = (case i of IMod v n (Some xs) \<Rightarrow>
       Some (IMod v n (Some (List.map_filter (select_item k ge ps (m @ [n])) xs)))
     | IAttributed attrs x \<Rightarrow> map_option (IAttributed attrs) (select_item k ge ps m x)
     | IModuleLints lints xs \<Rightarrow> Some (IModuleLints lints (List.map_filter (select_item k ge ps m) xs))
     | IImpl a [] None (TyAdt p []) [] fs \<Rightarrow> (case lookup_path ge (adt_table ge) m (written_path p) of
         None \<Rightarrow> None | Some owner \<Rightarrow> (let gs = filter (\<lambda>f. owner @ [function_name f] \<in> set ps) (impl_functions fs) in
            if gs = [] then None else Some (IImpl a [] None (TyAdt p []) [] (map IFn gs))))
     | _ \<Rightarrow> if keep_selected ps m i then Some i else None)"

fun select_entries :: "path_id list \<Rightarrow> crate \<Rightarrow> crate option" where
  "select_entries roots (Crate tab ms) = (let ge = build_genv (Crate tab ms);
     fuel = length (fn_table ge) + length (const_table ge) + length (ctor_table ge)
    in if roots = [] \<or> \<not> list_all (\<lambda>p. map_of (fn_table ge) p \<noteq> None) roots then None else do {
      ps \<leftarrow> reachable_paths fuel ge [] (remdups roots);
      Some (Crate tab (map (\<lambda>md. case md of Module m xs \<Rightarrow> Module m (List.map_filter (\<lambda>i. select_item (Suc (size i)) ge ps m i) xs)) ms)) })"

end
