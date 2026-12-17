theory RL_Semantics
  imports RL_Cleanup
begin

type_synonym venv = "(ast_index \<times> place) list"
record frame =
  variables :: venv
  lexical_module :: path_id
  tenv :: ty_context

definition empty_frame :: frame where "empty_frame = \<lparr>variables = [], lexical_module = [], tenv = []\<rparr>"

type_synonym binding_plan = "(ast_index \<times> ty \<times> place \<times> mut option) list"

fun collect_plans :: "binding_plan option list \<Rightarrow> binding_plan option" where
  "collect_plans [] = Some []"
| "collect_plans (None # xs) = None"
| "collect_plans (Some bs # xs) = map_option (append bs) (collect_plans xs)"

definition positional :: "place \<Rightarrow> pat list \<Rightarrow> ty list \<Rightarrow> (pat \<times> ty \<times> place) list option" where
  "positional p ps ts = (if length ps = length ts then
     ty_map_options (\<lambda>(i,q,t). map_option (\<lambda>idx. (q,t,subplace p (TupleIdx idx))) (checked_index i))
       (List.enumerate 0 (zip ps ts)) else None)"

fun literal_matches :: "ty \<Rightarrow> rval \<Rightarrow> lit \<Rightarrow> bool" where
  "literal_matches t v l = (literal_val t l = ResVal v)"

fun first_plan :: "('a \<Rightarrow> binding_plan option action) \<Rightarrow> 'a list \<Rightarrow> binding_plan option action" where
  "first_plan test [] = pure_v None"
| "first_plan test (p # ps) = do { result \<leftarrow> test p;
     case result of Some bs \<Rightarrow> pure_v (Some bs) | None \<Rightarrow> first_plan test ps }"

fun match_pattern_with :: "nat \<Rightarrow> genv \<Rightarrow> mut option \<Rightarrow> pat \<Rightarrow> ty \<Rightarrow> place \<Rightarrow> binding_plan option action" where
  "match_pattern_with 0 ge mode0 pat t p = emit ResTimeout"
| "match_pattern_with (Suc k) ge mode0 pat t p = (let sub = match_pattern_with k ge mode0;
     many = (\<lambda>tasks. do { plans \<leftarrow> list_v (\<lambda>(q,u,r). sub q u r) tasks; pure_v (collect_plans plans) });
     ctor = (\<lambda>target. do { path \<leftarrow> require_v (resolved_path target); sig \<leftarrow> require_v (ctor_for ge path t);
                            pure_v (path,sig) })
   in if structural_pat pat \<and> (case t of TyRef _ _ _ \<Rightarrow> True | _ \<Rightarrow> False) then do {
       v \<leftarrow> read_place p; case (t,v) of (TyRef _ mode u,VRef m q) \<Rightarrow>
        (if mode = m then match_pattern_with k ge (adjust_binding mode0 mode) pat u q else emit ResStuck)
         | _ \<Rightarrow> emit ResStuck }
     else case pat of PWild \<Rightarrow> pure_v (Some [])
    | PVar mode (Local s uid) \<Rightarrow> pure_v (Some [(uid,t,p,mode0)])
    | PAt mode (Local s uid) q \<Rightarrow> do { rest \<leftarrow> sub q t p; pure_v (map_option ((#) (uid,t,p,mode0)) rest) }
    | PLit l \<Rightarrow> do { v \<leftarrow> read_place p; pure_v (if literal_matches t v l then Some [] else None) }
    | PRef mode q \<Rightarrow> do { v \<leftarrow> read_place p;
         case (t,v) of (TyRef _ u a,VRef vmode r) \<Rightarrow> (if mode = u \<and> u = vmode then sub q a r else emit ResStuck)
           | _ \<Rightarrow> emit ResStuck }
    | PTuple ps \<Rightarrow> (case t of TyTuple ts \<Rightarrow> do { tasks \<leftarrow> require_v (positional p ps ts); many tasks } | _ \<Rightarrow> emit ResStuck)
    | PCtor target ps \<Rightarrow> do { (path,fs,ts,out) \<leftarrow> ctor target;
        args \<leftarrow> require_v (ctor_pattern_args fs ps); v \<leftarrow> peek_place p;
        case (out,v) of (TyAdt owner _, VCtor adt n xs) \<Rightarrow>
          (if resolved_path owner = Some adt \<and> n = last path then do {
            tasks \<leftarrow> require_v (positional p args ts); many tasks } else pure_v None)
        | (TyAdt _ _,VStruct _ _) \<Rightarrow> pure_v None | _ \<Rightarrow> emit ResStuck }
    | PStruct target pats rest \<Rightarrow> do { (path,fs,ts,out) \<leftarrow> ctor target; v \<leftarrow> peek_place p;
        case (fs,v) of (FNamed gs,VStruct q xs) \<Rightarrow> (if path = q then do {
          tasks \<leftarrow> require_v (ty_map_options (\<lambda>(n,pat). map_option (\<lambda>u. (pat,u,subplace p (NamedField n)))
                    (map_of (zip (map (fst \<circ> snd) gs) ts) n)) pats); many tasks } else pure_v None)
        | _ \<Rightarrow> pure_v None }
    | POr ps \<Rightarrow> first_plan (\<lambda>q. sub q t p) ps
    | PRange lo kind hi \<Rightarrow> do { v \<leftarrow> read_place p; case v of VInt tag i \<Rightarrow>
         (let within = (\<lambda>test l. case literal_val t l of ResVal (VInt _ a) \<Rightarrow> test a | _ \<Rightarrow> False)
           in pure_v (if all_opt (within (\<lambda>a. a \<le> i)) lo \<and> all_opt (within
             (\<lambda>a. if kind = Closed then i \<le> a else i < a)) hi then Some [] else None))
        | _ \<Rightarrow> emit ResStuck }
    | _ \<Rightarrow> emit ResStuck)"

abbreviation match_pattern where
  "match_pattern k ge \<equiv> match_pattern_with k ge None"

definition guard_env :: "binding_plan \<Rightarrow> venv action" where
  "guard_env plan = list_v (\<lambda>(uid,t,p,mode). case mode of
      None \<Rightarrow> pure_v (uid,p) | Some m \<Rightarrow> do {
        r \<leftarrow> alloc_slot (Alive (VRef m p)); pure_v (uid,r) }) plan"

definition commit_bindings :: "genv \<Rightarrow> binding_plan \<Rightarrow> venv action" where
  "commit_bindings ge plan = list_v (\<lambda>(uid,t,p,mode0). do { v \<leftarrow> (case mode0 of None \<Rightarrow> read_or_move ge t p | Some m \<Rightarrow> pure_v (VRef m p));
     q \<leftarrow> alloc_slot (Alive v); pure_v (uid,q) }) plan"

definition bind_value :: "nat \<Rightarrow> genv \<Rightarrow> pat \<Rightarrow> ty \<Rightarrow> place \<Rightarrow> venv action" where
  "bind_value k ge pat t p = do { plan \<leftarrow> match_pattern k ge pat t p; bs \<leftarrow> require_v plan; commit_bindings ge bs }"

fun enter_scope :: "frame \<Rightarrow> venv \<Rightarrow> frame" where "enter_scope fr env = fr\<lparr>variables := env @ variables fr\<rparr>"

fun auto_field :: "nat \<Rightarrow> place \<Rightarrow> member \<Rightarrow> place action" where
  "auto_field 0 p fld = emit ResTimeout"
| "auto_field (Suc k) p fld = do { x \<leftarrow> peek_place p; case pointer_place x of
    None \<Rightarrow> (if field_value x fld = None then emit ResStuck else pure_v (subplace p fld))
    | Some q \<Rightarrow> auto_field k q fld }"

fun make_ctor :: "genv \<Rightarrow> path_id \<Rightarrow> rval list \<Rightarrow> rval action" where
  "make_ctor ge p xs = (case map_of (ctor_table ge) p of Some (adt,fs) \<Rightarrow>
     if length xs = length (field_types fs) then pure_v (VCtor adt (last p) xs) else emit ResStuck | _ \<Rightarrow> emit ResStuck)"

definition catch_return :: "rval action \<Rightarrow> rval action" where
  "catch_return a = Action (\<lambda>s. case run_action a s of (ResReturn v,s') \<Rightarrow> (ResVal v,s')
                                          | (ResBreak,t) \<Rightarrow> (ResStuck,t)
                                          | (ResContinue,t) \<Rightarrow> (ResStuck,t)
                                          | other \<Rightarrow> other)"

record evaluator =
  eval_expr_at :: "genv \<Rightarrow> frame \<Rightarrow> expr \<Rightarrow> rval action"
  eval_place_at :: "genv \<Rightarrow> frame \<Rightarrow> expr \<Rightarrow> place action"
  eval_block_at :: "genv \<Rightarrow> frame \<Rightarrow> blk \<Rightarrow> rval action"
  eval_stmt_at :: "genv \<Rightarrow> frame \<Rightarrow> stmt \<Rightarrow> frame action"
  eval_call_at :: "genv \<Rightarrow> path_id \<Rightarrow> rval list \<Rightarrow> rval action"
  eval_arms_at :: "genv \<Rightarrow> frame \<Rightarrow> place \<Rightarrow> ty \<Rightarrow> arm list \<Rightarrow> rval action"

definition eval_expr_step :: "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> expr \<Rightarrow> rval action" where
  "eval_expr_step k prev ge fr e = (case e of Expr node ann \<Rightarrow> (let sub = eval_expr_at prev ge fr; place = eval_place_at prev ge fr;
     ref = (\<lambda>e. do { p \<leftarrow> place e; read_place p });
     global = (\<lambda>p. if function_context ge p \<noteq> None then pure_v (VFunction p) else
       case map_of (const_table ge) p of Some (u,e) \<Rightarrow> eval_expr_at prev (ge\<lparr>block_functions := []\<rparr>) (empty_frame\<lparr>lexical_module := butlast p\<rparr>) e | None \<Rightarrow>
       (case map_of (ctor_table ge) p of Some (adt,FUnit) \<Rightarrow> make_ctor ge p [] | Some (adt,FTuple _) \<Rightarrow> pure_v (VFunction p)
        | _ \<Rightarrow> emit ResStuck))
    in do { t \<leftarrow> require_v ann; case node of
      ELit l \<Rightarrow> emit (literal_val t l)
    | EVar (Global s p) \<Rightarrow> global p
    | EPath p [] \<Rightarrow> do { q \<leftarrow> require_v (resolved_path p); global q }
    | EVar (Local s uid) \<Rightarrow> do { p \<leftarrow> require_v (map_of (variables fr) uid); read_or_move ge t p }
    | ETuple es \<Rightarrow> do { xs \<leftarrow> list_v sub es; pure_v (VTuple xs) }
    | ECtor p [] es \<Rightarrow> do { q \<leftarrow> require_v (resolved_path p); xs \<leftarrow> list_v sub es; make_ctor ge q xs }
    | EStruct p [] fs \<Rightarrow> do { q \<leftarrow> require_v (resolved_path p);
         xs \<leftarrow> list_v (\<lambda>(n,e). do { x \<leftarrow> sub e; pure_v (n,x) }) fs; pure_v (VStruct q xs) }
    | EField e fld \<Rightarrow> do { p \<leftarrow> place e; q \<leftarrow> auto_field k p fld; read_or_move ge t q }
    | EUnOp OpDeref e \<Rightarrow> do { v \<leftarrow> ref e; p \<leftarrow> require_v (pointer_place v); read_or_move ge t p }
    | EUnOp OpNeg (Expr (ELit (LInt n suffix)) _) \<Rightarrow>
        (case t of TyInt tag \<Rightarrow> emit (checked_int tag (-n)) | _ \<Rightarrow> emit ResStuck)
    | EUnOp op e \<Rightarrow> do { x \<leftarrow> sub e; emit (eval_uop op x) }
    | EBinOp op l r \<Rightarrow> do { a \<leftarrow> sub l;
        if (op = OpAnd \<and> a = VBool False) \<or> (op = OpOr \<and> a = VBool True) then pure_v a else do {
          b \<leftarrow> sub r; emit (eval_bop op a b) } }
    | ECast e u \<Rightarrow> do { v \<leftarrow> sub e; case (t,v) of
          (TyInt i,VInt _ a) \<Rightarrow> pure_v (cast_int i a) | (TyInt i,VBool b) \<Rightarrow> pure_v (cast_int i (if b then 1 else 0))
         | _ \<Rightarrow> emit ResStuck }
    | EBorrow mode e \<Rightarrow> do { p \<leftarrow> place e; pure_v (VRef mode p) }
    | ECall f [] es \<Rightarrow> do { v \<leftarrow> sub f; xs \<leftarrow> list_v sub es;
          case v of VFunction p \<Rightarrow> eval_call_at prev ge p xs | _ \<Rightarrow> emit ResStuck }
    | EMethod e n [] [] (Some target) \<Rightarrow> (if n = SYM_CLONE \<and> target = [SYM_CLONE] then do {
          u \<leftarrow> require_v (typeof_expr e); x \<leftarrow> ref e; clone_receiver k u t x } else emit ResStuck)
    | EBoxNew _ e \<Rightarrow> do { x \<leftarrow> sub e; i \<leftarrow> alloc_heap x; pure_v (VBox i) }
    | ERcNew _ e \<Rightarrow> do { x \<leftarrow> sub e; i \<leftarrow> alloc_heap x; pure_v (VRc i) }
    | EIdentity _ _ e \<Rightarrow> sub e
    | EPanic _ \<Rightarrow> emit ResPanic
    | EBlock b \<Rightarrow> eval_block_at prev (enter_block ge (lexical_module fr) b) fr b
    | EIf e b alt \<Rightarrow> do { c \<leftarrow> local_scope (sub e); case c of VBool True \<Rightarrow> eval_block_at prev (enter_block ge (lexical_module fr) b) fr b
           | VBool False \<Rightarrow> case_option (pure_v VUnit) sub alt | _ \<Rightarrow> emit ResStuck }
    | EIfLet pat e b alt \<Rightarrow> do {
         hit \<leftarrow> local_scope (do {
           p \<leftarrow> place e; u \<leftarrow> require_v (typeof_expr e); plan \<leftarrow> match_pattern k ge pat u p;
           case plan of None \<Rightarrow> pure_v None
           | Some pat_plan \<Rightarrow> do { env \<leftarrow> commit_bindings ge pat_plan;
               v \<leftarrow> eval_block_at prev (enter_block ge (lexical_module fr) b) (enter_scope fr env) b;
               pure_v (Some v) } });
         case hit of None \<Rightarrow> case_option (pure_v VUnit) sub alt | Some v \<Rightarrow> pure_v v }
    | EMatch e arms \<Rightarrow> do { p \<leftarrow> place e; u \<leftarrow> require_v (typeof_expr e); eval_arms_at prev ge fr p u arms }
    | EAssign e rhs \<Rightarrow> do { v \<leftarrow> sub rhs; p \<leftarrow> place e; assign_place p v; pure_v VUnit }
    | EAssignOp op e rhs \<Rightarrow> do {
          b \<leftarrow> sub rhs; p \<leftarrow> place e; a \<leftarrow> read_place p;
          v \<leftarrow> emit (eval_bop op a b); write_place p v; pure_v VUnit }
    | _ \<Rightarrow> emit ResStuck }))"

definition eval_place_step :: "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> expr \<Rightarrow> place action" where
  "eval_place_step k prev ge fr e = (case e of Expr node ann \<Rightarrow> (case node of
     EVar (Local s uid) \<Rightarrow> require_v (map_of (variables fr) uid)
   | EField e fld \<Rightarrow> do { p \<leftarrow> eval_place_at prev ge fr e; auto_field k p fld }
   | EUnOp OpDeref e \<Rightarrow> do { p \<leftarrow> eval_place_at prev ge fr e; v \<leftarrow> read_place p; require_v (pointer_place v) }
   | _ \<Rightarrow> do { v \<leftarrow> eval_expr_at prev ge fr (Expr node ann); alloc_slot (Alive v) }))"

definition eval_block_step :: "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> blk \<Rightarrow> rval action" where
  "eval_block_step k prev ge fr b = local_scope (case b of Body ss tail \<Rightarrow>
    (case ss of [] \<Rightarrow> case_option (pure_v VUnit) (eval_expr_at prev ge fr) tail
     | s # rest \<Rightarrow> do { fr' \<leftarrow> eval_stmt_at prev ge fr s;
        eval_block_at prev ge fr' (Body rest tail) }))"

text \<open>Only extending syntax propagates the lifetime of a borrowed
  operand to the enclosing let. A call is a boundary. In particular
  borrowing a field of an existing local never allocates a new referent.\<close>
fun extends_borrow :: "expr \<Rightarrow> bool" where
  "extends_borrow (Expr (EBorrow _ _) _) = True"
| "extends_borrow (Expr (ETuple es) _) = list_ex extends_borrow es"
| "extends_borrow (Expr (EStruct _ _ fs) _) = list_ex (\<lambda>f. extends_borrow (snd f)) fs"
| "extends_borrow (Expr (ECast e _) _) = extends_borrow e"
| "extends_borrow _ = False"

definition eval_stmt_step :: "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> stmt \<Rightarrow> frame action" where
  "eval_stmt_step k prev ge fr s = (case s of
     SLet pat ann (Some e) \<Rightarrow> do {
       bs \<leftarrow> scoped (\<lambda>n bs. end_let (extends_borrow e) n (length bs)) (do {
         p \<leftarrow> eval_place_at prev ge fr e; t \<leftarrow> require_v (typeof_expr e);
         bind_value k ge pat t p });
       pure_v (enter_scope fr bs) }
   | SLet pat (Some typ) None \<Rightarrow> do { t \<leftarrow> require_v (decl_type ge (lexical_module fr) typ);
       bs \<leftarrow> require_v (pattern_types ge pat t);
       slots \<leftarrow> list_v (\<lambda>(i,u). case i of Local _ uid \<Rightarrow> do {
         p \<leftarrow> alloc_slot Moved; pure_v (uid,p) } | _ \<Rightarrow> emit ResStuck) bs;
       pure_v (enter_scope fr slots) }
   | SLocalFn _ \<Rightarrow> pure_v fr
   | SExpr e semi \<Rightarrow> local_scope (do { x \<leftarrow> eval_expr_at prev ge fr e; discard x; pure_v fr })
   | SReturn e \<Rightarrow> local_scope (do { v \<leftarrow> case_option (pure_v VUnit) (eval_expr_at prev ge fr) e; emit (ResReturn v) })
   | _ \<Rightarrow> emit ResStuck)"

definition eval_call_step :: "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> rval list \<Rightarrow> rval action" where
  "eval_call_step k prev ge p xs = (case function_context ge p of
    None \<Rightarrow> make_ctor ge p xs
  | Some (defining_env,m,FnDecl a v (FnSig n gs args ret ws) b) \<Rightarrow>
     (if length args \<noteq> length xs then emit ResStuck else do {
       envs \<leftarrow> list_v (\<lambda>((pat,typ),x). do {
          t \<leftarrow> require_v (decl_type defining_env m typ); q \<leftarrow> alloc_slot (Alive x); bind_value k defining_env pat t q }) (zip args xs);
       catch_return (eval_block_at prev (enter_block defining_env m b) (enter_scope (empty_frame\<lparr>lexical_module := m\<rparr>) (concat envs)) b) }))"

definition eval_arms_step :: "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> place \<Rightarrow> ty \<Rightarrow> arm list \<Rightarrow> rval action" where
  "eval_arms_step k prev ge fr p t arms = (case arms of [] \<Rightarrow> emit ResStuck | arm # rest \<Rightarrow> (case arm of Arm pat guard e \<Rightarrow> do {
     plan \<leftarrow> match_pattern k ge pat t p; case plan of None \<Rightarrow> eval_arms_at prev ge fr p t rest | Some bs \<Rightarrow> do {
        guardval \<leftarrow> local_scope (case guard of None \<Rightarrow> pure_v (VBool True) | Some g \<Rightarrow> do {
           aliases \<leftarrow> guard_env bs; eval_expr_at prev ge (enter_scope fr aliases) g });
        case guardval of VBool False \<Rightarrow> eval_arms_at prev ge fr p t rest
         | VBool True \<Rightarrow> local_scope (do { owned \<leftarrow> commit_bindings ge bs; eval_expr_at prev ge (enter_scope fr owned) e })
         | _ \<Rightarrow> emit ResStuck } }))"

text \<open>Normal return retains the final contents of caller slots, including
  writes through borrowed parameters. Drop and retire the slots allocated during
  the call. The result of catch_return includes explicit returns. Panic,
  timeout and stuck do not model unwinding.\<close>

definition finish_call :: "rval action \<Rightarrow> rval action" where
  "finish_call a = Action (\<lambda>s. case run_action a s of
       (ResVal v,t) \<Rightarrow> (ResVal v,cleanup_from (length (stack_slots s)) t)
     | other \<Rightarrow> other)"

text \<open>All mutually recursive calls use the preceding fuel level. The
  record groups their different result types and keeps termination structural.\<close>

definition eval_step :: "nat \<Rightarrow> evaluator \<Rightarrow> evaluator" where
  "eval_step k prev = \<lparr>eval_expr_at = eval_expr_step k prev,
    eval_place_at = eval_place_step k prev,
    eval_block_at = eval_block_step k prev,
    eval_stmt_at = eval_stmt_step k prev,
    eval_call_at = (\<lambda>ge p xs. finish_call (eval_call_step k prev ge p xs)),
    eval_arms_at = eval_arms_step k prev\<rparr>"

primrec eval_fuel :: "nat \<Rightarrow> evaluator" where
  "eval_fuel 0 = \<lparr>eval_expr_at = (\<lambda>_ _ _. emit ResTimeout),
      eval_place_at = (\<lambda>_ _ _. emit ResTimeout),
      eval_block_at = (\<lambda>_ _ _. emit ResTimeout),
      eval_stmt_at = (\<lambda>_ _ _. emit ResTimeout),
      eval_call_at = (\<lambda>_ _ _. emit ResTimeout),
      eval_arms_at = (\<lambda>_ _ _ _ _. emit ResTimeout)\<rparr>"
| "eval_fuel (Suc k) = eval_step k (eval_fuel k)"

definition eval_expr :: "nat \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> expr \<Rightarrow> rval action" where
  "eval_expr fuel = eval_expr_at (eval_fuel fuel)"

definition eval_place :: "nat \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> expr \<Rightarrow> place action" where
  "eval_place fuel = eval_place_at (eval_fuel fuel)"

definition eval_block :: "nat \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> blk \<Rightarrow> rval action" where
  "eval_block fuel ge fr b = eval_block_at (eval_fuel fuel) (enter_block ge (lexical_module fr) b) fr b"

definition eval_stmt :: "nat \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> stmt \<Rightarrow> frame action" where
  "eval_stmt fuel = eval_stmt_at (eval_fuel fuel)"

definition eval_call :: "nat \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> rval list \<Rightarrow> rval action" where
  "eval_call fuel = eval_call_at (eval_fuel fuel)"

definition eval_arms :: "nat \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> place \<Rightarrow> ty \<Rightarrow> arm list \<Rightarrow> rval action" where
  "eval_arms fuel = eval_arms_at (eval_fuel fuel)"

end
