theory RL_Basic
  imports RL_Place
begin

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
        | (TyPhantom _,VUnit) \<Rightarrow> pure_v (Some [])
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
        r \<leftarrow> alloc_slot (StackValue (VRef m p)); pure_v (uid,r) }) plan"

definition commit_bindings :: "genv \<Rightarrow> binding_plan \<Rightarrow> venv action" where
  "commit_bindings ge plan = list_v (\<lambda>(uid,t,p,mode0). do { v \<leftarrow> (case mode0 of None \<Rightarrow> transfer ge t p | Some m \<Rightarrow> pure_v (VRef m p));
     q \<leftarrow> alloc_slot (StackValue v); pure_v (uid,q) }) plan"

definition bind_value :: "nat \<Rightarrow> genv \<Rightarrow> pat \<Rightarrow> ty \<Rightarrow> place \<Rightarrow> venv action" where
  "bind_value k ge pat t p = do { plan \<leftarrow> match_pattern k ge pat t p; bs \<leftarrow> require_v plan; commit_bindings ge bs }"

fun enter_scope :: "frame \<Rightarrow> venv \<Rightarrow> frame" where "enter_scope fr env = fr\<lparr>variables := env @ variables fr\<rparr>"

fun make_ctor :: "genv \<Rightarrow> path_id \<Rightarrow> rval list \<Rightarrow> rval action" where
  "make_ctor ge p xs = (case map_of (ctor_table ge) p of Some (adt,fs) \<Rightarrow>
     if length xs = length (field_types fs) then pure_v (VCtor adt (last p) xs) else emit ResStuck | _ \<Rightarrow> emit ResStuck)"

definition catch_return :: "rval action \<Rightarrow> rval action" where
  "catch_return a = Action (\<lambda>s. case execute a s of (ResReturn v,s') \<Rightarrow> (ResVal v,s')
                                          | (ResBreak,t) \<Rightarrow> (ResStuck,t)
                                          | (ResContinue,t) \<Rightarrow> (ResStuck,t)
                                          | other \<Rightarrow> other)"

text \<open>Normal return retains the final contents of caller slots, including
  writes through borrowed parameters. Drop and retire the slots allocated during
  the call. The result of catch_return includes explicit returns. Panic,
  timeout and stuck do not model unwinding.\<close>

definition finish_call :: "rval action \<Rightarrow> rval action" where
  "finish_call a = Action (\<lambda>s. case execute a s of
       (ResVal v,t) \<Rightarrow> (ResVal v,cleanup_from (length (stack_slots s)) t)
     | other \<Rightarrow> other)"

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
   | SLet pat (Some typ) None \<Rightarrow> do { t \<leftarrow> require_v (type_at ge (lexical_module fr) (tenv fr) None typ);
       bs \<leftarrow> require_v (pattern_types ge pat t);
       slots \<leftarrow> list_v (\<lambda>(i,u). case i of Local _ uid \<Rightarrow> do {
         p \<leftarrow> alloc_slot StackMoved; pure_v (uid,p) } | _ \<Rightarrow> emit ResStuck) bs;
       pure_v (enter_scope fr slots) }
   | SBreak \<Rightarrow> emit ResBreak
   | SContinue \<Rightarrow> emit ResContinue
   | SLocalFn _ \<Rightarrow> pure_v fr
   | SExpr e semi \<Rightarrow> local_scope (do { x \<leftarrow> eval_expr_at prev ge fr e; discard x; pure_v fr })
   | SReturn e \<Rightarrow> local_scope (do { v \<leftarrow> case_option (pure_v VUnit) (eval_expr_at prev ge fr) e; emit (ResReturn v) })
   | _ \<Rightarrow> emit ResStuck)"

definition eval_arms_step :: "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> place \<Rightarrow> ty \<Rightarrow> arm list \<Rightarrow> rval action" where
  "eval_arms_step k prev ge fr p t arms = (case arms of [] \<Rightarrow> emit ResStuck | arm # rest \<Rightarrow> (case arm of Arm pat guard e \<Rightarrow> do {
     plan \<leftarrow> match_pattern k ge pat t p; case plan of None \<Rightarrow> eval_arms_at prev ge fr p t rest | Some bs \<Rightarrow> do {
        guardval \<leftarrow> local_scope (case guard of None \<Rightarrow> pure_v (VBool True) | Some g \<Rightarrow> do {
           aliases \<leftarrow> guard_env bs; eval_expr_at prev ge (enter_scope fr aliases) g });
        case guardval of VBool False \<Rightarrow> eval_arms_at prev ge fr p t rest
         | VBool True \<Rightarrow> local_scope (do { owned \<leftarrow> commit_bindings ge bs; eval_expr_at prev ge (enter_scope fr owned) e })
         | _ \<Rightarrow> emit ResStuck } }))"

definition run_loop_body :: "rval action \<Rightarrow> rval action \<Rightarrow> rval action" where
  "run_loop_body body again = Action (\<lambda>s. case execute body s of
       (ResBreak,t) \<Rightarrow> (ResVal VUnit,t)
     | (ResContinue,t) \<Rightarrow> execute again t
     | (ResVal VUnit,t) \<Rightarrow> execute again t
     | (ResVal _,t) \<Rightarrow> (ResStuck,t)
     | other \<Rightarrow> other)"

fun run_conditions :: "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> (pat option \<times> expr) list \<Rightarrow> frame option action" where
  "run_conditions k prev ge fr [] = pure_v (Some fr)"
| "run_conditions k prev ge fr ((pat,e)#cs) = (case pat of
     None \<Rightarrow> do { v \<leftarrow> local_scope (eval_expr_at prev ge fr e);
       case v of VBool True \<Rightarrow> run_conditions k prev ge fr cs
         | VBool False \<Rightarrow> pure_v None | _ \<Rightarrow> emit ResStuck }
   | Some q \<Rightarrow> do {
       p \<leftarrow> eval_place_at prev ge fr e; t \<leftarrow> require_v (typeof_expr e);
       plan \<leftarrow> match_pattern k ge q t p;
       case plan of None \<Rightarrow> pure_v None | Some bs \<Rightarrow> do {
         env \<leftarrow> commit_bindings ge bs; run_conditions k prev ge (enter_scope fr env) cs } })"

end
