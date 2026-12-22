theory RL_Semantics
  imports RL_Closure
begin

definition eval_expr_step :: "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> expr \<Rightarrow> rval action" where
  "eval_expr_step k prev ge fr e = (case e of Expr node ann \<Rightarrow> (let sub = eval_expr_at prev ge fr; place = eval_place_at prev ge fr;
     ref = (\<lambda>e. do { p \<leftarrow> place e; read_place p });
     block = (\<lambda>b. eval_block_at prev (enter_block ge (lexical_module fr) b) fr b)
    in do { t \<leftarrow> require_v ann; case node of
      ELit l \<Rightarrow> emit (literal_val t l)
    | EVar (Global s p) \<Rightarrow> eval_path prev ge p []
    | EPath p ts \<Rightarrow> do { q \<leftarrow> require_v (resolved_path p); eval_path prev ge q ts }
    | EVar (Local s uid) \<Rightarrow> do { p \<leftarrow> require_v (map_of (variables fr) uid); transfer ge t p }
    | ETuple es \<Rightarrow> do { xs \<leftarrow> operands id sub es; pure_v (VTuple xs) }
    | ECtor p ts es \<Rightarrow> do { q \<leftarrow> require_v (resolved_path p); xs \<leftarrow> operands id sub es; make_ctor ge q xs }
    | EStruct p ts fs \<Rightarrow> do { q \<leftarrow> require_v (resolved_path p);
         xs \<leftarrow> operands snd (\<lambda>(n,e). do { x \<leftarrow> sub e; pure_v (n,x) }) fs; pure_v (VStruct q xs) }
    | EField e fld \<Rightarrow> do { p \<leftarrow> place e; q \<leftarrow> auto_field k p fld; transfer ge t q }
    | EUnOp OpDeref e \<Rightarrow> do { v \<leftarrow> ref e; p \<leftarrow> require_v (pointer_place v); transfer ge t p }
    | EUnOp OpNeg (Expr (ELit (LInt n suffix)) _) \<Rightarrow>
        (case t of TyInt tag \<Rightarrow> emit (checked_int tag (-n)) | _ \<Rightarrow> emit ResStuck)
    | EUnOp op e \<Rightarrow> do { x \<leftarrow> sub e; emit (eval_uop op x) }
    | EBinOp op l r \<Rightarrow> do { a \<leftarrow> sub l;
        if (op = OpAnd \<and> a = VBool False) \<or> (op = OpOr \<and> a = VBool True) then pure_v a else do {
          b \<leftarrow> sub r; emit (eval_bop op a b) } }
    | ECast e u \<Rightarrow> if callable_ty u \<noteq> None then sub e else do { v \<leftarrow> sub e; case (t,v) of
          (TyInt i,VInt _ a) \<Rightarrow> pure_v (cast_int i a) | (TyInt i,VBool b) \<Rightarrow> pure_v (cast_int i (if b then 1 else 0))
         | _ \<Rightarrow> emit ResStuck }
    | EBorrow mode e \<Rightarrow> do { p \<leftarrow> place e; pure_v (VRef mode p) }
    | EClosure mv args rt body \<Rightarrow> closure_value ge fr mv args rt body
    | ECall f [] es \<Rightarrow>
        (if item_callee ge f then do {
           v \<leftarrow> sub f; xs \<leftarrow> operands id sub es;
           case v of VFunction p \<Rightarrow> eval_call_at prev ge p [] xs
             | VInstance p ts \<Rightarrow> eval_call_at prev ge p ts xs | _ \<Rightarrow> emit ResStuck }
         else do {
           a \<leftarrow> place f; (p,v) \<leftarrow> callable_place k a; xs \<leftarrow> operands id sub es;
           apply_value k prev ge p v xs })
    | ETraitCall tr a n ts es \<Rightarrow> do { xs \<leftarrow> operands id sub es; invoke_method k prev ge tr a n ts xs }
    | EMethod e n [] [] (Some target) \<Rightarrow> (if n = SYM_CLONE \<and> target = [SYM_CLONE] then do {
          u \<leftarrow> require_v (typeof_expr e); x \<leftarrow> ref e; clone_receiver k u t x } else emit ResStuck)
    | EMethod e n [] [arg] (Some []) \<Rightarrow> do {
         p \<leftarrow> place e; ch \<leftarrow> sub arg; buffer \<leftarrow> read_place p;
         case (buffer,ch) of (VStr bs,VInt U8 x) \<Rightarrow> do {
           write_place p (VStr (bs @ [Byte (word_of_int x)])); pure_v VUnit }
         | _ \<Rightarrow> emit ResStuck }
    | EBoxNew _ e \<Rightarrow> do { x \<leftarrow> sub e; i \<leftarrow> alloc_heap (BoxValue x); pure_v (VBox i) }
    | ERcNew _ e \<Rightarrow> do { x \<leftarrow> sub e; i \<leftarrow> alloc_heap (RcValue 1 x); pure_v (VRc i) }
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
    | EIfLetChain cs b alt \<Rightarrow> do {
           result \<leftarrow> local_scope (do {
             scope \<leftarrow> run_conditions k prev ge fr cs;
             case scope of None \<Rightarrow> pure_v None | Some branch \<Rightarrow> do {
               v \<leftarrow> eval_block_at prev (enter_block ge (lexical_module fr) b) branch b; pure_v (Some v) } });
           case result of None \<Rightarrow> case_option (pure_v VUnit) sub alt | Some v \<Rightarrow> pure_v v }
    | ELoop b \<Rightarrow> run_loop_body (block b) (sub e)
    | EWhile c b \<Rightarrow> do { test \<leftarrow> local_scope (sub c);
           case test of VBool False \<Rightarrow> pure_v VUnit
            | VBool True \<Rightarrow> run_loop_body (block b) (sub e) | _ \<Rightarrow> emit ResStuck }
    | EArray es \<Rightarrow> do { xs \<leftarrow> operands id sub es; pure_v (VTuple xs) }
    | EIndex base i \<Rightarrow> do { p \<leftarrow> place e; transfer ge t p }
    | EMatch e arms \<Rightarrow> do { p \<leftarrow> place e; u \<leftarrow> require_v (typeof_expr e); eval_arms_at prev ge fr p u arms }
    | EAssign e rhs \<Rightarrow> do { v \<leftarrow> sub rhs; p \<leftarrow> protect_operand v (place e); assign_place p v; pure_v VUnit }
    | EAssignOp op e rhs \<Rightarrow> do {
          b \<leftarrow> sub rhs; p \<leftarrow> place e; a \<leftarrow> read_place p;
          v \<leftarrow> emit (eval_bop op a b); write_place p v; pure_v VUnit }
    | _ \<Rightarrow> emit ResStuck }))"

text \<open>All mutually recursive calls use the preceding fuel level. The
  record groups their different result types and keeps termination structural.\<close>

definition eval_step :: "nat \<Rightarrow> evaluator \<Rightarrow> evaluator" where
  "eval_step k prev = \<lparr>eval_expr_at = eval_expr_step k prev,
    eval_place_at = eval_place_step k prev,
    eval_block_at = eval_block_step k prev,
    eval_stmt_at = eval_stmt_step k prev,
    eval_call_at = (\<lambda>ge p ts xs. finish_call (eval_call_step k prev ge p ts xs)),
    eval_arms_at = eval_arms_step k prev\<rparr>"

primrec eval_fuel :: "nat \<Rightarrow> evaluator" where
  "eval_fuel 0 = timeout_evaluator"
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
  "eval_call fuel ge p = eval_call_at (eval_fuel fuel) ge p []"

definition eval_arms :: "nat \<Rightarrow> genv \<Rightarrow> frame \<Rightarrow> place \<Rightarrow> ty \<Rightarrow> arm list \<Rightarrow> rval action" where
  "eval_arms fuel = eval_arms_at (eval_fuel fuel)"

definition eval_call_with_types :: "nat \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> ty list \<Rightarrow> rval list \<Rightarrow> rval action" where
  "eval_call_with_types k ge p ts xs = eval_call_at (eval_fuel k) ge p ts xs"

lemma eval_call_with_types_no_types: "eval_call_with_types k ge p [] xs = eval_call k ge p xs"
  by (simp only: eval_call_with_types_def eval_call_def)

end
