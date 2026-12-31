theory RL_Generic
  imports RL_Basic "../elab/RL_Check_Instance"
begin

definition bind_args :: "nat \<Rightarrow> genv \<Rightarrow> (pat \<times> ty) list \<Rightarrow> rval list \<Rightarrow> venv action" where
  "bind_args k ge params xs = (if length params \<noteq> length xs then emit ResStuck else do {
    groups \<leftarrow> list_v (\<lambda>((pat,t),x). do { p \<leftarrow> alloc_slot (StackValue x); bind_value k ge pat t p }) (zip params xs);
    pure_v (concat groups) })"

text \<open>Linking ends before the first memory operation. The whole-crate
  frontend has already resolved binder identities and annotated bodies. For
  raw input, prepare_instance checks the requested instantiation. Both supply
  the same typed parameters and block to run_body. Failed checking is final.\<close>

definition linked_context where
  "linked_context ge p = (if bodies_elaborated ge then function_context ge p else None)"

type_synonym call_body = "genv \<times> path_id \<times> ty_context \<times> (pat \<times> ty) list \<times> blk"

definition prepare_call :: "genv \<Rightarrow> path_id \<Rightarrow> ty list \<Rightarrow> call_body option" where
  "prepare_call ge p ts = (case linked_context ge p of
     Some (scope,m,FnDecl _ _ (FnSig _ gs args _ ws) b) \<Rightarrow>
       (if gs = [] \<and> ws = [] \<and> ts = [] then do {
          ps \<leftarrow> ty_map_options (\<lambda>(pat,t). map_option (Pair pat) (decl_type scope m t)) args;
          Some (scope,m,[],ps,b) } else None)
   | None \<Rightarrow> do {
       (scope,m,theta,ps,ret,b) \<leftarrow> prepare_instance ge p ts;
       Some (scope,m,theta,ps,b) })"

definition run_body ::
  "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> ty_context \<Rightarrow> (pat \<times> ty) list \<Rightarrow> blk \<Rightarrow> rval list \<Rightarrow> rval action" where
  "run_body k prev ge m theta params b xs = catch_return (do {
     args \<leftarrow> bind_args k ge params xs;
     let fr = \<lparr>variables = args, lexical_module = m, tenv = theta\<rparr>;
     eval_block_at prev (enter_block ge m b) fr b })"

definition eval_call_step ::
  "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> ty list \<Rightarrow> rval list \<Rightarrow> rval action" where
  "eval_call_step k prev ge p ts xs = (case prepare_call ge p ts of
     Some (scope,m,theta,params,b) \<Rightarrow> run_body k prev scope m theta params b xs
   | None \<Rightarrow> (if function_context ge p = None then make_ctor ge p xs else emit ResStuck))"

definition invoke_method ::
  "nat \<Rightarrow> evaluator \<Rightarrow> genv \<Rightarrow> trait_id \<Rightarrow> ty \<Rightarrow> sym_id \<Rightarrow> ty list \<Rightarrow> rval list \<Rightarrow> rval action" where
  "invoke_method k prev ge tr t n ts xs = do {
    (m,theta,f) \<leftarrow> require_v (method_instance ge tr t n ts);
    let scope = ge\<lparr>block_functions := []\<rparr>;
    (ps,ret,b) \<leftarrow> require_v (check_method_instance scope tr t m theta f);
    finish_call (run_body k prev scope m theta ps b xs) }"

definition const_expr :: "genv \<Rightarrow> path_id \<Rightarrow> ty \<Rightarrow> expr \<Rightarrow> expr option" where
  "const_expr ge m raw e = do {
    t \<leftarrow> type_at ge m [] None raw;
    let fuel = Suc (2 * size e + 2);
    (x,_) \<leftarrow> run_fresh (resolve_expr fuel (ge\<lparr>late_types := True\<rparr>) m [] e) 0;
    (y,s) \<leftarrow> run_infer (infer_node_at (instance_inference [] None fuel) ge m [] t x (Some t)) empty_istate;
    final \<leftarrow> finish_instance ge s;
    let z = map_expr (fill_instance final) y;
    if fold_expr (checked_node ge) z then Some z else None }"

definition eval_path :: "evaluator \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> ty list \<Rightarrow> rval action" where
  "eval_path prev ge p ts = (let fn = (if ts = [] then VFunction p else VInstance p ts)
    in if function_context ge p \<noteq> None then pure_v fn else
      case map_of (const_table ge) p of Some (t,e) \<Rightarrow> do {
          let scope = ge\<lparr>block_functions := []\<rparr>;
          x \<leftarrow> require_v (if bodies_elaborated scope then Some e else const_expr scope (butlast p) t e);
          eval_expr_at prev scope (empty_frame\<lparr>lexical_module := butlast p\<rparr>) x }
        | None \<Rightarrow> (case map_of (ctor_table ge) p of Some (_,FUnit) \<Rightarrow> make_ctor ge p []
            | Some (_,FTuple _) \<Rightarrow> pure_v fn | _ \<Rightarrow> emit ResStuck))"

end
