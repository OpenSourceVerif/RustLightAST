theory TV_Call_Rules
  imports TV_Fn_Spec
begin

section \<open>Call rules that retain the caller state\<close>

text \<open>Assignment first consumes its RHS. Dropping the previous contents
  must use the state after evaluating the destination, including any holes
  caused by that consumption.\<close>

lemma reaches_protect:
  "reaches (\<lambda>k. protect_operand v (a k)) s Q \<longleftrightarrow> reaches a s Q"
  unfolding reaches_def runs_def by (simp only: protect_normal)

lemma tv_assign:
  assumes rhs: "tv_expr_at ge fr e s (\<lambda>v t. tv_place_at ge fr l t (\<lambda>p u.
    \<exists>old z. writable u p \<and> execute (peek_place p) u = (ResVal old,u) \<and>
      execute (write_place p v) (drop_value old u) = (ResVal (),z) \<and> Q VUnit z))"
  shows "tv_expr_at ge fr (Expr (EAssign l e) (Some ty)) s Q"
  apply (rule expr_stepI, simp add: eval_expr_step_def Let_def tv_selectors)
  apply (rule reaches_bind, rule reaches_weaken[OF rhs])
  apply (rule reaches_bind, subst reaches_protect, erule reaches_weaken, elim exE conjE)
  apply (rule reaches_bind, rule reaches_const)
  by (simp add: assign_place_def bind_v_def discard_def, simp)

lemma tv_assign_op:
  assumes rhs: "tv_expr_at ge fr e s (\<lambda>b t. tv_place_at ge fr l t (\<lambda>p u.
    \<exists>a v z. execute (read_place p) u = (ResVal a,u) \<and>
      eval_bop op a b = ResVal v \<and> execute (write_place p v) u = (ResVal (),z) \<and>
      Q VUnit z))"
  shows "tv_expr_at ge fr (Expr (EAssignOp op l e) (Some ty)) s Q"
  apply (rule expr_stepI, simp add: eval_expr_step_def Let_def tv_selectors)
  apply (rule reaches_bind, rule reaches_weaken[OF rhs])
  apply (rule reaches_bind, erule reaches_weaken, elim exE conjE)
  apply (erule reaches_bind_const, simp, rule reaches_bind)
  apply (simp, rule reaches_bind, erule reaches_const, simp)
  done

text \<open>A recursive call may use an induction hypothesis specialised to the
  evaluated arguments and their actual memory.\<close>

lemma tv_direct_call:
  assumes lookup: "function_context ge p \<noteq> None"
    and args: "tv_args_at ge fr es s (\<lambda>vs t. tv_call_at ge p vs t Q)"
  shows "tv_expr_at ge fr
    (Expr (ECall (Expr (EVar (Global n p)) (Some ft)) [] es) (Some ty)) s Q"
proof -
  obtain env m decl where d: "function_context ge p = Some (env,m,decl)" using lookup by auto
  have funval: "tv_expr_at ge fr (Expr (EVar (Global n p)) (Some ft)) s
    (\<lambda>v t. v = VFunction p \<and> t = s)"
    by (rule expr_stepI) (simp add: eval_expr_step_def eval_path_def Let_def d)
  show ?thesis
    apply (rule expr_stepI, simp add: eval_expr_step_def Let_def tv_selectors lookup)
    apply (rule reaches_bind, rule reaches_weaken[OF funval], elim conjE)
    apply (simp, rule reaches_bind, simp only: reaches_operands)
    using args unfolding eval_call_def by assumption
qed

lemma tv_direct_spec:
  assumes lookup: "function_context ge p \<noteq> None"
    and ref: "fn_refinement ge p f S"
    and args: "tv_args_at ge fr es s (\<lambda>vs t. \<exists>x. fn_pre S x vs t \<and>
      (\<forall>v u. fn_post S x (f x) vs t v u \<longrightarrow> Q v u))"
  shows "tv_expr_at ge fr
    (Expr (ECall (Expr (EVar (Global n p)) (Some ft)) [] es) (Some ty)) s Q"
  apply (rule tv_direct_call[OF lookup], rule reaches_weaken[OF args], elim exE conjE)
  apply (rule reaches_weaken, rule fn_refinementD[OF ref], assumption)
  by blast

end
