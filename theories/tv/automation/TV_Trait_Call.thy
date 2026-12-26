theory TV_Trait_Call
  imports TV_Resource_Entry
begin

text \<open>Resolve the method and check its body with the same block scope as
  invoke_method. The call rule exposes the checked body only after all
  operands have been evaluated in the caller's frame.\<close>

definition tv_trait_body where
 "tv_trait_body ge tr t name ts = (do {
    (m,theta,f) \<leftarrow> method_instance ge tr t name ts;
    (ps,r,b) \<leftarrow> check_method_instance (ge\<lparr>block_functions:=[]\<rparr>) tr t m theta f;
    Some (m,theta,ps,r,b) })"

lemma tv_trait_prepared:
 assumes link: "tv_trait_body ge tr t name ts = Some (m,theta,ps,r,b)"
 shows "invoke_method k ev ge tr t name ts xs =
   finish_call (run_body k ev (ge\<lparr>block_functions:=[]\<rparr>) m theta ps b xs)"
 using link
 by (auto simp: tv_trait_body_def bind_eq_Some_conv invoke_method_def Let_def
     split: option.splits prod.splits)

lemma tv_trait_call:
 assumes link: "tv_trait_body ge tr t name ts = Some (m,theta,ps,r,b)"
  and args: "tv_args_at ge fr es s P"
  and body: "\<And>xs u. P xs u \<Longrightarrow> reaches
    (\<lambda>k. finish_call (run_body k (eval_fuel k) (ge\<lparr>block_functions:=[]\<rparr>) m theta ps b xs)) u Q"
 shows "tv_expr_at ge fr (Expr (ETraitCall tr t name ts es) (Some ty)) s Q"
 apply (rule expr_stepI)
 apply (simp add: Let_def eval_expr_step_def tv_selectors)
 apply (rule reaches_bind, simp only: reaches_operands)
 by (rule reaches_weaken[OF args], subst tv_trait_prepared[OF link], rule body, assumption)

lemma tv_trait_operands:
 assumes link: "tv_trait_body ge tr t name ts = Some (m,theta,ps,r,b)"
  and args: "tv_args_at ge fr es s (\<lambda>xs u. reaches
    (\<lambda>k. finish_call (run_body k (eval_fuel k) (ge\<lparr>block_functions:=[]\<rparr>) m theta ps b xs)) u Q)"
 shows "tv_expr_at ge fr (Expr (ETraitCall tr t name ts es) (Some ty)) s Q"
 by (rule tv_trait_call[OF link args], assumption)

method_setup tv_trait = \<open>Attrib.thm >> (fn link => fn ctxt =>
  SIMPLE_METHOD' (resolve_tac ctxt [@{thm tv_trait_operands} OF [link]]))\<close>
end
