theory TV_Forward_Match
imports TV_Forward
begin

definition tested where
 "tested g fr s e b t \<longleftrightarrow> tv_place_at g fr e s
    (\<lambda>p u. u = t \<and> run (read_place p) u = (ResVal (VBool b),u))"
lemma test_local:
 "map_of (variables fr) i = Some p \<Longrightarrow> run (read_place p) s = (ResVal (VBool b),s) \<Longrightarrow>
  tested g fr s (Expr (EVar (Local n i)) (Some TyBool)) b s"
 unfolding tested_def by (rule tv_place_var, assumption, simp)

abbreviation push_test where
 "push_test s b \<equiv> s\<lparr>stack_slots := stack_slots s @ [StackValue (VBool b)]\<rparr>"
lemma test_tmp:
 "materializes n \<Longrightarrow> bval g fr s (Expr n ann) b \<Longrightarrow>
   tested g fr s (Expr n ann) b (push_test s b)"
 unfolding tested_def bval_iff
 apply (rule tv_place_rvalue, assumption, erule reaches_weaken)
 by (simp add: reaches_constant_iff alloc_slot_def read_place_def nth_append bind_v_def pure_v_def emit_def)

lemma bit_pattern:
 "run (read_place p) s = (ResVal (VBool b),s) \<Longrightarrow>
  exec (\<lambda>k. match_pattern k g (PLit (LBool a)) TyBool p) s (if b=a then Some [] else None) s"
 apply (rule exec_shift)
 by (simp add: exec_def literal_val_def pure_v_def bind_v_def emit_def eq_commute)
lemma bit_select:
 assumes r: "run (read_place p) s = (ResVal (VBool b),s)"
 and x: "bval g fr s l a" and y: "bval g fr s h c"
 shows "tv_arms_at g fr p TyBool
     (Arm (PLit (LBool True)) None l # Arm (PLit (LBool False)) None h # rest) s
     (\<lambda>v u. v = VBool (case b of True \<Rightarrow> a | False \<Rightarrow> c) \<and> u = s)"
 apply (cases b)
  subgoal premises pre
    apply (rule tv_arm_hit, rule reaches_from_exec[OF bit_pattern[OF r]])
    apply (simp add: pre reaches_constant_iff commit_bindings_def pure_v_def emit_def)
    by (rule reaches_weaken[OF x[unfolded bval_iff]], auto)
  subgoal premises pre
    apply (rule tv_arm_miss, rule reaches_from_exec[OF bit_pattern[OF r]])
    apply (simp only: pre simp_thms if_False)
    apply (rule tv_arm_hit, rule reaches_from_exec[OF bit_pattern[OF r]])
    apply (simp add: pre reaches_constant_iff commit_bindings_def pure_v_def emit_def)
    by (rule reaches_weaken[OF y[unfolded bval_iff]], auto)
 done

definition returning where
 "returning g fr s e b t \<longleftrightarrow> tv_expr_at g fr e s (\<lambda>v u. v = VBool b \<and> u = t)"
lemma return_case:
 assumes a: "tested g fr s (Expr n (Some TyBool)) b t"
 and x: "bval g fr t l a" and y: "bval g fr t h c"
 shows "returning g fr s (Expr (EMatch (Expr n (Some TyBool))
    (Arm (PLit (LBool True)) None l # Arm (PLit (LBool False)) None h # rest)) (Some TyBool))
    (case b of True \<Rightarrow> a | False \<Rightarrow> c) t"
 unfolding returning_def
 apply (rule tv_match_arm, simp, rule reaches_weaken[OF a[unfolded tested_def]])
 by (elim conjE, hypsubst, rule bit_select[OF _ x y], assumption)

lemma return_convert: "returning g fr s e b t \<Longrightarrow> b = c \<Longrightarrow> returning g fr s e c t"
 by simp

lemma return_call:
 assumes prep: "prepare_call ge p [] = Some (g,m,[],ps,Body [] (Some e))"
  and args: "exec (\<lambda>k. bind_args k g ps vs) s bs u"
  and expr: "returning g (enter_scope (empty_frame\<lparr>lexical_module := m\<rparr>) bs) u e b z"
  and exit: "cleanup_from (length (stack_slots s)) (cleanup_from (length (stack_slots u)) z) = t"
 shows "tv_call_at ge p vs s (\<lambda>v q. v = VBool b \<and> q = t)"
proof -
 have body: "tv_block_at g (enter_scope (empty_frame\<lparr>lexical_module := m\<rparr>) bs)
    (Body [] (Some e)) u (\<lambda>v q. v = VBool b \<and> cleanup_from (length (stack_slots s)) q = t)"
    unfolding eval_block_def
    apply (simp only: enter_block.simps list.map concat.simps Let_def if_True simp_thms)
    by (rule tv_block_nil, rule reaches_weaken[OF expr[unfolded returning_def]]) (simp add: exit)
 show ?thesis
  apply (rule call_stepI, simp only: eval_call_step_def prep option.case prod.case run_body_def)
  apply (rule reaches_catch, rule reaches_bind, rule reaches_from_exec[OF args])
  using body unfolding eval_block_def by (simp add: empty_frame_def)
qed

definition case_spec where
 "case_spec enc extra = interface (scalar_calls enc) (\<lambda>x vs _. vs = enc x)
   (\<lambda>b _ _ v _. v = VBool b)
   (\<lambda>_ vs s _ t. t = s\<lparr>stack_slots := stack_slots s @ replicate (2 * length vs + extra) StackDead\<rparr>)"
lemma case_entry:
 assumes body: "\<And>x s. tv_call_at g path (enc x) s (\<lambda>v t. v = VBool (f x) \<and>
     t = s\<lparr>stack_slots := stack_slots s @ replicate (2 * length (enc x) + extra) StackDead\<rparr>)"
 shows "validates_entry g path (scalar_calls enc) f (case_spec enc extra)"
 unfolding case_spec_def
 apply (rule forward_interface)
  apply (auto simp: scalar_calls_def)[1]
 unfolding rel_hoare_def
 by (intro allI impI, elim conjE, hypsubst, rule body[unfolded reaches_def])

ML \<open>
structure TV_Match =
struct
open TV_Forward
fun match_tac mode prep defs ctxt =
 let
  val base = put_simpset HOL_basic_ss ctxt addsimps (@{thms split_paired_all prod.case} @ defs)
  val clean = ctxt addsimps @{thms cleanup_from_def retire_from_def numeral_eq_Suc}
  fun rule th = resolve_tac ctxt [th]
  val side = scalar_side ctxt
  fun test paired = SUBGOAL (fn (goal,i) =>
   let val c = conclusion goal
       val kind = head (at 0 (at 3 c))
       val local_var = kind = "EVar"
       val r = if local_var then @{thm test_local} else @{thm test_tmp}
       val src = if paired then show ctxt goal (at 4 c) else "-"
       val sub = if local_var then (side i THEN side i)
                 else (side i THEN walk mode ctxt paired "body.test.value" 1 i)
   in fn st => (rule r i THEN sub) st |> Seq.map (fn result =>
       (trace mode ctxt "body.test" goal src kind r; result)) end)
  val body = SUBGOAL (fn (goal,i) =>
   let val c = conclusion goal
       val key = head (at 0 (at 3 c))
       val paired = case mode of Target => false | Pair => head (at 4 c) = "case_bool"
       val src = if paired then show ctxt goal (at 4 c) else "-"
       val start = if paired then all_tac else rule @{thm return_convert} i
       val finish = if paired then all_tac else SOLVED' (simp_tac ctxt) i
       val r = @{thm return_case}
   in fn st => if key <> "EMatch" then Seq.empty else
       (start THEN rule r i THEN test paired i THEN
        walk mode ctxt paired "body.true" 1 i THEN walk mode ctxt paired "body.false" 1 i THEN finish) st
         |> Seq.map (fn result => (trace mode ctxt "body" goal src key r; result)) end)
 in fn i => rule @{thm case_entry} i THEN simp_tac base i THEN
    rule (@{thm return_call} OF [prep]) i THEN
    rule @{thm exec_shift} i THEN rule @{thm execI_all} i THEN side i THEN
    body i THEN SOLVED' (simp_tac clean) i
 end
fun match_method mode (prep,defs) ctxt =
  SIMPLE_METHOD' (measured (tag mode) ctxt (match_tac mode prep defs ctxt))

end
\<close>
method_setup tv_match_target = \<open>TV_Forward.parser >> TV_Match.match_method TV_Forward.Target\<close>
method_setup tv_match_pair = \<open>TV_Forward.parser >> TV_Match.match_method TV_Forward.Pair\<close>
end
