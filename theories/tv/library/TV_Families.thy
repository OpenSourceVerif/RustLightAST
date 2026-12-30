theory TV_Families
  imports TV_Induction TV_Storage RustLight_TV.TV_Semantic_Props
begin

section \<open>Admission, readiness and dispatch are distinct premises\<close>

lemma tv_entry_ready [tv_family_rules]:
  assumes raw: "\<not> bodies_elaborated ge" and link: "prepare_instance ge p ts = Some (scope,m,theta,ps,r,b)"
  shows "prepare_call ge p ts \<noteq> None"
  by (simp only: checked_entry_prepared[OF raw link] option.distinct not_False_eq_True)

lemma tv_method_ready [tv_family_rules]:
  "method_instance ge tr t n [] = Some (m,theta,f) \<Longrightarrow>
   check_method_instance (ge\<lparr>block_functions := []\<rparr>) tr t m theta f = Some (ps,r,b) \<Longrightarrow>
   p4_ready_method ge tr t n"
  unfolding p4_ready_method_def by fastforce

lemma tv_dispatchE [tv_family_rules]:
  assumes "p4_ready_method ge tr t n"
  obtains m theta f ps r b where
    "method_instance ge tr t n [] = Some (m,theta,f)"
    "check_method_instance (ge\<lparr>block_functions := []\<rparr>) tr t m theta f = Some (ps,r,b)"
    "\<And>k vs. p4_method_call ge tr t n k vs =
      finish_call (run_body k (eval_fuel k) (ge\<lparr>block_functions := []\<rparr>) m theta ps b vs)"
proof -
  from assms obtain m theta f where sel: "method_instance ge tr t n [] = Some (m,theta,f)"
    and ok: "check_method_instance (ge\<lparr>block_functions := []\<rparr>) tr t m theta f \<noteq> None"
    unfolding p4_ready_method_def by blast
  from ok obtain ps r b where chk:
    "check_method_instance (ge\<lparr>block_functions := []\<rparr>) tr t m theta f = Some (ps,r,b)"
    by auto
  show thesis by (rule that[OF sel chk], unfold p4_method_call_def,
                  rule method_checked_dispatch[OF sel chk])
qed

lemma tv_prepared_call [tv_call_rules]:
  assumes prep: "prepare_call ge p ts = Some (scope,m,theta,ps,b)"
    and run: "reaches (\<lambda>k. run_body k (eval_fuel k) scope m theta ps b vs) s
       (\<lambda>v t. Q v (cleanup_from (length (stack_slots s)) t))"
  shows "reaches (\<lambda>k. p4_entry_call ge p ts k vs) s Q"
  unfolding p4_entry_call_def eval_call_with_types_def
  apply (rule reaches_shift)
  by (simp only: eval_fuel.simps eval_step_def evaluator.select_convs eval_call_step_def
       prep option.case prod.case, rule reaches_finish_call[OF run])

lemma tv_dispatched_call [tv_call_rules]:
  assumes ready: "p4_ready_method ge tr t n"
    and run: "\<And>m theta f ps r b. method_instance ge tr t n [] = Some (m,theta,f) \<Longrightarrow>
       check_method_instance (ge\<lparr>block_functions := []\<rparr>) tr t m theta f = Some (ps,r,b) \<Longrightarrow>
       reaches (\<lambda>k. run_body k (eval_fuel k) (ge\<lparr>block_functions := []\<rparr>) m theta ps b vs) s
       (\<lambda>v u. Q v (cleanup_from (length (stack_slots s)) u))"
  shows "reaches (\<lambda>k. p4_method_call ge tr t n k vs) s Q"
proof (rule tv_dispatchE[OF ready])
  fix m theta f ps r b
  assume sel: "method_instance ge tr t n [] = Some (m,theta,f)"
    and chk: "check_method_instance (ge\<lparr>block_functions := []\<rparr>) tr t m theta f = Some (ps,r,b)"
    and eq: "\<And>k vs. p4_method_call ge tr t n k vs =
      finish_call (run_body k (eval_fuel k) (ge\<lparr>block_functions := []\<rparr>) m theta ps b vs)"
  show ?thesis unfolding eq by (rule reaches_finish_call[OF run[OF sel chk]])
qed

lemma tv_entry_mono [tv_call_rules]:
  "k \<le> l \<Longrightarrow> action_mono (p4_entry_call ge p ts k vs) (p4_entry_call ge p ts l vs)"
  unfolding p4_entry_call_def eval_call_with_types_def by (rule evaluator_mono_call[OF eval_fuel_mono])

lemma tv_method_mono [tv_call_rules]:
  assumes "k \<le> l"
  shows "action_mono (p4_method_call ge tr t n k vs) (p4_method_call ge tr t n l vs)"
  unfolding p4_method_call_def invoke_method_def
  apply (simp only: Let_def case_prod_beta)
  using assms eval_fuel_mono[OF assms] by action_structure

lemma tv_apply_mono [tv_call_rules]:
  assumes "k \<le> l"
  shows "action_mono (p4_apply ge p w k vs) (p4_apply ge p w l vs)"
  unfolding p4_apply_def apply_value_def
  apply (simp only: Let_def case_prod_beta)
  using assms eval_fuel_mono[OF assms] by action_structure

lemma tv_refine_observation [tv_call_rules]:
  assumes R: "p4_refine call f S" and pre: "fn_pre S x vs s"
    and mono: "\<And>k l. k \<le> l \<Longrightarrow> action_mono (call k vs) (call l vs)"
    and observed: "run (call k vs) s = (r,t)" and finished: "r \<noteq> ResTimeout"
  shows "\<exists>v. r = ResVal v \<and> fn_post S x (f x) vs s v t"
proof -
  obtain w u where stable: "exec (\<lambda>k. call k vs) s w u" and post: "fn_post S x (f x) vs s w u"
    using R pre unfolding p4_refine_def reaches_def by blast
  obtain n where st: "\<forall>l\<ge>n. run (call l vs) s = (ResVal w,u)"
    using stable unfolding exec_def by blast
  have "run (call (max k n) vs) s = (r,t)"
    using mono[of k "max k n"] observed finished unfolding action_mono_def by auto
  with st[THEN spec, of "max k n"] post show ?thesis by auto
qed

section \<open>One representation and one receiver across calls\<close>

lemma tv_rep_transport [tv_family_rules]:
  "p4_rep ge ty R \<Longrightarrow> R x s F v \<Longrightarrow> p4_retained s v t \<Longrightarrow> p4_typed ge t ty v \<Longrightarrow> R x t F v"
  unfolding p4_rep_def by blast

lemma tv_rep_unique [tv_family_rules]:
  "p4_rep ge ty R \<Longrightarrow> R x s F v \<Longrightarrow> R y s F v \<Longrightarrow> x = y"
  unfolding p4_rep_def by blast

lemma tv_rep_instance [tv_family_rules]:
  assumes ok: "p4_memory_ok [encode a] s"
    and inj: "inj encode" and typed: "\<And>x u. p4_typed ge u ty (encode x)"
  shows "p4_rep ge ty (\<lambda>x. p4_exact (encode x))"
  using assms by (auto simp: p4_rep_def p4_runtime_def p4_exact_def p4_atom_def inj_eq; blast)

lemma tv_rep_bool [tv_family_rules]:
  "p4_rep ge TyBool (\<lambda>b. p4_exact (VBool b))"
  by (rule tv_rep_instance[where a=False and s=empty_memory])
     (auto simp: p4_memory_ok_def empty_memory_def inj_def intro: p4_typed_p4_typed_list.boolean)

lemma tv_dyn_reuse [tv_call_rules]:
  assumes dyn: "p4_dyn ge S f s F (VRc h)"
    and cell: "at_nat (heap_cells s) h = Some (RcValue (Suc n) receiver)" and ok: "intact receiver"
    and keep: "p4_retained s (VRc h) u"
  shows "p4_dyn ge S f u F (VRc h)"
proof -
  obtain m where new: "at_nat (heap_cells u) h = Some (RcValue (Suc m) receiver)"
    using tv_retained_rc[OF keep cell ok] by blast
  have frame: "F = {}" using dyn unfolding p4_dyn_def by simp
  show ?thesis unfolding p4_dyn_def
    apply (intro conjI frame, rule exI[of _ h], rule exI[of _ m], rule exI[of _ receiver])
    apply (intro conjI refl new allI impI)
    subgoal for w x vs
      using dyn cell tv_retained_trans[OF keep, of w]
      unfolding p4_dyn_def by (auto simp del: at_nat.simps)
    done
qed

lemma tv_dyn_call [tv_call_rules]:
  assumes dyn: "p4_dyn ge S f s F (VRc h)"
    and cell: "at_nat (heap_cells s) h = Some (RcValue (Suc n) receiver)"
    and keep: "p4_retained s (VRc h) u" and budget: "p4_memory_ok (VRc h#vs) u"
    and pre: "fn_pre S x vs u"
  shows "reaches (\<lambda>k. p4_apply ge (heap_root h) receiver k vs) u
      (\<lambda>w t. fn_post S x (f x) vs u w t \<and> p4_memory_ok [VRc h,w] t \<and> p4_retained u (VRc h) t)"
  using dyn cell keep budget pre unfolding p4_dyn_def by (auto simp del: at_nat.simps)

end
