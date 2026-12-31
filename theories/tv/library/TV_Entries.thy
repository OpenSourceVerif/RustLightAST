theory TV_Entries
  imports TV_Codecs
begin

section \<open>Separate obligations for the two generated interface forms\<close>

lemma tv_no_type_args [tv_call_rules]:
  "p4_refine (p4_entry_call ge p []) f S \<longleftrightarrow> fn_refinement ge p f S"
  unfolding p4_refine_def p4_entry_call_def fn_refinement_def
  by (simp only: eval_call_with_types_no_types)

lemma tv_groundI [tv_refinement_rules]:
  assumes "\<And>x vs s. p4_calls ds vs s \<Longrightarrow> p4_calls (ins x) vs s \<Longrightarrow>
    tv_call_at ge p vs s (\<lambda>v t.
      (\<exists>H. out (f x) t H v \<and> result t H v) \<and>
      (\<forall>W. p4_arguments ds s vs W \<and> resource_ok s W \<longrightarrow>
        (\<exists>H. result t H v \<and> p4_frame W s H t)))"
  shows "fn_refinement ge p f (p4_spec ds ins result out)"
  unfolding p4_spec_def fn_return_iff execution_refinement_def
  using assms unfolding p4_calls_def reaches_def by simp

lemma tv_extendedI [tv_refinement_rules]:
  assumes "\<And>x vs s. p4_scope ds vs s \<Longrightarrow> p4_calls (ins x) vs s \<Longrightarrow>
    reaches (\<lambda>k. call k vs) s (\<lambda>v t.
      (\<exists>H. out (f x) t H v \<and> result t H v) \<and>
      p4_clean vs s v t \<and> (\<forall>W. p4_arguments ds s vs W \<longrightarrow> agrees_on (shared W) s t))"
  shows "p4_refine call f (p4_extended ds ins result out)"
  unfolding p4_extended_def p4_return_iff execution_refinement_def
  using assms unfolding reaches_def by simp

lemma tv_target_ground [tv_target_rules]:
  "(\<And>vs s. p4_calls ds vs s \<Longrightarrow> \<exists>x. p4_calls (ins x) vs s) \<Longrightarrow>
    target_covered (p4_calls ds) (p4_spec ds ins result out)"
  by (simp add: target_covered_def fn_pre_def p4_spec_def return_spec_def p4_calls_def)

lemma tv_target_extended [tv_target_rules]:
  "(\<And>vs s. p4_scope ds vs s \<Longrightarrow> \<exists>x. p4_calls (ins x) vs s) \<Longrightarrow>
    target_covered (p4_scope ds) (p4_extended ds ins result out)"
  by (simp add: target_covered_def fn_pre_def p4_extended_def return_spec_def)

lemma tv_source_ground [tv_source_rules]:
  "(\<And>x. \<exists>vs s. p4_calls ds vs s \<and> p4_calls (ins x) vs s) \<Longrightarrow>
    source_covered (p4_calls ds) (p4_spec ds ins result out)"
  by (simp add: source_covered_def p4_spec_def return_spec_def p4_calls_def)

lemma tv_source_extended [tv_source_rules]:
  "(\<And>x. \<exists>vs s. p4_scope ds vs s \<and> p4_calls (ins x) vs s) \<Longrightarrow>
    source_covered (p4_scope ds) (p4_extended ds ins result out)"
  by (simp add: source_covered_def p4_extended_def return_spec_def)

lemma tv_reject_missing_input [tv_coverage_rules]:
  "(\<And>vs s. C vs s \<Longrightarrow> \<not> I x vs s) \<Longrightarrow>
    \<not> source_covered C (interface C I out eff)"
  unfolding source_covered_def interface_def by auto

lemma tv_reject_unrelated_call [tv_coverage_rules]:
  "C vs s \<Longrightarrow> (\<And>x. \<not> I x vs s) \<Longrightarrow> \<not> target_covered C (interface C I out eff)"
  unfolding target_covered_def interface_def fn_pre_def by auto

section \<open>One normal execution must work for every interpretation\<close>

lemma tv_exec_unique [tv_call_rules]:
  assumes "exec A s v t" "exec A s w u"
  shows "w = v \<and> u = t"
proof -
  obtain k where one: "\<And>n. n \<ge> k \<Longrightarrow> run (A n) s = (ResVal v,t)"
    using assms(1) unfolding exec_def by blast
  obtain l where two: "\<And>n. n \<ge> l \<Longrightarrow> run (A n) s = (ResVal w,u)"
    using assms(2) unfolding exec_def by blast
  show ?thesis using one[of "max k l"] two[of "max k l"] by simp
qed

text \<open>Property preservation uses the same execution and a unique
  interpretation of its output. It requires neither coverage judgment.\<close>
corollary return_property_preservation:
  assumes R: "execution_refinement call A C f I Out E"
    and pre: "A x" "C vs s" "I x vs s" "P x"
    and source: "\<And>z. A z \<Longrightarrow> P z \<Longrightarrow> Q z (f z)"
    and run: "exec (\<lambda>k. call k vs) s v t" and obs: "Out y v t"
    and unique: "\<And>a b. Out a v t \<Longrightarrow> Out b v t \<Longrightarrow> a = b"
  shows "Q x y \<and> E vs s v t"
proof -
  obtain w u where ex: "exec (\<lambda>k. call k vs) s w u" and out: "Out (f x) w u" and eff: "E vs s w u"
    using R pre unfolding execution_refinement_def by blast
  from tv_exec_unique[OF run ex] out eff have "Out (f x) v t" "E vs s v t" by simp_all
  with unique[OF obs] source[OF pre(1,4)] show ?thesis by blast
qed

lemma tv_all_interpretations [tv_call_rules]:
  assumes R: "p4_refine call f S" and T: "target_covered C S" and legal: "C vs s"
  shows "\<exists>v t. exec (\<lambda>k. call k vs) s v t \<and>
    (\<forall>x. fn_pre S x vs s \<longrightarrow> fn_post S x (f x) vs s v t)"
proof -
  obtain x where "fn_pre S x vs s" using T legal unfolding target_covered_def by blast
  then obtain v t where run: "exec (\<lambda>k. call k vs) s v t"
    using R unfolding p4_refine_def reaches_def by blast
  have "fn_post S y (f y) vs s v t" if pre_y: "fn_pre S y vs s" for y
  proof -
    obtain w u where ex: "exec (\<lambda>k. call k vs) s w u" and post: "fn_post S y (f y) vs s w u"
      using R pre_y unfolding p4_refine_def reaches_def by blast
    from tv_exec_unique[OF run ex] post show ?thesis by simp
  qed
  with run show ?thesis by blast
qed

text \<open>The intermediate assertion receives the actual result and state
  of the callee. Neither may be chosen by the caller.\<close>
lemma tv_use_contract [tv_call_rules]:
  assumes R: "p4_refine call f S" and pre: "fn_pre S x vs s"
    and cont: "\<And>v t. fn_post S x (f x) vs s v t \<Longrightarrow> reaches (\<lambda>k. next k v) t Q"
  shows "reaches (\<lambda>k. bind_v (call k vs) (next k)) s Q"
proof -
  have "reaches (\<lambda>k. call k vs) s (fn_post S x (f x) vs s)"
    using R pre unfolding p4_refine_def by blast
  then show ?thesis by (rule reaches_bind[OF reaches_weaken]) (rule cont)
qed

lemma tv_contract_consequence [tv_call_rules]:
  assumes "p4_refine call g A" "implements_spec g A f S"
  shows "p4_refine call f S"
proof (unfold p4_refine_def, intro allI impI)
  fix x vs s
  assume "fn_pre S x vs s"
  then obtain y where pre: "fn_pre A y vs s"
    and post: "\<forall>v t. fn_post A y (g y) vs s v t \<longrightarrow> fn_post S x (f x) vs s v t"
    using assms(2) unfolding implements_spec_def by blast
  have "reaches (\<lambda>k. call k vs) s (fn_post A y (g y) vs s)"
    using pre assms(1) unfolding p4_refine_def by blast
  then show "reaches (\<lambda>k. call k vs) s (fn_post S x (f x) vs s)"
    by (rule reaches_weaken) (use post in blast)
qed

end
