theory TV_Returned_Function
imports TV_Binary_Callback
begin
section \<open>Observing a returned callable and retiring it\<close>
abbreviation invocation where
 "invocation ge R T \<equiv> rel_fn ge (\<lambda>s F v x. R x s F v) (\<lambda>s F v x. T x s F v)
    (\<lambda>_ F p G _ _. G \<inter> insert p F = {}) (\<lambda>s G _ t H _. settled s G t H)"

definition live_function where
 "live_function ge R T t K h v f \<longleftrightarrow>
    at_nat (heap_cells t) h = Some (RcValue 1 v) \<and> intact v \<and> roots_in t K \<and>
    heap_root h \<notin> K \<and> invocation ge R T t K v f"

lemma invoke_returned:
 assumes fn: "live_function ge R T s K h v f"
   and arg: "R x s G w" and sep: "G \<inter> insert (heap_root h) K = {}"
 obtains y t H where "exec (apply_at ge (heap_root h) v w) s y t"
   "T (f x) t H y" "settled s G t H" "live_function ge R T t K h v f"
proof -
 obtain cell: "at_nat (heap_cells s) h = Some (RcValue 1 v)" and intact: "intact v"
    and roots: "roots_in s K" and apart: "heap_root h \<notin> K"
    and rep: "invocation ge R T s K v f" using fn unfolding live_function_def by blast
 have look: "observes s (heap_root h) = ResVal v"
    using cell intact unfolding observes_heap_root by (auto simp del: at_nat.simps)
 obtain y t H where run: "exec (apply_at ge (heap_root h) v w) s y t"
   and out: "T (f x) t H y" and eff: "settled s G t H"
   and usable: "invocation ge R T t K v f"
     by (rule apply_fn[OF rep look arg sep])
 have len: "length (heap_cells s) \<le> length (heap_cells t)" using eff unfolding settled_def box_effect_def by blast
 have live: "h < length (heap_cells s)" using cell by (auto split: if_splits)
 have keep: "at_nat (heap_cells t) h = Some (RcValue 1 v)"
   using eff[unfolded settled_def box_effect_def,THEN conjunct2,THEN conjunct1,THEN conjunct2,THEN conjunct2,rule_format,OF live]
     sep cell by (auto simp del: at_nat.simps)
 have more: "roots_in t K" using roots len unfolding roots_in_def by (blast intro: less_le_trans)
 show thesis by (rule that[OF run out eff],unfold live_function_def, intro conjI keep intact more apart usable)
qed

definition returned_frame where
 "returned_frame s A t H \<longleftrightarrow>
    H \<subseteq> A \<union> fresh_heap s \<and> length (heap_cells s) \<le> length (heap_cells t) \<and>
    (\<forall>i<length (heap_cells s). heap_root i \<notin> A \<longrightarrow>
       at_nat (heap_cells t) i = at_nat (heap_cells s) i) \<and>
    (\<forall>i. length (heap_cells s) \<le> i \<longrightarrow> i < length (heap_cells t) \<longrightarrow>
       heap_root i \<notin> H \<longrightarrow> at_nat (heap_cells t) i = Some HeapDead)"

definition retire_result where
 "retire_result vs s w t \<longleftrightarrow>
    (\<exists>j. stack_slots t = stack_slots s @ replicate j StackDead) \<and>
    (\<exists>k. heap_cells (drop_value w t) = heap_cells (drop_value (VTuple vs) s) @ replicate k HeapDead)"

definition callable_output where
 "callable_output ge R T A f vs s w t \<longleftrightarrow>
   (\<exists>h v K. w = VRc h \<and> length (heap_cells s) \<le> h \<and> live_function ge R T t K h v f \<and>
     (\<forall>F. A vs s F \<longrightarrow> returned_frame s F t (insert (heap_root h) K)))"

definition value_resources where
 "value_resources D vs s F \<longleftrightarrow> (\<exists>Ps\<in>D. unique_fields Ps s F vs)"
definition binary_resources where
 "binary_resources ge D vs s A \<longleftrightarrow>
   (\<exists>h w P G B F v. vs=[VRc h,w] \<and> P \<in> D \<and> P s G w \<and>
     G \<inter> insert (heap_root h) F = {} \<and> receiver2 s h B F v \<and>
     (\<forall>x y. \<exists>z. bit2_action ge B F v x y z) \<and> A = G \<union> insert (heap_root h) F)"

lemma value_resources_iff: "owned_calls D vs s \<longleftrightarrow> (\<exists>F. value_resources D vs s F)"
 unfolding value_resources_def owned_calls_def by blast
lemma binary_resources_iff: "binary_calls ge D vs s \<longleftrightarrow> (\<exists>F. binary_resources ge D vs s F)"
 unfolding binary_resources_def binary_calls_def by blast

abbreviation value_factory where
 "value_factory ge D Q R T \<equiv> interface (owned_calls D) (owned_inputs Q)
    (callable_output ge R T (value_resources D)) (\<lambda>_. retire_result)"
abbreviation binary_factory where
 "binary_factory ge D Q R T \<equiv> interface (binary_calls ge D) (binary_inputs ge Q)
    (callable_output ge R T (binary_resources ge D)) (\<lambda>_. retire_result)"

lemma value_factory_source:
 "covers_arguments D Q \<Longrightarrow> source_covered (owned_calls D) (value_factory ge D Q R T)"
 using owned_source[where D=D and R=Q and B=T]
 unfolding source_covered_def owned_values_def interface_def fn_spec.select_convs by simp
lemma value_factory_target:
 "covers_arguments D Q \<Longrightarrow> target_covered (owned_calls D) (value_factory ge D Q R T)"
 using owned_target[where D=D and R=Q and B=T]
 unfolding target_covered_def fn_pre_def owned_values_def interface_def fn_spec.select_convs by simp
end
