theory TV_Shape_Domain
imports TV_Shape_Witness TV_Derive_Link
begin

section \<open>Finite value shapes accepted by a recursive layout\<close>
definition belongs where "belongs D s F v \<longleftrightarrow> (\<exists>P::shape. P \<in> D \<and> P s F v)"
definition covers_shapes where
 "covers_shapes D R \<longleftrightarrow> (\<forall>x. realizable (R x)) \<and> D = range R"

lemma every_shape:
 assumes mono: "mono H"
     and base: "\<And>x. realizable (R x)"
     and sound: "\<And>x. R x \<in> lfp H"
     and complete: "\<And>P. P \<in> H (range R) \<Longrightarrow> \<exists>x. P=R x"
 shows "covers_shapes (lfp H) R"
 unfolding covers_shapes_def apply (intro conjI allI base)
 by (rule equalityI,rule lfp_lowerbound, use complete in blast, use sound in blast)
lemma shape_step: "mono H \<Longrightarrow> P \<in> H (lfp H) \<Longrightarrow> P \<in> lfp H"
 by (subst lfp_unfold, assumption+)

lemma bit_domain: "covers_shapes {bit_shape False,bit_shape True} bit_shape"
proof -
 have "\<And>x. bit_shape x \<in> {bit_shape False,bit_shape True}"
   by (rename_tac b, case_tac b, auto)
 then show ?thesis by (auto simp: covers_shapes_def realize_bit)
qed

lemma value_in_range: "P \<in> range R \<longleftrightarrow> (\<exists>x. P=R x)" by blast
lemma in_bit: "bit_shape b \<in> {bit_shape False,bit_shape True}" by (cases b, auto)
lemma decode_bit: "u \<in> {bit_shape False,bit_shape True} \<longleftrightarrow> (\<exists>b. u=bit_shape b)"
 using bit_domain unfolding covers_shapes_def by blast

section \<open>Owned input lists and exact retirement outside the output\<close>

definition covers_arguments where
 "covers_arguments D R \<longleftrightarrow> (\<forall>x. list_all realizable (R x)) \<and> D = range R"
definition final_arg where "final_arg D = {xs. \<exists>p\<in>D. xs=[p]}"
definition more_args where "more_args D E = {xs. \<exists>p\<in>D. \<exists>ps\<in>E. xs=p#ps}"
definition final_rep where "final_rep R x = [R x]"
definition more_reps where "more_reps R Q z = R (fst z)#Q (snd z)"

lemma final_covered:
 "covers_shapes D R \<Longrightarrow> covers_arguments (final_arg D) (final_rep R)"
 unfolding covers_shapes_def covers_arguments_def
 by (auto simp: final_rep_def final_arg_def value_in_range)
lemma extend_covered:
 "covers_shapes D R \<Longrightarrow> covers_arguments E Q \<Longrightarrow>
  covers_arguments (more_args D E) (more_reps R Q)"
 unfolding covers_shapes_def covers_arguments_def
 by (auto simp: more_reps_def more_args_def value_in_range)

definition owned_calls where
 "owned_calls D vs s \<longleftrightarrow> (\<exists>Ps\<in>D. \<exists>F. unique_fields Ps s F vs)"
definition owned_inputs where
 "owned_inputs R x vs s \<longleftrightarrow> (\<exists>F. unique_fields (R x) s F vs)"
definition settled where
 "settled s F t H \<longleftrightarrow>
   H \<subseteq> F \<union> fresh_heap s \<and> box_effect s (F-H) t \<and>
   (\<forall>i. length (heap_cells s) \<le> i \<longrightarrow> i < length (heap_cells t) \<longrightarrow>
       heap_root i \<notin> H \<longrightarrow> at_nat (heap_cells t) i = Some HeapDead)"
definition owned_values where
 "owned_values D R B = interface (owned_calls D) (owned_inputs R)
   (\<lambda>y _ _ v t. \<exists>H. B y t H v)
   (\<lambda>x vs s v t. \<forall>F y H. unique_fields (R x) s F vs \<longrightarrow> B y t H v \<longrightarrow> settled s F t H)"

lemma owned_source:
 assumes family: "covers_arguments D R"
 shows "source_covered (owned_calls D) (owned_values D R B)"
proof -
 have avail: "\<exists>vs s. owned_calls D vs s \<and> owned_inputs R x vs s" for x
 proof -
   have real: "list_all realizable (R x)" using family unfolding covers_arguments_def by simp
   obtain t F vs where rep: "unique_fields (R x) t F vs"
     using realize_fields[OF real,of empty_memory] by blast
   have legal: "R x \<in> D" using family unfolding covers_arguments_def by auto
   show ?thesis unfolding owned_calls_def owned_inputs_def
     by (rule exI[of _ vs],rule exI[of _ t], use legal rep in blast)
 qed
 show ?thesis unfolding source_covered_def owned_values_def interface_def
   by (simp only: fn_spec.select_convs simp_thms, use avail in blast)
qed
lemma owned_target:
 "covers_arguments D R \<Longrightarrow> target_covered (owned_calls D) (owned_values D R B)"
 unfolding target_covered_def fn_pre_def owned_values_def interface_def
 by (simp only: fn_spec.select_convs simp_thms, unfold covers_arguments_def owned_calls_def owned_inputs_def, blast)

abbreviation reads_domain where "reads_domain D \<equiv> (\<lambda>s v F. belongs D s F v)"
abbreviation read_value where
 "read_value D R B \<equiv> interface (ref_scope (reads_domain D)) (TV_Shape_Witness.ref_input R)
   (\<lambda>y _ s v t. fresh_result (B y) s t v) (ref_effect R)"
lemma reads_source:
 "covers_shapes D R \<Longrightarrow> source_covered (ref_scope (reads_domain D)) (read_value D R B)"
 by (rule ref_source, auto simp: covers_shapes_def belongs_def)
lemma reads_target:
 "covers_shapes D R \<Longrightarrow> target_covered (ref_scope (reads_domain D)) (read_value D R B)"
 by (rule ref_target, auto simp: covers_shapes_def belongs_def)

end
