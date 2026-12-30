theory TV_Structural
  imports TV_Induction TV_Placement
begin

section \<open>Structural natural numbers with an owned predecessor\<close>

definition tv_nat_domain where
  "tv_nat_domain ge p a b =
   lfp (\<lambda>D. p4_alt (p4_ctor ge p b [p4_box D]) (p4_ctor ge p a []))"

definition tv_nat_rep :: "genv \<Rightarrow> string list \<Rightarrow> string \<Rightarrow> string \<Rightarrow> nat \<Rightarrow> shape" where
  "tv_nat_rep ge p a b = lfp (\<lambda>R n. p4_alt
    (p4_exists (\<lambda>m. p4_guard (n = Suc m) (p4_ctor ge p b [p4_box (R m)])))
    (p4_guard (n = 0) (p4_ctor ge p a [])))"

lemma tv_alt_swap [tv_datatype_rules]: "p4_alt D E = p4_alt E D"
  by (intro ext) (auto simp: p4_alt_def)

lemma tv_nat_domain_unfold:
  "tv_nat_domain ge p a b =
   p4_alt (p4_ctor ge p b [p4_box (tv_nat_domain ge p a b)]) (p4_ctor ge p a [])"
  unfolding tv_nat_domain_def
  by (rule lfp_unfold, intro monoI tv_alt_mono tv_ctor_mono; simp add: tv_box_mono)

lemma tv_nat_rep_unfold:
  "tv_nat_rep ge p a b n = p4_alt
    (p4_exists (\<lambda>m. p4_guard (n = Suc m) (p4_ctor ge p b [p4_box (tv_nat_rep ge p a b m)])))
    (p4_guard (n = 0) (p4_ctor ge p a []))"
  unfolding tv_nat_rep_def
  apply (subst lfp_unfold)
   apply (rule monoI, rule le_funI, rule tv_alt_mono, rule tv_exists_mono, rule le_funI, rule tv_guard_mono, rule tv_ctor_mono,
      simp add: tv_box_mono le_funD)
   apply (rule tv_guard_mono, rule order_refl)
  by (rule refl)

lemma tv_nat_zero [tv_datatype_rules]:
  "tv_nat_rep ge p a b 0 = p4_ctor ge p a []"
  by (subst tv_nat_rep_unfold, intro ext) (simp add: p4_alt_def p4_exists_def p4_guard_def)

lemma tv_nat_suc [tv_datatype_rules]:
  "tv_nat_rep ge p a b (Suc n) = p4_ctor ge p b [p4_box (tv_nat_rep ge p a b n)]"
  by (subst tv_nat_rep_unfold, intro ext) (simp add: p4_alt_def p4_exists_def p4_guard_def)

lemma tv_nat_decodes [tv_representation_rules]:
  "tv_decodes (tv_nat_domain ge p a b) (tv_nat_rep ge p a b)"
proof (unfold tv_nat_domain_def, rule tv_decode_lfp)
  fix D assume hyp: "tv_decodes D (tv_nat_rep ge p a b)"
  show "tv_decodes (p4_alt (p4_ctor ge p b [p4_box D]) (p4_ctor ge p a [])) (tv_nat_rep ge p a b)"
  proof (unfold tv_decodes_def p4_alt_def, intro allI impI, elim disjE)
    fix s F v
    assume "p4_ctor ge p b [p4_box D] s F v"
    then obtain m where "p4_ctor ge p b [p4_box (tv_nat_rep ge p a b m)] s F v"
      using tv_decode_box[OF hyp] unfolding tv_decodes_def tv_one_field by blast
    then show "\<exists>n. tv_nat_rep ge p a b n s F v"
      by (rule_tac x="Suc m" in exI, simp add: tv_nat_suc)
  next
    fix s F v
    assume "p4_ctor ge p a [] s F v"
    then show "\<exists>n. tv_nat_rep ge p a b n s F v" by (rule_tac x=0 in exI, simp add: tv_nat_zero)
  qed
qed

lemma tv_nat_domainI [tv_representation_rules]:
  "tv_nat_rep ge p a b n s F v \<Longrightarrow> tv_nat_domain ge p a b s F v"
proof (induction n arbitrary: s F v)
  case 0
  then show ?case by (subst tv_nat_domain_unfold, simp only: tv_nat_zero p4_alt_def, blast)
next
  case (Suc n)
  have sub: "tv_nat_rep ge p a b n \<le> tv_nat_domain ge p a b"
    using Suc.IH unfolding le_fun_def by auto
  have "p4_ctor ge p b [p4_box (tv_nat_rep ge p a b n)] \<le>
        p4_ctor ge p b [p4_box (tv_nat_domain ge p a b)]"
    by (rule tv_ctor_mono, simp add: tv_box_mono sub)
  with Suc.prems show ?case
    by (subst tv_nat_domain_unfold, unfold tv_nat_suc p4_alt_def le_fun_def, auto)
qed

lemma tv_nat_target [tv_coverage_rules]:
  "target_covered (p4_calls [(ref,tv_nat_domain ge p a b)])
    (p4_spec [(ref,tv_nat_domain ge p a b)] (\<lambda>n. [(ref,tv_nat_rep ge p a b n)]) result out)"
  by (rule tv_target_ground, rule tv_decode_calls[OF tv_decode_args_one[OF tv_nat_decodes]])

lemma tv_place_owned [tv_coverage_rules]:
  assumes "D s F v" "finite F" "valid_footprint s F"
  shows "p4_calls [(False,D)] [v] s"
proof -
  have head: "p4_arg False D s v (own_places F)" using assms(1) by (auto simp: p4_arg_def)
  have sep: "compatible (own_places F) (own_places {})"
    by (simp add: compatible_def exclusive_def separated_def)
  let ?W = "join_resources (own_places F) (own_places {})"
  have args: "p4_arguments [(False,D)] s [v] ?W"
    using head sep by (simp only: p4_arguments.simps, blast)
  have ok: "resource_ok s ?W" using assms
    by (simp add: join_resources_def dependencies_def exclusive_def separated_def resource_ok_def)
  show ?thesis using args ok unfolding p4_calls_def by blast
qed

context peano_layout
begin

lemma tv_fresh_root:
  assumes r: "rep s F w n" and cell: "at_nat (heap_cells s) h = Some (BoxValue w)"
  shows "separated {heap_root h} F"
proof -
  have "p \<in> F \<Longrightarrow> \<not> overlaps (heap_root h) p" for p
  proof -
    assume "p \<in> F"
    then obtain i where "p = heap_root i" using member_rank[OF r] by blast
    with no_cycle[OF r cell] \<open>p \<in> F\<close> show ?thesis by auto
  qed
  then show ?thesis by (simp add: separated_def)
qed

lemma tv_nat_bridge:
  assumes names: "p4_path ge p = adt" "p4_symbol ge a = z" "p4_symbol ge b = suc"
  shows "tv_nat_rep ge p a b n s F v \<longleftrightarrow> rep s F v n"
proof (induction n arbitrary: F v)
  case 0 then show ?case by (auto simp: names tv_nat_zero p4_ctor_def rep_zero_iff)
next
  case (Suc n)
  then show ?case unfolding tv_nat_suc tv_one_field names rep_step p4_box_def
    by (fastforce intro: tv_fresh_root)
qed

lemma tv_nat_source:
  assumes names: "p4_path ge p = adt" "p4_symbol ge a = z" "p4_symbol ge b = suc"
  shows "source_covered (p4_calls [(False,tv_nat_domain ge p a b)])
    (p4_spec [(False,tv_nat_domain ge p a b)] (\<lambda>n. [(False,tv_nat_rep ge p a b n)]) result out)"
proof (rule tv_source_ground)
  fix n
  obtain s F v where r: "rep s F v n" using all_inputs by blast
  have ok: "finite F" "valid_footprint s F" using wf_rel_facts[OF rep_wf r] by auto
  have rep: "tv_nat_rep ge p a b n s F v" using r tv_nat_bridge[OF names] by simp
  show "\<exists>vs s. p4_calls [(False,tv_nat_domain ge p a b)] vs s \<and>
    p4_calls [(False,tv_nat_rep ge p a b n)] vs s"
    using tv_place_owned[where D="tv_nat_domain ge p a b", OF tv_nat_domainI[OF rep] ok]
      tv_place_owned[where D="tv_nat_rep ge p a b n", OF rep ok] by blast
qed

end

lemmas [tv_representation_rules] = peano_layout.tv_nat_bridge
lemmas [tv_coverage_rules] = peano_layout.tv_nat_source

end
