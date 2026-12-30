theory TV_Retire imports TV_Return
begin

text \<open>Recover the caller's effect after dropping a suffix in reverse
  declaration order. The release evidence is built from the computed
  drop expression. No number of slots or moved cells is prescribed.\<close>

lemma release_moved:
 assumes cell: "at_nat (heap_cells s) i = Some BoxMoved"
 shows "cleared s {heap_root i} (drop_value (VBox i) s)"
proof -
 have hole: "release k VHole b = b" for k b by (cases k) simp_all
 have d: "drop_value (VBox i) s = free_cell i s"
   by (simp add: hole drop_value_def release_one_def strong_count_def cell del: at_nat.simps)
 show ?thesis unfolding d cleared_def by (simp only: kill_lookup) (use known_cell[OF cell] in \<open>auto split: if_splits\<close>)
qed

lemma release_empty: "cleared s {} s" by (simp add: cleared_def)
lemma release_more:
 "cleared s F t \<Longrightarrow> cleared t G u \<Longrightarrow> cleared s (G \<union> F) u"
 unfolding cleared_def by fastforce

lemma release_live:
 fixes p u :: memory
 assumes law: "exclusive_shape P" and x: "P s F v"
   and eff: "box_effect p {} u" and cl: "cleared u G t" and sep: "F \<inter> G = {}"
   and same: "\<And>i. heap_root i \<in> F \<Longrightarrow> at_nat (heap_cells p) i=at_nat (heap_cells s) i"

 shows "cleared u (F \<union> G) (drop_value v t)"
proof -
 have keep: "P p F v" by (rule box_facts(3)[OF law x same])
 have before: "P u F v" by (rule box_effect_keep[OF law keep eff], simp)
 have after: "P t F v" by (rule box_facts(3)[OF law before]) (use cl sep in \<open>unfold cleared_def, fastforce\<close>)
 show ?thesis by (rule release_more[OF cl box_drop[OF law after]])
qed
lemma release_handle:
 fixes p u :: memory
 assumes eff: "box_effect p {} u" and cl: "cleared u G t" and sep: "heap_root i \<notin> G"
   and moved: "at_nat (heap_cells p) i=Some BoxMoved"
 shows "cleared u ({heap_root i} \<union> G) (drop_value (VBox i) t)"
proof -
 have a: "at_nat (heap_cells u) i = Some BoxMoved"
   using eff[unfolded box_effect_def,THEN conjunct2,THEN conjunct2,rule_format,OF known_cell[OF moved]] moved by simp
 have b: "at_nat (heap_cells t) i = Some BoxMoved" using cl a sep unfolding cleared_def by metis
 show ?thesis by (rule release_more[OF cl release_moved[OF b]])
qed

lemma suffix_exit:
 fixes p s u :: memory
 assumes eff: "box_effect p {} u" and fr: "fresh_result P p u w"
    and law: "exclusive_shape P"
    and st: "stack_slots p = stack_slots s @ slots"
    and hp: "heap_cells (cleanup_from (length (stack_slots s)) u) = heap_cells t"
    and cl: "cleared u F t" and old: "roots_in s F"
    and len: "length (heap_cells p) = length (heap_cells s)"
    and same: "\<And>i. heap_root i \<notin> F \<Longrightarrow> at_nat (heap_cells p) i = at_nat (heap_cells s) i"
    and size: "length (heap_cells t) = length (heap_cells u)"
 shows "fresh_result P s (cleanup_from (length (stack_slots s)) u) w \<and>
    box_effect s F (cleanup_from (length (stack_slots s)) u)"
proof -
 let ?v = "cleanup_from (length (stack_slots s)) u"
 obtain k where a: "stack_slots u = stack_slots p @ replicate k StackDead" by (rule keep_suffix[OF eff])
 have b: "stack_slots ?v=stack_slots s @ replicate (length slots+k) StackDead"
   by (simp add: cleanup_from_def retire_from_def a st retire_dead_power)
 have c: "cleared u F ?v" using cl unfolding cleared_def hp by assumption
 show ?thesis by (rule box_result_exit[OF law old len _ eff fr c b], rule same, assumption, simp only: hp size)
qed

lemma cleanup_heap:
 fixes p s u :: memory
 assumes st: "stack_slots p = stack_slots s @ slots" and eff: "box_effect p {} u"
 shows "heap_cells (cleanup_from (length (stack_slots s)) u) = heap_cells (fold drop_slot (rev slots) u)"
proof -
 obtain k where a: "stack_slots u = stack_slots p @ replicate k StackDead" by (rule keep_suffix[OF eff])
 show ?thesis by (simp add: cleanup_from_def a st retire_from_def retire_dead_power)
qed

lemma exit_owned:
 fixes P R :: shape
 assumes out: "fresh_result P s t v \<and> box_effect s D t"
   and x: "R s F a" and unique: "\<And>G. R s F a \<Longrightarrow> R s G a \<Longrightarrow> F=G" and eq: "F=D"
 shows "(\<exists>H. P t H v \<and> H \<subseteq> fresh_heap s) \<and>
    (\<forall>b G. [a]=[b] \<longrightarrow> R s G b \<longrightarrow> box_effect s G t)"
proof -
 have one: "R s G a \<Longrightarrow> G = D" for G using unique[OF x, of G] eq by simp
 show ?thesis
   apply (rule conjI[OF out[unfolded fresh_result_def,THEN conjunct1]])
   apply (simp only: list.inject)
   apply (intro allI impI, elim conjE, hypsubst)
   by (subst one, assumption, rule out[THEN conjunct2])
qed

lemma exit_shared:
 assumes out: "fresh_result P s t v \<and> box_effect s {} t"
   and read: "Option.bind (root_value s i) (project_value ps) = Some a"
   and law: "exclusive_shape R" and x: "R s F a"
 shows "(\<exists>H. P t H v \<and> H \<subseteq> fresh_heap s) \<and>
    ((\<exists>k. stack_slots t=stack_slots s @ replicate k StackDead) \<and>
    (\<exists>cs. heap_cells t=heap_cells s @ cs) \<and>
    (\<exists>r qs b G. [VRef Shared (Place i ps)]=[VRef Shared (Place r qs)] \<and>
       Option.bind (root_value t r) (project_value qs) = Some b \<and> R t G b))"
proof -
 obtain k cs where st: "stack_slots t=stack_slots s @ replicate k StackDead" and hp: "heap_cells t=heap_cells s @ cs"
   by (rule keep_suffix[OF out[THEN conjunct2]])
 have r: "Option.bind (root_value t i) (project_value ps) = Some a"
   using read by (cases i) (auto simp: st hp nth_append split: if_splits)
 have live: "R t F a" by (rule box_effect_keep[OF law x out[THEN conjunct2]], simp)
 show ?thesis
  apply (rule conjI[OF out[unfolded fresh_result_def,THEN conjunct1]])
  by (intro conjI, rule exI, rule st, rule exI, rule hp, intro exI conjI, rule refl, rule r, rule live)
qed

end
