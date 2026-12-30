theory TV_Return
 imports TV_Recursive_Operands
begin

text \<open>A summary for consuming calls. Only the indicated roots may be
  recycled into the result. Cells outside this set must be preserved.
  This is an internal assertion, never a replacement for the entry effect.\<close>

definition transfer_result where
 "transfer_result s D P v t \<longleftrightarrow>
   (\<exists>m. stack_slots t = stack_slots s @ replicate m StackDead) \<and>
   length (heap_cells s) \<le> length (heap_cells t) \<and>
   (\<forall>i<length (heap_cells s). heap_root i \<notin> D \<longrightarrow>
     at_nat (heap_cells t) i = at_nat (heap_cells s) i) \<and>
   (\<exists>H. P t H v \<and> H \<subseteq> D \<union> fresh_heap s)"

lemma transfer_from_effect:
 assumes a: "box_effect s D t" and b: "fresh_result P s t v"
 shows "transfer_result s D P v t"
 using a b unfolding transfer_result_def box_effect_def fresh_result_def by fastforce

lemma transfer_prefix:
 assumes e: "box_effect p {} s" and young: "D \<subseteq> fresh_heap p"
   and run: "transfer_result s D P v t"
 shows "box_effect p {} t \<and> fresh_result P p t v"
proof -
 obtain k cs where st: "stack_slots s = stack_slots p @ replicate k StackDead"
   and hp: "heap_cells s = heap_cells p @ cs" by (rule keep_suffix[OF e])
 obtain m H where out: "stack_slots t=stack_slots s @ replicate m StackDead"
   and le: "length (heap_cells s) \<le> length (heap_cells t)"
   and old: "\<And>i. i<length (heap_cells s) \<Longrightarrow> heap_root i \<notin> D \<Longrightarrow> at_nat (heap_cells t) i=at_nat (heap_cells s) i"
   and val: "P t H v" "H \<subseteq> D \<union> fresh_heap s"
   using run unfolding transfer_result_def by blast
 have a: "stack_slots t=stack_slots p @ replicate (k+m) StackDead" by (simp add: st out replicate_add)
 have b: "length (heap_cells p) \<le> length (heap_cells t)" using hp le by simp
 have c: "at_nat (heap_cells t) i = at_nat (heap_cells p) i" if i: "i < length (heap_cells p)" for i
 proof -
  have d: "heap_root i \<notin> D" using i young by (auto simp: fresh_heap_def dest: subsetD)
  have lt: "i < length (heap_cells s)" using i hp by simp
  show ?thesis by (simp only: old[OF lt d] hp cells_prefix[OF i])
 qed
 have h: "H \<subseteq> fresh_heap p" using val(2) young by (auto simp: hp fresh_heap_def)
 show ?thesis unfolding box_effect_def fresh_result_def
   by (intro conjI, rule exI, rule a, rule b, simp add: c del: at_nat.simps, rule exI, rule conjI[OF val(1) h])
qed

lemma transfer_fresh:
 "box_effect p {} s \<Longrightarrow> box_effect s {} t \<Longrightarrow> box_effect p {} t"
 by (elim keep_suffix, rule prefix_keep, simp only: append_assoc replicate_add[symmetric], simp only: append_assoc)

lemma collapse_cleanup:
  assumes "i \<le> j"
  shows "cleanup_from i (cleanup_from j s) = cleanup_from i s"
  using assms
proof (induction i rule: inc_induct)
  case base
  show ?case by (simp only: cleanup_from_def[of j s] cleanup_retired)
next
  case (step i)
  show ?case
  proof (cases "i < length (stack_slots s)")
    case True
    have k: "i < length (stack_slots (cleanup_from j s))" using True by simp
    show ?thesis by (simp only: cleanup_step[OF k] cleanup_step[OF True] step.IH)
  next
    case False
    have "length (stack_slots s) \<le> j" using False step.hyps by simp
    then have "cleanup_from j s = s" by (simp add: cleanup_from_def retire_from_def)
    then show ?thesis by simp
  qed
qed

lemma retire_dead_power: "(drop_slot StackDead ^^ n) s = s" by (induction n) simp_all
abbreviation temporary_at where
 "temporary_at t x \<equiv> t\<lparr>stack_slots:=stack_slots t @ [StackValue x]\<rparr>"

lemma transfer_temporary:
 assumes a: "fresh_result A p s x" and e: "box_effect p {} s"
    and aa: "exclusive_shape A" and law: "exclusive_shape P"
    and temp: "box_effect (temporary_at s x) {} t \<and> fresh_result P (temporary_at s x) t v"
 shows "box_effect p {} (cleanup_from (length (stack_slots s)) t) \<and>
   fresh_result P p (cleanup_from (length (stack_slots s)) t) v"
proof -
 let ?u = "cleanup_from (length (stack_slots s)) t"
 obtain F where r: "A s F x" and f: "F \<subseteq> fresh_heap p" using a unfolding fresh_result_def by blast
 have live: "A (temporary_at s x) F x" by (rule box_facts(3)[OF aa r], simp)
 note eff = temp[THEN conjunct1]
 obtain k where st: "stack_slots t = stack_slots (temporary_at s x) @ replicate k StackDead"
   by (rule keep_suffix[OF eff])
 have stack: "stack_slots ?u=stack_slots s @ replicate (Suc k) StackDead"
   and heap: "heap_cells ?u=heap_cells (drop_value x t)"
   by (simp_all add: st cleanup_from_def retire_from_def retire_dead_power)
 have cl: "cleared t F ?u" using box_drop[OF aa box_effect_keep[OF aa live eff Int_empty_right]]
   by (simp only: cleared_def heap, blast)
 have fin: "fresh_result P s ?u v \<and> box_effect s F ?u"
   by (rule box_result_exit[OF law box_facts(2)[OF aa r] _ _ eff temp[THEN conjunct2] cl stack], simp_all add: heap)
 show ?thesis by (rule transfer_prefix[OF e f transfer_from_effect[OF fin[THEN conjunct2] fin[THEN conjunct1]]])
qed
end
