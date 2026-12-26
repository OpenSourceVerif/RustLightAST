theory TV_Box_Result
imports "RustLight_TV_Direct.TV_Box_Ownership"
begin

section \<open>Returning a fresh result from a call on uniquely owned boxes\<close>

text \<open>The footprint F describes old cells to retire. Cells outside F
remain unchanged up to the original heap bound. A call on a clone can
therefore retire the clone without invalidating its caller's old cells.
These rules require exclusive shapes. They do not apply to aliased boxes.\<close>

context peano_layout
begin
lemma rep_exclusive: "exclusive_shape (\<lambda>s F v. rep s F v n)"
 unfolding box_laws_def
proof (intro allI impI)
 fix s F v assume a: "rep s F v n"
 have valid: "roots_in s F"
   unfolding roots_in_def by (rule subsetI, drule member_rank[OF a]) (auto split: if_splits)
 show "intact v \<and> roots_in s F \<and>
    (\<forall>t. (\<forall>i. heap_root i \<in> F \<longrightarrow> at_nat (heap_cells t) i = at_nat (heap_cells s) i) \<longrightarrow> rep t F v n) \<and>
    (\<exists>t G w. exec (\<lambda>k. clone_val k v) s w t \<and> rep t G w n \<and> G \<subseteq> fresh_heap s \<and> appended s t) \<and>
    (\<forall>k. card F \<le> k \<longrightarrow> cleared s F (release k v s))"
   apply (rule conjI[OF wf_intact[OF rep_wf a]], rule conjI[OF valid], rule conjI)
    apply (intro allI impI, rule rep_frame[OF a], blast)
   apply (rule conjI)
    using clone_exact[OF a] unfolding appended_def apply blast
   by (simp add: chain_length[OF a] cleared_def release_exact[OF a] del: at_nat.simps)
qed
end

definition box_effect where
 "box_effect s F t \<longleftrightarrow> (\<exists>m. stack_slots t = stack_slots s @ replicate m StackDead) \<and>
  length (heap_cells s) \<le> length (heap_cells t) \<and>
  (\<forall>j<length (heap_cells s). at_nat (heap_cells t) j =
    (if heap_root j \<in> F then Some HeapDead else at_nat (heap_cells s) j))"

definition fresh_result :: "shape \<Rightarrow> memory \<Rightarrow> memory \<Rightarrow> rval \<Rightarrow> bool" where
 "fresh_result P s t v \<longleftrightarrow> (\<exists>H. P t H v \<and> H \<subseteq> fresh_heap s)"

lemma box_effect_keep:
 assumes law: "exclusive_shape P" and rep: "P s F v" and eff: "box_effect s G t" and sep: "F \<inter> G = {}"
 shows "P t F v"
proof (rule box_facts(3)[OF law rep])
 fix i assume i: "heap_root i \<in> F"
 have old: "i < length (heap_cells s)"
   using box_facts(2)[OF law rep] i by (auto simp: roots_in_def dest: subsetD)
 have away: "heap_root i \<notin> G" using sep i by blast
 show "at_nat (heap_cells t) i = at_nat (heap_cells s) i"
   using eff old away unfolding box_effect_def by metis
qed

lemma box_result_clone:
 assumes a: "appended s t" and f: "G \<subseteq> fresh_heap s" and e: "box_effect t G u"
   and r: "fresh_result P t u v"
 shows "box_effect s {} u" "fresh_result P s u v"
proof -
 obtain cs where c: "stack_slots t = stack_slots s" "heap_cells t = heap_cells s @ cs"
   using a unfolding appended_def by blast
 have lt: "length (heap_cells s) \<le> length (heap_cells t)" by (simp add: c)
 have old: "at_nat (heap_cells u) j = at_nat (heap_cells s) j"
   if j: "j < length (heap_cells s)" for j
 proof -
   have no: "heap_root j \<notin> G" using f j by (auto simp: fresh_heap_def)
   have "at_nat (heap_cells u) j = at_nat (heap_cells t) j"
     using e no less_le_trans[OF j lt] unfolding box_effect_def by metis
   then show ?thesis using j by (auto simp: c nth_append)
 qed
 show "box_effect s {} u" using old c(1) e lt unfolding box_effect_def
   by (simp only: empty_iff if_False, blast intro: order_trans)
 show "fresh_result P s u v" using fresh_sub[OF a] r unfolding fresh_result_def by blast
qed

lemma box_result_alloc:
 assumes law: "exclusive_shape P" and e: "box_effect s F t" and r: "fresh_result P s t v"
 defines "u \<equiv> t\<lparr>heap_cells := heap_cells t @ [BoxValue v]\<rparr>"
 shows "box_effect s F u" "fresh_result (unique_box P) s u (VBox (length (heap_cells t)))"
proof -
 let ?h = "length (heap_cells t)"
 have le: "length (heap_cells s) \<le> ?h" using e unfolding box_effect_def by simp
 have eq: "at_nat (heap_cells u) j = at_nat (heap_cells t) j"
    if "j < length (heap_cells s)" for j using less_le_trans[OF that le] by (simp add: u_def nth_append)
 have su: "stack_slots u = stack_slots t" "length (heap_cells s) \<le> length (heap_cells u)" using le by (simp_all add: u_def)
 show "box_effect s F u" using e eq su unfolding box_effect_def by metis
 obtain H where a: "P t H v" and f: "H \<subseteq> fresh_heap s" using r unfolding fresh_result_def by blast
 have b: "P u H v" by (rule appended_frame[OF law a]) (simp add: u_def appended_def)
 have no: "heap_root ?h \<notin> H" using box_facts(2)[OF law a] by (auto simp: roots_in_def)
 have fresh: "insert (heap_root ?h) H \<subseteq> fresh_heap s" using le f by (simp add: fresh_heap_def)
 have cell: "at_nat (heap_cells u) ?h = Some (BoxValue v)" by (simp add: u_def)
 show "fresh_result (unique_box P) s u (VBox ?h)" unfolding fresh_result_def unique_box_def
   using b no cell fresh by blast
qed

text \<open>p is the state just before the child call. The caller can first
move cells in F. A cleanup after the child returns must clear exactly F
and restore the caller's stack prefix. Fresh outputs survive that cleanup.\<close>

lemma box_result_exit:
 assumes law: "exclusive_shape P" and old: "roots_in s F"
    and len: "length (heap_cells p) = length (heap_cells s)"
    and same: "\<And>i. heap_root i \<notin> F \<Longrightarrow> at_nat (heap_cells p) i = at_nat (heap_cells s) i"
    and eff: "box_effect p {} u" and r: "fresh_result P p u v"
    and cl: "cleared u F t" and stack: "stack_slots t = stack_slots s @ replicate m StackDead"
    and n: "length (heap_cells t) = length (heap_cells u)"
 shows "fresh_result P s t v \<and> box_effect s F t"
proof -
 have eq: "at_nat (heap_cells t) i =
   (if heap_root i \<in> F then Some HeapDead else at_nat (heap_cells s) i)"
   if i: "i < length (heap_cells s)" for i
 proof -
   have k: "at_nat (heap_cells u) i = at_nat (heap_cells p) i"
     using eff i len unfolding box_effect_def by auto
   show ?thesis
    by (cases "heap_root i \<in> F"; simp add: cl[unfolded cleared_def,rule_format] k same del: at_nat.simps)
 qed
 obtain H where a: "P u H v" and f: "H \<subseteq> fresh_heap p" using r unfolding fresh_result_def by blast
 have fs: "H \<subseteq> fresh_heap s" using f len by (simp add: fresh_heap_def)
 have b: "P t H v" by (rule box_facts(3)[OF law a])
    (use roots_apart[OF old fs] cl in \<open>unfold cleared_def, fastforce\<close>)
 have e: "box_effect s F t" using stack eq n eff len unfolding box_effect_def by metis
 show ?thesis unfolding fresh_result_def using b fs e by blast
qed
end
