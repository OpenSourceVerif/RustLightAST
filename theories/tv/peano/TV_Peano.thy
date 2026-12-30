theory TV_Peano
  imports TV_Data TV_Operations TV_Resources
begin

text \<open>One fixed Peano layout. The call predicate checks the Rust object
  without choosing an abstract number. No numeric bound or fixed fuel.\<close>
locale peano_layout =
  fixes adt :: path_id and z suc :: sym_id
  assumes different: "z \<noteq> suc"
begin

inductive legal_nat :: "memory \<Rightarrow> rval \<Rightarrow> bool" where
  zero: "legal_nat s (VCtor adt z [])"
| step: "strong_count s h = 0 \<Longrightarrow> observes s (heap_root h) = ResVal w \<Longrightarrow> legal_nat s w \<Longrightarrow>
    legal_nat s (VCtor adt suc [VBox h])"

primrec pn :: "nat \<Rightarrow> shape" where
  "pn 0 = ctor_shape adt z []"
| "pn (Suc n) = ctor_shape adt suc [boxed (pn n)]"

definition rep where "rep s F v n \<longleftrightarrow> pn n s F v"
lemma pn_wf: "wf (pn n)"
  by (induction n) (simp_all add: wf_ctor wf_box)
lemma rep_wf: "wf_rel rep"
  by (simp add: wf_rel_shapes rep_def[abs_def] pn_wf)
lemma pn_common: "common (pn n) (pn m) \<Longrightarrow> n = m"
proof (induction n arbitrary: m)
  case 0
  then show ?case by (cases m; auto dest!: common_ctor common_head common_box)
next
  case (Suc n)
  then show ?case by (cases m; auto dest!: common_ctor common_head common_box)
qed
lemma rep_unique: "unique_rel rep"
  unfolding unique_rel_def rep_def by (metis common_def pn_common)

lemma rep_zero_iff: "rep s F v 0 \<longleftrightarrow> v = VCtor adt z [] \<and> F = {}"
  by (auto simp: rep_def ctor_shape_def)
lemma rep_suc_iff:
  "rep s F v (Suc n) \<longleftrightarrow> (\<exists>b. v = VCtor adt suc [b] \<and> rel_box rep s F b n)"
  by (auto simp: rep_def ctor_shape_def boxed_iff box_iff)

lemma rep_step:
  "rep s F v (Suc n) \<longleftrightarrow> (\<exists>h x G. v = VCtor adt suc [VBox h] \<and>
      F = insert (heap_root h) G \<and> at_nat (heap_cells s) h = Some (BoxValue x) \<and> rep s G x n)"
  unfolding rep_suc_iff box_iff
  by (auto simp: observes_heap_root strong_count_def simp del: at_nat.simps
      intro: wf_intact[OF rep_wf]; blast intro: wf_intact[OF rep_wf])

lemma legal_iff: "legal_nat s v \<longleftrightarrow> (\<exists>n F. rep s F v n)"
proof
  assume "legal_nat s v"
  then show "\<exists>n F. rep s F v n"
  proof (induction rule: legal_nat.induct)
    case (zero s)
    show ?case by (intro exI[of _ 0]) (simp add: rep_zero_iff)
  next
    case (step s h w)
    then obtain n F where r: "rep s F w n" by blast
    show ?case by (rule exI[of _ "Suc n"]) (use r step.hyps in \<open>auto simp: rep_suc_iff box_iff\<close>)
  qed
next
  assume "\<exists>n F. rep s F v n"
  then obtain n F where "rep s F v n" by blast
  then show "legal_nat s v" by (induction n arbitrary: F v)
    (auto simp: rep_zero_iff rep_suc_iff box_iff intro: legal_nat.intros)
qed

lemma rep_exact:
  "rep s F v n \<Longrightarrow> rep s G v m \<Longrightarrow> n = m \<and> F = G"
  apply (induction n arbitrary: F G v m; case_tac m)
  apply (auto simp: rep_zero_iff rep_step)
  by metis+

lemma rep_frame:
  assumes r: "rep s F v n"
    and keep: "\<And>h. heap_root h \<in> F \<Longrightarrow> at_nat (heap_cells t) h = at_nat (heap_cells s) h"
  shows "rep t F v n"
  using r keep
  apply (induction n arbitrary: F v)
  by (auto simp: rep_zero_iff rep_step simp del: at_nat.simps) blast

lemma member_rank:
  assumes "rep s F v n" "p \<in> F"
  shows "\<exists>h x G m. p = heap_root h \<and> at_nat (heap_cells s) h = Some (BoxValue x) \<and>
      rep s G x m \<and> m < n"
  using assms
proof (induction n arbitrary: F v)
  case 0 then show ?case by (simp add: rep_zero_iff)
next
  case (Suc n)
  from Suc.prems(1) obtain h x G where f: "F = insert (heap_root h) G"
    "at_nat (heap_cells s) h = Some (BoxValue x)" "rep s G x n"
    unfolding rep_step by blast
  then show ?case using Suc.prems(2) Suc.IH[OF f(3)]
    by (blast intro: less_SucI)
qed

lemma no_cycle:
  assumes "rep s G x n" "at_nat (heap_cells s) h = Some (BoxValue x)"
  shows "heap_root h \<notin> G"
proof
  assume dep: "heap_root h \<in> G"
  then obtain y H m where "at_nat (heap_cells s) h = Some (BoxValue y)" "rep s H y m" "m < n"
    using member_rank[OF assms(1) dep] by auto
  with assms show False by (auto dest: rep_exact)
qed

lemma chain_length:
  assumes r: "rep s F v n"
  shows "card F = n"
  using r
  apply (induction n arbitrary: F v)
  by (auto simp: rep_zero_iff rep_step simp del: at_nat.simps) (metis no_cycle wf_rel_facts[OF rep_wf] card_insert_disjoint)

lemma depth_bound:
  assumes r: "rep s F v n"
  shows "n \<le> length (heap_cells s)"
proof -
  have "F \<subseteq> (\<lambda>h. heap_root h) ` {..<length (heap_cells s)}"
    by (rule subsetI, drule member_rank[OF r]) (auto split: if_splits)
  then have "card F \<le> card ((\<lambda>h. heap_root h) ` {..<length (heap_cells s)})"
    by (rule card_mono[rotated]) simp
  then show ?thesis by (simp add: chain_length[OF r] card_image inj_on_def)
qed


section \<open>Dropping the old chain and building a fresh one\<close>

lemma release_exact:
  assumes r: "rep s F v n" and fuel: "n \<le> k"
  shows "at_nat (heap_cells (release k v s)) j =
    (if heap_root j \<in> F then Some HeapDead else at_nat (heap_cells s) j)"
  using r fuel
proof (induction n arbitrary: s F v k)
  case 0 then show ?case by (cases k) (simp_all add: rep_zero_iff)
next
  case (Suc n)
  obtain k' where k: "k = Suc k'" "n \<le> k'" using Suc.prems(2) by (cases k) auto
  obtain h x G where v: "v = VCtor adt suc [VBox h]" and F: "F = insert (heap_root h) G"
    and cell: "at_nat (heap_cells s) h = Some (BoxValue x)" and sub: "rep s G x n"
    using Suc.prems(1) unfolding rep_step by blast
  have len: "h < length (heap_cells s)" using cell by (auto split: if_splits)
  have rest: "rep (free_cell h s) G x n"
    by (rule rep_frame[OF sub]) (use no_cycle[OF sub cell] in
        \<open>auto simp: kill_lookup simp del: at_nat.simps\<close>)
  have go: "release k v s = release k' x (free_cell h s)"
    by (simp add: k v release_one_def strong_count_def cell del: at_nat.simps)
  show ?case by (simp only: go Suc.IH[OF rest k(2)] F kill_lookup)
    (auto simp: len simp del: at_nat.simps)
qed

theorem drop_exact:
  "rep s F v n \<Longrightarrow> at_nat (heap_cells (drop_value v s)) j =
    (if heap_root j \<in> F then Some HeapDead else at_nat (heap_cells s) j)"
  unfolding drop_value_def by (metis release_exact depth_bound le_SucI)

lemma add_successor:
  assumes r: "rep s F v n"
  shows "rep (s\<lparr>heap_cells := heap_cells s @ [BoxValue v]\<rparr>)
    (insert (heap_root (length (heap_cells s))) F)
    (VCtor adt suc [VBox (length (heap_cells s))]) (Suc n)"
  using box_new_footprint(1)[OF rep_wf r] by (simp add: rep_suc_iff)

lemma all_inputs: "\<exists>s F v. rep s F v n"
  by (induction n) (auto simp: rep_zero_iff intro: add_successor)

lemma clone_exact:
  assumes "rep s F v n"
  shows "\<exists>w t G cells. exec (\<lambda>k. clone_val k v) s w t \<and> rep t G w n \<and>
    G \<subseteq> fresh_heap s \<and> stack_slots t = stack_slots s \<and>
    heap_cells t = heap_cells s @ cells \<and> length cells = n"
  using assms
proof (induction n arbitrary: s F v)
  case 0
  have run: "exec (\<lambda>k. clone_val k v) s v s"
    by (rule exec_shift) (use 0 in \<open>simp add: rep_zero_iff pure_v_def emit_def bind_v_def\<close>)
  show ?case by (intro exI[of _ v] exI[of _ s] exI[of _ F] exI[of _ "[]"])
    (use 0 run in \<open>simp add: rep_zero_iff\<close>)
next
  case (Suc n)
  obtain h x I where v: "v = VCtor adt suc [VBox h]"
    and cell: "at_nat (heap_cells s) h = Some (BoxValue x)" and sub: "rep s I x n"
    using Suc.prems unfolding rep_step by blast
  obtain w t G cells where run: "exec (\<lambda>k. clone_val k x) s w t" and out: "rep t G w n"
    and facts: "G \<subseteq> fresh_heap s" "stack_slots t = stack_slots s"
      "heap_cells t = heap_cells s @ cells" "length cells = n"
    using Suc.IH[OF sub] by blast
  let ?j = "length (heap_cells t)"
  let ?u = "t\<lparr>heap_cells := heap_cells t @ [BoxValue w]\<rparr>"
  have read: "exec (\<lambda>_. read_place (heap_root h)) s x s"
    by (simp only: exec_const read_heap_root[OF cell wf_intact[OF rep_wf sub]])
  have alloc: "exec (\<lambda>_. alloc_heap (BoxValue w)) t ?j ?u" by (simp add: alloc_heap_def)
  have box: "exec (\<lambda>k. clone_val k (VBox h)) s (VBox ?j) ?u"
    apply (rule exec_shift) unfolding clone_val.simps rval.case
    by (rule exec_bind[OF read], rule exec_bind[OF run], rule exec_bind[OF alloc], rule exec_pure)
  have args: "exec (\<lambda>k. list_v (clone_val k) [VBox h]) s [VBox ?j] ?u"
    by (rule exec_list_cons[where f=clone_val and x="VBox h", OF box])
       (simp add: pure_v_def emit_def)
  have rv: "exec (\<lambda>k. clone_val k v) s (VCtor adt suc [VBox ?j]) ?u"
    apply (rule exec_shift) unfolding v clone_val.simps rval.case
    by (rule exec_bind, rule args, rule exec_pure)
  show ?case
    apply (rule exI, rule exI, rule exI, rule exI[of _ "cells @ [BoxValue w]"])
    apply (rule conjI, rule rv, rule conjI, rule add_successor[OF out])
    using facts by (auto simp: fresh_heap_def)
qed

lemma rep_clone: "clone_rel rep fresh_clone"
  unfolding clone_rel_def fresh_clone_def using clone_exact by blast

end
end
