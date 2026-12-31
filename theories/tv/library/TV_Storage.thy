theory TV_Storage
  imports TV_Library_Rules
begin

section \<open>Retained receiver graphs\<close>

lemma tv_retained_refl [tv_memory_rules]: "p4_retained s v s"
  by (simp add: p4_retained_def)

lemma tv_retained_reachable [tv_memory_rules]:
  assumes keep: "p4_retained s v t" and at: "p4_reachable s v a"
  shows "p4_reachable t v a"
  using at keep
proof induction
  case (root a)
  then show ?case by (blast intro: p4_reachable.root)
next
  case (child s v a w b)
  have "observes t (Place a []) = ResVal w"
    using child unfolding p4_retained_def by metis
  with child show ?case by (blast intro: p4_reachable.child)
qed

lemma tv_retained_trans [tv_memory_rules]:
  "p4_retained s v t \<Longrightarrow> p4_retained t v u \<Longrightarrow> p4_retained s v u"
proof -
  assume k: "p4_retained s v t" and l: "p4_retained t v u"
  have ext: "mem_extends s u" using k l unfolding p4_retained_def by (blast intro: mem_extends_trans)
  have reach: "\<And>a. p4_reachable s v a \<Longrightarrow> p4_reachable t v a" by (rule tv_retained_reachable[OF k])
  show ?thesis
    unfolding p4_retained_def
    apply (intro conjI ext allI impI)
    subgoal for a using k l reach[of a] unfolding p4_retained_def by metis
    subgoal for h using k l reach[of "HeapCell h"] unfolding p4_retained_def by blast
    done
qed

lemma tv_retained_rc [tv_memory_rules]:
  assumes k: "p4_retained s (VRc h) u" and h: "at_nat (heap_cells s) h = Some (RcValue (Suc n) w)"
    and intact: "intact w"
  shows "\<exists>m. at_nat (heap_cells u) h = Some (RcValue (Suc m) w)"
proof -
  have a: "p4_reachable s (VRc h) (HeapCell h)"
    by (rule p4_reachable.root) (simp add: p4_edges_def)
  have obs: "observes s (heap_root h) = ResVal w" using h intact by (simp add: observes_heap_root)
  have pos: "0 < strong_count s h" by (simp add: strong_count_def h del: at_nat.simps)
  have "observes u (heap_root h) = ResVal w" "0 < strong_count u h"
    using obs pos a k unfolding p4_retained_def by metis+
  then show ?thesis by (auto simp: observes_heap_root strong_count_def simp del: at_nat.simps)
qed

section \<open>Exclusive moves and counted aliases\<close>

lemma tv_unique_edge:
  "UniqueHeap h \<in> set (owners v) \<Longrightarrow> HeapCell h \<in> p4_edges v"
  by (auto simp: p4_edges_def intro!: image_eqI[where x="UniqueHeap h"])

lemma tv_moved_reachable [tv_ownership_rules]:
  assumes move: "p4_moved s v h"
    and readable: "\<And>i w. p4_moved s v i \<Longrightarrow> at_nat (heap_cells s) i = Some (BoxValue w) \<Longrightarrow> intact w"
  shows "p4_reachable s v (HeapCell h)"
  using move readable
proof induction
  case (root h)
  show ?case by (rule p4_reachable.root[OF tv_unique_edge[OF root.hyps]])
next
  case (child s v i w h)
  have ok: "intact w" by (rule child.prems[OF child.hyps(1) child.hyps(2)])
  have obs: "observes s (heap_root i) = ResVal w"
    using ok child.hyps(2) by (simp only: observes_heap_root) blast
  show ?case by (rule p4_reachable.child[OF child.IH[OF child.prems] obs tv_unique_edge[OF child.hyps(3)]])
qed

lemma tv_no_moved_loan [tv_ownership_rules]:
  "p4_scope ds vs s \<Longrightarrow> v \<in> set vs \<Longrightarrow> VRef m p \<in> set vs \<Longrightarrow>
    p4_moved s v h \<Longrightarrow> \<not> p4_reachable s (VRef m p) (HeapCell h)"
  unfolding p4_scope_def p4_separated_def by blast

lemma tv_alias_budget [tv_ownership_rules]:
  assumes ok: "p4_memory_ok vs s"
  shows "count_list (concat (map owners vs)) (SharedHeap h) \<le> strong_count s h"
  using ok[unfolded p4_memory_ok_def Let_def, THEN conjunct2, THEN spec[where x=h]]
  by simp

lemma tv_unique_budget [tv_ownership_rules]:
  assumes ok: "p4_memory_ok vs s"
  shows "count_list (concat (map owners vs)) (UniqueHeap h) \<le> 1"
proof (cases "UniqueHeap h \<in> set (concat (map owners vs))")
  case True
  then show ?thesis using ok[unfolded p4_memory_ok_def Let_def, THEN conjunct1, THEN spec[where x=h]]
    by (simp add: add.assoc; arith)
next
  case False then show ?thesis by (simp add: count_list_0_iff)
qed

section \<open>Resource effects observable by the caller\<close>

lemma tv_drop_list_shape [tv_memory_rules]:
  "length (heap_cells (fold drop_value vs s)) = length (heap_cells s)"
  by (induction vs arbitrary: s) simp_all

lemma tv_clean_extends [tv_memory_rules]:
  "p4_clean vs s v t \<Longrightarrow> mem_extends s t"
  unfolding p4_clean_def mem_extends_def
  by (elim conjE exE; drule_tac f=length in arg_cong; simp add: tv_drop_list_shape)

lemma tv_drop_list_outside [tv_ownership_rules]:
  "list_all (owns_within U) vs \<Longrightarrow> ownership_closed U s \<Longrightarrow> j \<notin> U \<Longrightarrow>
   at_nat (heap_cells (fold drop_value vs s)) j = at_nat (heap_cells s) j"
proof (induction vs arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons v vs)
  have v: "owns_within U v" and vs: "list_all (owns_within U) vs"
    using Cons.prems(1) by simp_all
  note keep = drop_frame[OF v Cons.prems(2,3)]
  from Cons.IH[OF vs keep[THEN conjunct1] Cons.prems(3)] keep
  show ?case by (simp only: fold_simps)
qed

lemma tv_clean_outside [tv_memory_rules]:
  assumes ok: "p4_clean vs s v t"
    and input: "list_all (owns_within U) vs" "ownership_closed U s" "j \<notin> U"
    and result: "owns_within V v" "ownership_closed V t" "j \<notin> V"
    and old: "j < length (heap_cells s)"
  shows "at_nat (heap_cells t) j = at_nat (heap_cells s) j"
proof -
  obtain n where h: "heap_cells (drop_value v t) = heap_cells (fold drop_value vs s) @ replicate n HeapDead"
    using ok unfolding p4_clean_def by blast
  have "at_nat (heap_cells (drop_value v t)) j = at_nat (heap_cells (fold drop_value vs s)) j"
    using old by (simp add: h tv_drop_list_shape nth_append; arith)
  then show ?thesis using tv_drop_list_outside[OF input] drop_frame[OF result] by metis
qed

lemma tv_clean_fresh_dead [tv_ownership_rules]:
  assumes ok: "p4_clean vs s v t" and new: "length (heap_cells s) \<le> i" "i < length (heap_cells t)"
    and outside: "owns_within V v" "ownership_closed V t" "i \<notin> V"
  shows "at_nat (heap_cells t) i = Some HeapDead"
proof -
  obtain n where h: "heap_cells (drop_value v t) = heap_cells (fold drop_value vs s) @ replicate n HeapDead"
    using ok unfolding p4_clean_def by blast
  have len: "length (heap_cells t) = length (heap_cells s) + n"
    using arg_cong[OF h, of length] by (simp add: tv_drop_list_shape)
  have "at_nat (heap_cells (drop_value v t)) i = Some HeapDead"
    using new len by (simp add: h tv_drop_list_shape nth_append)
  then show ?thesis using drop_frame[OF outside] by metis
qed

lemma tv_frame_outside [tv_memory_rules]:
  "p4_frame W s H t \<Longrightarrow> i < length (heap_cells s) \<Longrightarrow> heap_root i \<notin> owned W \<Longrightarrow>
    heap_cells t ! i = heap_cells s ! i"
  unfolding p4_frame_def by (meson less_le_trans)

lemma tv_frame_fresh_dead [tv_ownership_rules]:
  "p4_frame W s H t \<Longrightarrow> length (heap_cells s) \<le> i \<Longrightarrow> i < length (heap_cells t) \<Longrightarrow>
   heap_root i \<notin> H \<Longrightarrow> heap_cells t ! i = HeapDead"
  unfolding p4_frame_def by (auto simp: not_less)

end
