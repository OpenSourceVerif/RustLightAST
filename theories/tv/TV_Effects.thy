theory TV_Effects
  imports TV_Interface TV_Composition
begin

section \<open>Closing a borrow and rejoining the caller's frame\<close>

text \<open>Reusing a suspended owner requires either agreement on its entire
  original interpretation, or a new interpretation after a write. Mere
  existence of a shared reference grants no permission to write.\<close>

lemma resume_owner:
  assumes wf: "wf_rel R" "stable_resources A" and prior: "located R A s p W v x"
    and frame: "preserved (loan m p W) s t"
  shows "located R A t p W v x" "resource_ok t (rooted p W)"
proof -
  have facts: "observes t p = observes s p" "agrees_on (dependencies W) s t"
    "mem_extends s t" using frame by (auto simp: preserved_def)
  show out: "located R A t p W v x"
    using prior by (auto simp: located_def facts intro: represented_frame[OF wf _ facts(2,3)])
  show "resource_ok t (rooted p W)" by (rule located_ok[OF out])
qed

lemma rejoin_caller:
  assumes payload: "located R A t p W v x" and frame: "resource_ok s Z" "preserved Z s t"
    and compat: "compatible (rooted p W) Z"
  shows "resource_ok t (join_resources (rooted p W) Z)"
    "resource_ok t (join_resources (loan m p W) Z)"
  using resource_frame[OF frame(1) frame(2)[unfolded preserved_def, THEN conjunct2]]
  by (auto intro: resource_join located_ok[OF payload] loan_ok[OF payload]
      compat loan_compatible[OF compat])

lemma cleanup_keeps_resource:
  assumes wf: "wf_rel R" "stable_resources A" and r: "represented R A s W v x"
    and own: "scope_within U ids s" "ownership_closed U s"
    and stack: "\<And>i fs. Place (StackSlot i) fs \<in> dependencies W \<Longrightarrow> i \<notin> set ids"
    and heap: "\<And>h fs. Place (HeapCell h) fs \<in> dependencies W \<Longrightarrow> h \<notin> U"
  shows "represented R A (cleanup_scope ids s) W v x"
proof -
  have a: "with_resources R A W s (dependencies W) v x" using r by (simp add: with_resources_def)
  from cleanup_preserves_rep[OF wf_with_resources[OF wf] a own stack heap]
    show ?thesis by (simp add: with_resources_def)
qed

lemma return_resources:
  assumes call: "runs (\<lambda>k. eval_call k ge name xs) s v t"
    and rep: "represented R A t W v x"
  shows "no_new_stack_dependency s (dependencies W)"
  using call rep unfolding represented_def resource_ok_def by (blast dest: runsE intro: call_dependencies)

section \<open>Release of a retained handle and release of a moved-out Box\<close>

lemma release_shared:
  assumes cell: "at_nat (heap_cells s) h = Some (RcValue (Suc (Suc n)) w)"
    and wf: "wf_rel R" "stable_resources A" and rep: "represented R A s W v x"
  defines "t \<equiv> drop_value (VRc h) s"
  shows "Suc (strong_count t h) = strong_count s h" "represented R A t W v x"
proof -
  show "Suc (strong_count t h) = strong_count s h" unfolding t_def by (rule drop_rc_decrements[OF cell])
  have lt: "h < length (heap_cells s)" and nth: "heap_cells s ! h = RcValue (Suc (Suc n)) w"
    using cell by (auto split: if_splits)
  have eq: "root_value t a = root_value s a" for a
    by (cases a) (auto simp: t_def drop_rc_shared[OF cell] nth_list_update lt nth split: if_splits)
  have cnt: "(strong_count t j = 0) = (strong_count s j = 0)" for j
    by (cases "j = h") (auto simp: t_def drop_rc_shared[OF cell] strong_count_def nth_list_update lt nth split: if_splits)
  show "represented R A t W v x"
    apply (rule represented_frame[OF wf rep])
     apply (unfold agrees_on_def, intro ballI)
     subgoal for p by (cases p; case_tac x1) (auto simp: cnt intro: observes_root_cong eq)
    by (simp add: t_def mem_extends_def)
qed

theorem take_box:
  assumes wf: "wf_rel R" "stable_resources A"
    and r: "represented (rel_box R) (box_access R A) s U (VBox h) x"
  obtains t W v where "U = rooted (heap_root h) W"
    "execute (do { y \<leftarrow> move_place (heap_root h); discard (VBox h); pure_v y }) s = (ResVal v,t)"
    "at_nat (heap_cells t) h = Some HeapDead" "represented R A t W v x"
proof -
  obtain W v where root: "U = rooted (heap_root h) W" and mode: "\<not> shared_root s (heap_root h)"
    and a: "located R A s (heap_root h) W v x"
    using r by (auto simp: represented_def box_access_def)
  obtain u where mv: "execute (move_place (heap_root h)) s = (ResVal v,u)"
    and out: "represented R A u W v x" by (rule move_located[OF wf a mode]) assumption+
  have cell: "at_nat (heap_cells s) h = Some (BoxValue v)" and intact: "intact v"
    using a mode by (auto simp: located_def observes_heap_root strong_count_def simp del: at_nat.simps)
  have moved: "at_nat (heap_cells u) h = Some BoxMoved"
    using mv move_heap_root[OF cell intact] cell by (auto split: if_splits)
  let ?t = "drop_value (VBox h) u"
  have closed: "ownership_closed {h} u"
    by (simp add: ownership_closed_def moved owns_within_def del: at_nat.simps)
  have keep: "agrees_on (dependencies W) u ?t"
    apply (rule drop_agrees[OF _ closed])
     apply (simp add: owns_within_def)
    using a by (auto simp: located_def separated_def)
  show thesis by (rule that[OF root _ last_owner_frees(2)[OF moved] represented_frame[OF wf out keep _]])
    (simp_all add: bind_v_def mv discard_def pure_v_def emit_def mem_extends_def)
qed


section \<open>One checked polymorphic body, independent of its payload layout\<close>

abbreviation id_block where "id_block name i ty \<equiv>
  Body [] (Some (Expr (EVar (Local name i)) (Some ty)))"

abbreviation transferred_arg where
  "transferred_arg g ty x s \<equiv> s\<lparr>stack_slots := stack_slots s @
    (if copies_value g ty x then [StackValue x,StackValue x] else [StackMoved,StackMoved])\<rparr>"

lemma transfer_param:
  assumes ok: "intact x"
  shows "execute (transfer g ty (arg_place s)) (parameter_memory g ty x s) =
     (ResVal x, transferred_arg g ty x s)"
  using ok by (cases ty; simp add: parameter_memory_def read_or_move_def move_place_def
    read_place_def bind_v_def emit_def pure_v_def nth_append list_update_append split: if_splits)

theorem typed_identity:
  assumes prepared: "prepare_call ge path ts = Some (g,m,theta,[(PVar mode (Local name i),ty)],
      id_block name i ty)"
    and wf: "wf_rel R" "stable_resources A" and r: "represented R A s W x a"
    and cp: "copies_value g ty x \<Longrightarrow> owners x = []"
  shows "tv_instance_at ge path ts [x] s
    (\<lambda>v t. v = x \<and> quiet s t \<and> represented R A t W v a)"
proof -
  let ?t = "transferred_arg g ty x s"
  let ?u = "cleanup_from (length (stack_slots (parameter_memory g ty x s))) ?t"
  let ?v = "cleanup_from (length (stack_slots s)) ?u"
  have ok: "intact x" using wf(1) r by (auto simp: represented_def intro: wf_intact)
  have block: "?u = ?t"
    by (cases "copies_value g ty x"; simp add: cleanup_from_def retire_from_def parameter_memory_def)
  have result: "?v = s\<lparr>stack_slots := stack_slots s @ [StackDead,StackDead]\<rparr>"
    by (cases "copies_value g ty x"; simp add: block cleanup_from_def retire_from_def
       parameter_memory_def cp numeral_eq_Suc)
  have q: "quiet s ?v" unfolding result quiet_def
    by (simp, rule exI[of _ "Suc (Suc 0)"], simp)
  have preserve: "represented R A ?v W x a"
    by (rule represented_frame[OF wf r _ quiet_extends[OF q]], rule quiet_agrees[OF q])
       (use r in \<open>simp add: represented_def resource_ok_def\<close>)
  show ?thesis
    apply (rule instance_bodyI[OF prepared], unfold run_body_def)
    apply (rule reaches_catch, rule reaches_bind, rule reaches_from_run, rule var_parameter[OF ok])
    apply (simp only: Let_def enter_block.simps list.map concat.simps if_True simp_thms)
    apply (rule tv_block_nil, rule tv_var_transfer[where p="arg_place s"])
     apply simp
    apply (rule reaches_const[OF transfer_param[OF ok]])
    by (intro conjI, rule refl, rule q, rule preserve)
qed

end
