theory TV_Moved_Let
imports "RustLight_TV_Automation.TV_Resource_Entry"
begin

section \<open>Materializing a non-Copy result before binding a local\<close>

lemma already_dead:
  "(\<And>i. i \<in> set ids \<Longrightarrow> at_nat (stack_slots s) i = Some StackDead) \<Longrightarrow>
    fold cleanup_slot ids s = s"
  by (induction ids) (auto simp: cleanup_slot_def simp del: at_nat.simps)

lemma end_moved_temp:
  assumes st: "stack_slots t = stack_slots s @ replicate k StackDead"
  shows "end_let False (length (stack_slots s)) 1
    (t\<lparr>stack_slots := stack_slots t @ [StackMoved, StackValue v]\<rparr>) =
    t\<lparr>stack_slots := stack_slots t @ [StackDead, StackValue v]\<rparr>"
proof -
  let ?n = "length (stack_slots t)"
  let ?u = "t\<lparr>stack_slots := stack_slots t @ [StackDead, StackValue v]\<rparr>"
  have lt: "length (stack_slots s) \<le> ?n" by (simp add: st)
  have slots: "at_nat (stack_slots ?u) i = Some StackDead"
    if "i \<in> set (rev [length (stack_slots s)..<?n])" for i
    using that by (auto simp: st nth_append)
  have retire: "cleanup_slot ?n (t\<lparr>stack_slots := stack_slots t @ [StackMoved, StackValue v]\<rparr>) = ?u"
    by (simp add: cleanup_slot_def retire_slot_def list_update_append)
  show ?thesis
    unfolding end_let_def let_temps_def cleanup_scope_def
    by (simp add: Let_def lt retire, rule already_dead, rule slots, assumption)
qed

abbreviation local_result where
 "local_result t v \<equiv> t\<lparr>stack_slots := stack_slots t @ [StackDead, StackValue v]\<rparr>"
abbreviation local_frame where
 "local_frame fr uid t \<equiv> enter_scope fr [(uid, Place (StackSlot (Suc (length (stack_slots t)))) [])]"

lemma tv_let_moved_result:
 assumes mat: "materializes node" and ext: "\<not> extends_borrow (Expr node (Some ty))"
    and mv: "moves_by_type ge ty"
    and rhs: "tv_expr_at ge fr (Expr node (Some ty)) s P"
    and live: "\<And>v t. P v t \<Longrightarrow> intact v"
    and retired: "\<And>v t. P v t \<Longrightarrow> \<exists>k. stack_slots t = stack_slots s @ replicate k StackDead"
    and post: "\<And>v t. P v t \<Longrightarrow> Q (local_frame fr uid t) (local_result t v)"
 shows "tv_stmt_at ge fr (SLet (PVar mode (Local name uid)) ann (Some (Expr node (Some ty)))) s Q"
proof -
 show ?thesis
  apply (rule tv_stmt_let_var, rule typeof_expr.simps)
  apply (rule tv_place_rvalue[OF mat], rule reaches_weaken[OF rhs])
  subgoal for v t
  proof -
    assume p: "P v t"
    obtain k where st: "stack_slots t = stack_slots s @ replicate k StackDead" using retired[OF p] by blast
    show ?thesis using post[OF p]
      by (simp add: alloc_slot_def transfer_move[OF mv] reaches_constant_iff move_place_def read_place_def
         bind_v_def pure_v_def emit_def list_update_append live[OF p] ext end_moved_temp[OF st, unfolded One_nat_def])
  qed
  done
qed

lemma tv_let_moved_bind:
 assumes mat: "materializes node" and ext: "\<not> extends_borrow (Expr node (Some ty))"
  and mv: "moves_by_type ge ty"
  and rhs: "tv_expr_at ge fr (Expr node (Some ty)) s (\<lambda>v t. intact v \<and>
   (\<exists>k. stack_slots t = stack_slots s @ replicate k StackDead) \<and>
   Q (local_frame fr uid t) (local_result t v))"
 shows "tv_stmt_at ge fr (SLet (PVar mode (Local name uid)) ann (Some (Expr node (Some ty)))) s Q"
 by (rule tv_let_moved_result[OF mat ext mv rhs], blast+)
end
