theory RL_Memory_Test
  imports RL_Semantics
begin

lemma second_move_is_stuck:
  "fst (run_action (do { p \<leftarrow> alloc_slot (Alive (VBox 0)); x \<leftarrow> move_place p; read_place p }) empty_memory)
     = ResStuck" by eval

lemma write_reinitializes:
  "fst (run_action (do { p \<leftarrow> alloc_slot (Alive (VInt U8 1)); x \<leftarrow> move_place p;
     write_place p (VInt U8 2); read_place p }) empty_memory) = ResVal (VInt U8 2)" by eval

lemma zero_fuel:
  "run_action (eval_expr 0 ge fr e) s = (ResTimeout,s)"
  by (simp add: eval_expr_def emit_def)

lemma cloned_rc_shares:
  "run_action (clone_val 1 (VRc 7)) s = (ResVal (VRc 7),s)"
  by (simp add: pure_v_def emit_def)

definition partially_move_pair :: "place action" where
  "partially_move_pair = do {
     i \<leftarrow> alloc_heap (VInt U32 3);
     p \<leftarrow> alloc_slot (Alive (VTuple [VBox i, VInt U32 7]));
     move_place (subplace p (TupleIdx 0));
     pure_v p }"

lemma partial_move_field_stuck:
  "fst (run_action (do { p \<leftarrow> partially_move_pair; read_place (subplace p (TupleIdx 0)) })
     empty_memory) = ResStuck" by eval

lemma partial_move_sibling_readable:
  "fst (run_action (do { p \<leftarrow> partially_move_pair; read_place (subplace p (TupleIdx 1)) })
     empty_memory) = ResVal (VInt U32 7)" by eval

lemma partial_move_whole_stuck:
  "fst (run_action (do { p \<leftarrow> partially_move_pair; read_place p })
     empty_memory) = ResStuck" by eval

lemma partial_move_rewrite_restores_intact:
  "fst (run_action (do { p \<leftarrow> partially_move_pair; i \<leftarrow> alloc_heap (VInt U32 9);
     write_place (subplace p (TupleIdx 0)) (VBox i); read_place p })
     empty_memory) = ResVal (VTuple [VBox 1, VInt U32 7])" by eval

lemma cloned_box_allocates:
  "run_action (do { i \<leftarrow> alloc_heap (VInt U32 3); clone_val 2 (VBox i) }) empty_memory =
     (ResVal (VBox 1), empty_memory\<lparr>heap_cells := [Alive (VInt U32 3), Alive (VInt U32 3)]\<rparr>)"
  by eval

lemma cloned_nested_rc_shares_heap:
  "run_action (do { i \<leftarrow> alloc_heap (VInt U32 3); j \<leftarrow> alloc_heap (VTuple [VBox i]);
     clone_val 3 (VRc j) }) empty_memory =
     (ResVal (VRc 1), empty_memory\<lparr>heap_cells := [Alive (VInt U32 3), Alive (VTuple [VBox 0])]\<rparr>)"
  by eval

end
