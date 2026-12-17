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
  by (simp add: eval_expr_def timeout_evaluator_def emit_def)

lemma cloned_rc_shares:
  assumes "at_nat (heap_cells s) h = Some (Alive v)"
  shows "run_action (clone_val 1 (VRc h)) s = (ResVal (VRc h),s\<lparr>rc_extra := h # rc_extra s\<rparr>)"
  by (simp add: retain_rc_def assms del: at_nat.simps)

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
     (ResVal (VRc 1), empty_memory\<lparr>heap_cells := [Alive (VInt U32 3), Alive (VTuple [VBox 0])], rc_extra := [1]\<rparr>)"
  by eval

section \<open>Storage permissions and projections\<close>

lemma moved_slot_permissions:
  "let s = empty_memory\<lparr>stack_slots := [Moved, Dead]\<rparr> in
     allocated s (StackSlot 0) \<and> live s (StackSlot 0) \<and>
     \<not> readable s (Place (StackSlot 0) []) \<and> writable s (Place (StackSlot 0) []) \<and>
     \<not> writable s (Place (StackSlot 0) [TupleIdx 0]) \<and>
     allocated s (StackSlot 1) \<and> \<not> live s (StackSlot 1) \<and>
     \<not> writable s (Place (StackSlot 1) []) \<and> \<not> allocated s (StackSlot 2) \<and>
     replace_root s (StackSlot 2) VUnit = None" by eval

lemma heap_access_permissions:
  "let a = HeapCell 0; p = Place a []; s = empty_memory\<lparr>heap_cells := [Alive (VTuple [VHole,VUnit])]\<rparr>
   in allocated s a \<and> live s a \<and> writable s p \<and> \<not> readable s p \<and>
      \<not> readable s (subplace p (TupleIdx 0)) \<and> writable s (subplace p (TupleIdx 0)) \<and>
      readable s (subplace p (TupleIdx 1)) \<and> \<not> writable s (subplace p (TupleIdx 2)) \<and>
      run_action (write_place (subplace p (TupleIdx 2)) VUnit) s = (ResStuck,s) \<and>
      run_action (write_place (Place (HeapCell 1) []) VUnit) s = (ResStuck,s)" by eval

end
