theory RL_Memory_Test
  imports RL_Semantics
begin

lemma second_move_is_stuck:
  "fst (execute (do { p \<leftarrow> alloc_slot (StackValue (VBox 0)); x \<leftarrow> move_place p; read_place p }) empty_memory)
     = ResStuck" by eval

lemma write_reinitializes:
  "fst (execute (do { p \<leftarrow> alloc_slot (StackValue (VInt U8 1)); x \<leftarrow> move_place p;
     write_place p (VInt U8 2); read_place p }) empty_memory) = ResVal (VInt U8 2)" by eval

lemma zero_fuel:
  "execute (eval_expr 0 ge fr e) s = (ResTimeout,s)"
  by (simp add: eval_expr_def timeout_evaluator_def emit_def)

lemma cloned_rc_shares:
  assumes "at_nat (heap_cells s) h = Some (RcValue (Suc n) v)"
  shows "execute (clone_val 1 (VRc h)) s =
    (ResVal (VRc h),s\<lparr>heap_cells := (heap_cells s)[h := RcValue (Suc (Suc n)) v]\<rparr>)"
  by (simp add: retain_rc_def assms del: at_nat.simps)

definition partially_move_pair :: "place action" where
  "partially_move_pair = do {
     i \<leftarrow> alloc_heap (BoxValue (VInt U32 3));
     p \<leftarrow> alloc_slot (StackValue (VTuple [VBox i, VInt U32 7]));
     move_place (subplace p (TupleIdx 0));
     pure_v p }"

lemma partial_move_field_stuck:
  "fst (execute (do { p \<leftarrow> partially_move_pair; read_place (subplace p (TupleIdx 0)) })
     empty_memory) = ResStuck" by eval

lemma partial_move_sibling_readable:
  "fst (execute (do { p \<leftarrow> partially_move_pair; read_place (subplace p (TupleIdx 1)) })
     empty_memory) = ResVal (VInt U32 7)" by eval

lemma partial_move_whole_stuck:
  "fst (execute (do { p \<leftarrow> partially_move_pair; read_place p })
     empty_memory) = ResStuck" by eval

lemma partial_move_rewrite_restores_intact:
  "fst (execute (do { p \<leftarrow> partially_move_pair; i \<leftarrow> alloc_heap (BoxValue (VInt U32 9));
     write_place (subplace p (TupleIdx 0)) (VBox i); read_place p })
     empty_memory) = ResVal (VTuple [VBox 1, VInt U32 7])" by eval

lemma cloned_box_allocates:
  "execute (do { i \<leftarrow> alloc_heap (BoxValue (VInt U32 3)); clone_val 2 (VBox i) }) empty_memory =
     (ResVal (VBox 1), empty_memory\<lparr>heap_cells := [BoxValue (VInt U32 3), BoxValue (VInt U32 3)]\<rparr>)"
  by eval

lemma cloned_nested_rc_shares_heap:
  "execute (do { i \<leftarrow> alloc_heap (BoxValue (VInt U32 3)); j \<leftarrow> alloc_heap (RcValue 1 (VTuple [VBox i]));
     clone_val 3 (VRc j) }) empty_memory =
     (ResVal (VRc 1), empty_memory\<lparr>heap_cells := [BoxValue (VInt U32 3), RcValue 2 (VTuple [VBox 0])]\<rparr>)"
  by eval

section \<open>Storage permissions and projections\<close>

lemma moved_slot_permissions:
  "let s = empty_memory\<lparr>stack_slots := [StackMoved, StackDead]\<rparr> in
     allocated s (StackSlot 0) \<and> live s (StackSlot 0) \<and>
     \<not> readable s (Place (StackSlot 0) []) \<and> writable s (Place (StackSlot 0) []) \<and>
     \<not> writable s (Place (StackSlot 0) [TupleIdx 0]) \<and>
     allocated s (StackSlot 1) \<and> \<not> live s (StackSlot 1) \<and>
     \<not> writable s (Place (StackSlot 1) []) \<and> \<not> allocated s (StackSlot 2) \<and>
     replace_root s (StackSlot 2) VUnit = None" by eval

lemma heap_access_permissions:
  "let a = HeapCell 0; p = Place a []; s = empty_memory\<lparr>heap_cells := [BoxValue (VTuple [VHole,VUnit])]\<rparr>
   in allocated s a \<and> live s a \<and> writable s p \<and> \<not> readable s p \<and>
      \<not> readable s (subplace p (TupleIdx 0)) \<and> writable s (subplace p (TupleIdx 0)) \<and>
      readable s (subplace p (TupleIdx 1)) \<and> \<not> writable s (subplace p (TupleIdx 2)) \<and>
      execute (write_place (subplace p (TupleIdx 2)) VUnit) s = (ResStuck,s) \<and>
      execute (write_place (Place (HeapCell 1) []) VUnit) s = (ResStuck,s)" by eval

lemma rc_access_permissions:
  "let s = empty_memory\<lparr>heap_cells := [BoxValue VUnit, RcValue 1 (VTuple [VBox 0])]\<rparr>;
       p = Place (HeapCell 1) [TupleIdx 0]
   in execute (read_place p) s = (ResVal (VBox 0),s) \<and>
      execute (assign_place p VUnit) s = (ResStuck,s) \<and>
      execute (move_place p) s = (ResStuck,s) \<and>
      execute (retain_rc 0) s = (ResStuck,s) \<and>
      drop_value (VBox 1) s = s \<and> drop_value (VRc 0) s = s" by eval

lemma box_reinitialization:
  "let s = empty_memory\<lparr>heap_cells := [BoxValue VUnit]\<rparr>;
       t = empty_memory\<lparr>heap_cells := [BoxMoved]\<rparr>; p = Place (HeapCell 0) []
   in execute (move_place p) s = (ResVal VUnit,t) \<and> execute (read_place p) t = (ResStuck,t) \<and>
      execute (write_place p VUnit) t = (ResVal (),s) \<and>
      heap_cells (drop_value (VBox 0) t) = [HeapDead]" by eval

lemma zero_count_invalid:
  "let s = empty_memory\<lparr>heap_cells := [RcValue 0 VUnit]\<rparr>
   in \<not> live s (HeapCell 0) \<and> execute (retain_rc 0) s = (ResStuck,s) \<and>
      execute (write_place (Place (HeapCell 0) []) VUnit) s = (ResStuck,s)" by eval

end
