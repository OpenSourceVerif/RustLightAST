theory RL_Cleanup
  imports RL_Store
begin

section \<open>Resources held by an initialized value\<close>

datatype (plugins del: quickcheck_full_exhaustive quickcheck_narrowing) owner = UniqueHeap heap_id | SharedHeap heap_id

primrec owners :: "rval \<Rightarrow> owner list" where
  "owners VUnit = []" | "owners (VBool _) = []" | "owners (VInt _ _) = []"
| "owners (VBigInt _) = []"
| "owners (VStr _) = []" | "owners (VFunction _) = []"
| "owners (VInstance _ _) = []"
| "owners (VClosure _ fs) = concat (map snd (map (map_prod id owners) fs))"
| "owners (VTuple xs) = concat (map owners xs)"
| "owners (VCtor _ _ xs) = concat (map owners xs)"
| "owners (VStruct _ fs) = concat (map snd (map (map_prod id owners) fs))"
| "owners (VRef _ _) = []" | "owners VHole = []"
| "owners (VBox h) = [UniqueHeap h]" | "owners (VRc h) = [SharedHeap h]"

fun owner_id where
  "owner_id (UniqueHeap h) = h" | "owner_id (SharedHeap h) = h"

text \<open>Depth decreases only on a heap edge. Mark the cell dead before
  visiting children so each recursive path expands at most as many cells
  as there are heap indices. Siblings each have the full remaining depth.
  A moved-out Box still owns its allocation. No user drop code or Weak.\<close>

definition free_cell :: "heap_id \<Rightarrow> memory \<Rightarrow> memory" where
  "free_cell h s = s\<lparr>heap_cells := (heap_cells s)[h := HeapDead]\<rparr>"

fun release_handle :: "heap_cell \<Rightarrow> heap_cell" where
  "release_handle (RcValue (Suc (Suc n)) v) = RcValue (Suc n) v"
| "release_handle c = c"

definition dec_rc :: "heap_id \<Rightarrow> memory \<Rightarrow> memory" where
  "dec_rc h s = s\<lparr>heap_cells := (heap_cells s)[h := release_handle (heap_cells s ! h)]\<rparr>"

definition release_one ::
  "(rval \<Rightarrow> memory \<Rightarrow> memory) \<Rightarrow> owner \<Rightarrow> memory \<Rightarrow> memory" where
  "release_one descend owr s = (let h = owner_id owr in
    case root_value s (HeapCell h) of None \<Rightarrow> s | Some v \<Rightarrow>
      if owr = SharedHeap h then
        (case strong_count s h of 0 \<Rightarrow> s | Suc 0 \<Rightarrow> descend v (free_cell h s)
         | Suc (Suc _) \<Rightarrow> dec_rc h s)
      else if strong_count s h = 0 then descend v (free_cell h s) else s)"

primrec release :: "nat \<Rightarrow> rval \<Rightarrow> memory \<Rightarrow> memory" where
  "release 0 v s = s"
| "release (Suc k) v s = fold (release_one (release k)) (owners v) s"

definition drop_value :: "rval \<Rightarrow> memory \<Rightarrow> memory" where
  "drop_value v s = release (Suc (length (heap_cells s))) v s"

definition discard :: "rval \<Rightarrow> unit action" where
  "discard v = Action (\<lambda>s. (ResVal (),drop_value v s))"

text \<open>The RHS has already been evaluated. A move may have left the old
  destination empty. Peek also admits partially initialized aggregates.
  The primitive write used to implement a transfer does not drop its source.\<close>
definition assign_place :: "place \<Rightarrow> rval \<Rightarrow> unit action" where
  "assign_place p v = Action (\<lambda>s. if writable s p
    then run (do { old \<leftarrow> peek_place p; discard old; write_place p v }) s
    else (ResStuck,s))"

section \<open>Pending operands\<close>

text \<open>Before an aggregate or argument vector has been assembled, an
  evaluated operand is owned by the continuation. A panic in the suffix
  must release that operand before propagating. No ownership is assumed
  for ordinary monadic bind. Timeouts and stuck states remain diagnostic.\<close>

definition protect_operand :: "rval \<Rightarrow> 'a action \<Rightarrow> 'a action" where
  "protect_operand v a = Action (\<lambda>s. case run a s of
     (ResPanic,t) \<Rightarrow> (ResPanic,drop_value v t)
   | other \<Rightarrow> other)"

fun operands :: "('b \<Rightarrow> rval) \<Rightarrow> ('a \<Rightarrow> 'b action) \<Rightarrow> 'a list \<Rightarrow> 'b list action" where
  "operands value f [] = pure_v []"
| "operands value f (e#es) = do {
      v \<leftarrow> f e; vs \<leftarrow> protect_operand (value v) (operands value f es); pure_v (v#vs) }"

section \<open>Drop scopes\<close>

type_synonym drop_scope = "slot_id list"

fun drop_slot :: "stack_slot \<Rightarrow> memory \<Rightarrow> memory" where
  "drop_slot (StackValue v) s = drop_value v s"
| "drop_slot StackMoved s = s"
| "drop_slot StackDead s = s"

definition retire_slot :: "slot_id \<Rightarrow> memory \<Rightarrow> memory" where
  "retire_slot i s = s\<lparr>stack_slots := (stack_slots s)[i := StackDead]\<rparr>"

definition cleanup_slot :: "slot_id \<Rightarrow> memory \<Rightarrow> memory" where
  "cleanup_slot i s = (case at_nat (stack_slots s) i of None \<Rightarrow> s
    | Some StackDead \<Rightarrow> s | Some StackMoved \<Rightarrow> retire_slot i s
    | Some (StackValue v) \<Rightarrow> retire_slot i (drop_value v s))"

definition cleanup_scope :: "drop_scope \<Rightarrow> memory \<Rightarrow> memory" where
  "cleanup_scope ids s = fold cleanup_slot ids s"

text \<open>A lexical boundary owns the newly allocated suffix, including dead
  entries from narrower scopes. The bulk form is proved equivalent to
  cleanup_scope on the reverse index range in RL_Cleanup_Props.\<close>
definition cleanup_from :: "nat \<Rightarrow> memory \<Rightarrow> memory" where
  "cleanup_from n s = retire_from n (fold drop_slot (rev (drop n (stack_slots s))) s)"

text \<open>In an extending let, preserve the operand of a borrow, not the
  carrier of the resulting reference. Materialized operands precede their
  users in the fresh suffix. Walk backwards so a borrowed reference can
  in turn keep its own operand alive. A borrow into a temporary Box also
  keeps the owner of that allocation. An unrelated sibling still dies.\<close>

primrec borrow_roots :: "rval \<Rightarrow> address list" where
  "borrow_roots VUnit = []" | "borrow_roots (VBool _) = []" | "borrow_roots (VInt _ _) = []"
| "borrow_roots (VBigInt _) = []"
| "borrow_roots (VStr _) = []" | "borrow_roots (VFunction _) = []"
| "borrow_roots (VInstance _ _) = []"
| "borrow_roots (VClosure _ fs) = concat (map snd (map (map_prod id borrow_roots) fs))"
| "borrow_roots (VTuple xs) = concat (map borrow_roots xs)"
| "borrow_roots (VCtor _ _ xs) = concat (map borrow_roots xs)"
| "borrow_roots (VStruct _ fs) = concat (map snd (map (map_prod id borrow_roots) fs))"
| "borrow_roots (VRef _ p) = (case p of Place a _ \<Rightarrow> [a])"
| "borrow_roots VHole = []" | "borrow_roots (VBox _) = []" | "borrow_roots (VRc _) = []"

primrec backs_borrow :: "nat \<Rightarrow> memory \<Rightarrow> address list \<Rightarrow> rval \<Rightarrow> bool" where
  "backs_borrow 0 s roots v = False"
| "backs_borrow (Suc k) s roots v = list_ex (\<lambda>a.
     let h = HeapCell (owner_id a) in h \<in> set roots \<or>
       (case root_value s h of None \<Rightarrow> False | Some x \<Rightarrow> backs_borrow k s roots x)) (owners v)"

fun temp_scope :: "memory \<Rightarrow> address list \<Rightarrow> slot_id list \<Rightarrow> drop_scope" where
  "temp_scope s roots [] = []"
| "temp_scope s roots (i # ids) =
   (let x = case_option VHole id (root_value s (StackSlot i)) in
    if StackSlot i \<in> set roots \<or> backs_borrow (length (heap_cells s)) s roots x
    then temp_scope s (borrow_roots x @ roots) ids
    else i # temp_scope s roots ids)"

text \<open>commit_bindings appends exactly b variable slots. For extending
  syntax the preceding slot is the initializer carrier. Pattern binding
  can move a reference from it to any one of the b destinations.\<close>
definition let_temps :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> memory \<Rightarrow> drop_scope" where
  "let_temps ext n b t = (let stop = length (stack_slots t) - b; ids = rev [n..<stop]
   in if ext then temp_scope t (concat (map (\<lambda>slot. case slot of StackValue v \<Rightarrow> borrow_roots v | _ \<Rightarrow> [])
          (drop (stop - 1) (stack_slots t)))) ids else ids)"

definition end_let :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> memory \<Rightarrow> memory" where
  "end_let ext n b t = cleanup_scope (let_temps ext n b t) t"

definition scoped :: "(nat \<Rightarrow> 'a \<Rightarrow> memory \<Rightarrow> memory) \<Rightarrow> 'a action \<Rightarrow> 'a action" where
  "scoped close a = Action (\<lambda>s. let n = length (stack_slots s) in
    case run a s of (ResVal x,t) \<Rightarrow> (ResVal x,close n x t)
      | (ResReturn v,t) \<Rightarrow> (ResReturn v,cleanup_from n t)
      | (ResBreak,t) \<Rightarrow> (ResBreak,cleanup_from n t)
      | (ResContinue,t) \<Rightarrow> (ResContinue,cleanup_from n t)
      | other \<Rightarrow> other)"

abbreviation local_scope :: "'a action \<Rightarrow> 'a action" where
  "local_scope a \<equiv> scoped (\<lambda>n _. cleanup_from n) a"

end
