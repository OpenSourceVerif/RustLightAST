theory RL_Cleanup_Props
  imports RL_Stack_Props
begin

section \<open>Drop does not retire a slot or reuse a heap index\<close>

lemma release_shape:
  "stack_slots (release k v s) = stack_slots s \<and>
   length (heap_cells (release k v s)) = length (heap_cells s)"
proof (induction k arbitrary: s v)
  case 0 then show ?case by simp
next
  case (Suc k)
  have one: "stack_slots (release_one (release k) a s) = stack_slots s \<and>
             length (heap_cells (release_one (release k) a s)) = length (heap_cells s)" for a s
    using Suc.IH by (auto simp: release_one_def Let_def free_cell_def dec_rc_def split: option.splits if_splits nat.splits)
  have many: "stack_slots (fold (release_one (release k)) xs s) = stack_slots s \<and>
    length (heap_cells (fold (release_one (release k)) xs s)) = length (heap_cells s)" for xs s
    by (induction xs arbitrary: s) (simp_all add: one[THEN conjunct1] one[THEN conjunct2])
  show ?case by (simp add: many)
qed

lemma drop_shape[simp]:
  "stack_slots (drop_value v s) = stack_slots s"
  "length (heap_cells (drop_value v s)) = length (heap_cells s)"
  by (simp_all only: drop_value_def release_shape[THEN conjunct1] release_shape[THEN conjunct2])

lemma drop_no_owners[simp]: "owners v = [] \<Longrightarrow> drop_value v s = s"
  by (simp add: drop_value_def)

lemma drop_slots_shape[simp]:
  "stack_slots (fold drop_slot xs s) = stack_slots s"
  "length (heap_cells (fold drop_slot xs s)) = length (heap_cells s)"
  by (induction xs arbitrary: s) (simp_all, case_tac a, simp_all, case_tac a, simp_all)

lemma cleanup_shape[simp]:
  "length (stack_slots (cleanup_from n s)) = length (stack_slots s)"
  "length (heap_cells (cleanup_from n s)) = length (heap_cells s)"
  by (simp_all add: cleanup_from_def retire_shape)

lemma cleanup_current[simp]: "cleanup_from (length (stack_slots s)) s = s"
  by (simp add: cleanup_from_def)

lemma cleanup_slot_shape[simp]:
  "length (stack_slots (cleanup_slot i s)) = length (stack_slots s)"
  "length (heap_cells (cleanup_slot i s)) = length (heap_cells s)"
  by (simp_all add: cleanup_slot_def retire_slot_def split: option.splits stack_slot.splits)

lemma cleanup_slot_at:
  "at_nat (stack_slots (cleanup_slot i s)) j =
    (if j = i \<and> j < length (stack_slots s) then Some StackDead else at_nat (stack_slots s) j)"
  by (auto simp: cleanup_slot_def retire_slot_def nth_list_update split: if_splits stack_slot.splits)

lemma scope_shape[simp]:
  "length (stack_slots (cleanup_scope ids s)) = length (stack_slots s)"
  "length (heap_cells (cleanup_scope ids s)) = length (heap_cells s)"
  unfolding cleanup_scope_def by (induction ids arbitrary: s) simp_all

lemma scope_at:
  "at_nat (stack_slots (cleanup_scope ids s)) j =
   (if j \<in> set ids \<and> j < length (stack_slots s) then Some StackDead else at_nat (stack_slots s) j)"
proof (induction ids arbitrary: s)
  case Nil then show ?case by (simp add: cleanup_scope_def)
next
  case (Cons i ids)
  have eq: "cleanup_scope (i # ids) s = cleanup_scope ids (cleanup_slot i s)"
    by (simp add: cleanup_scope_def)
  show ?case by (simp add: eq Cons.IH cleanup_slot_at del: at_nat.simps)
qed

lemma moved_cleanup:
  "at_nat (stack_slots s) i = Some StackMoved \<Longrightarrow> cleanup_slot i s = retire_slot i s"
  "at_nat (stack_slots s) i = Some StackDead \<Longrightarrow> cleanup_slot i s = s"
  by (simp_all add: cleanup_slot_def del: at_nat.simps)

lemma dead_heap_access:
  assumes d: "at_nat (heap_cells s) h = Some HeapDead"
  shows "execute (read_place (Place (HeapCell h) fs)) s = (ResStuck,s)"
    "execute (write_place (Place (HeapCell h) fs) x) s = (ResStuck,s)"
    "execute (move_place (Place (HeapCell h) fs)) s = (ResStuck,s)"
    "execute (clone_val (Suc k) (VRc h)) s = (ResStuck,s)"
  by (simp_all add: d read_place_def move_place_def bind_v_def emit_def retain_rc_def del: at_nat.simps)

lemma rc_read_only:
  assumes cell: "at_nat (heap_cells s) h = Some (RcValue n v)"
  shows "\<not> writable s (Place (HeapCell h) fs)"
    "execute (write_place (Place (HeapCell h) fs) x) s = (ResStuck,s)"
    "execute (assign_place (Place (HeapCell h) fs) x) s = (ResStuck,s)"
    "execute (move_place (Place (HeapCell h) fs)) s = (ResStuck,s)"
proof -
  have no: "\<not> writable s (Place (HeapCell h) fs)"
    by (cases n) (simp_all add: cell strong_count_def del: at_nat.simps)
  show "\<not> writable s (Place (HeapCell h) fs)" by (rule no)
  show "execute (write_place (Place (HeapCell h) fs) x) s = (ResStuck,s)" by (rule write_denied[OF no])
  show "execute (assign_place (Place (HeapCell h) fs) x) s = (ResStuck,s)"
    by (simp only: assign_place_def action.sel no if_False)
  show "execute (move_place (Place (HeapCell h) fs)) s = (ResStuck,s)"
    by (rule move_denied[OF disjI2[OF no]])
qed

lemma clone_rc_increments:
  assumes cell: "at_nat (heap_cells s) h = Some (RcValue (Suc n) v)"
      and run: "execute (clone_val (Suc k) (VRc h)) s = (ResVal w,t)"
  shows "w = VRc h \<and> stack_slots t = stack_slots s \<and>
    heap_cells t = (heap_cells s)[h := RcValue (Suc (Suc n)) v] \<and>
    root_value t (HeapCell h) = root_value s (HeapCell h) \<and>
    strong_count t h = Suc (strong_count s h)"
proof -
  have lt: "h < length (heap_cells s)" using cell by (auto split: if_splits)
  have eq: "w = VRc h" "t = s\<lparr>heap_cells := (heap_cells s)[h := RcValue (Suc (Suc n)) v]\<rparr>"
    using run by (simp_all add: retain_rc_def cell del: at_nat.simps)
  show ?thesis using cell by (simp add: lt eq strong_count_def)
qed

lemma drop_rc_shared:
  assumes cell: "at_nat (heap_cells s) h = Some (RcValue (Suc (Suc n)) v)"
  shows "drop_value (VRc h) s = s\<lparr>heap_cells := (heap_cells s)[h := RcValue (Suc n) v]\<rparr>"
proof -
  have at: "heap_cells s ! h = RcValue (Suc (Suc n)) v" using cell by (auto split: if_splits)
  show ?thesis by (simp add: drop_value_def release_one_def strong_count_def dec_rc_def at cell del: at_nat.simps)
qed

lemma release_stack:
  "release k v (s\<lparr>stack_slots := xs\<rparr>) = (release k v s)\<lparr>stack_slots := xs\<rparr>"
proof (induction k arbitrary: v s)
  case 0 then show ?case by simp
next
  case (Suc k)
  have swap: "free_cell h (s\<lparr>stack_slots := xs\<rparr>) = (free_cell h s)\<lparr>stack_slots := xs\<rparr>" for h s
    by (simp add: free_cell_def)
  have one: "release_one (release k) a (s\<lparr>stack_slots := xs\<rparr>) =
    (release_one (release k) a s)\<lparr>stack_slots := xs\<rparr>" for a s
    by (auto simp: release_one_def Let_def swap Suc.IH strong_count_def dec_rc_def split: option.splits if_splits nat.splits)
  have many: "fold (release_one (release k)) as (s\<lparr>stack_slots := xs\<rparr>) =
      (fold (release_one (release k)) as s)\<lparr>stack_slots := xs\<rparr>" for as s
    by (induction as arbitrary: s) (simp_all add: one)
  show ?case by (simp add: many)
qed

lemma drop_stack[simp]:
  "drop_value v (s\<lparr>stack_slots := xs\<rparr>) = (drop_value v s)\<lparr>stack_slots := xs\<rparr>"
  by (simp add: drop_value_def release_stack del: release.simps)

lemma cleanup_unchanged:
  "n = length (stack_slots t) \<Longrightarrow> cleanup_from n t = t"
  by simp

lemma fold_dead[simp]: "fold drop_slot (replicate k StackDead) s = s"
  by (induction k) simp_all

lemma cleanup_retired[simp]:
  "cleanup_from n (retire_from n s) = retire_from n s"
  by (cases "n \<le> length (stack_slots s)") (simp_all add: cleanup_from_def retire_from_def
    min_def del: fold_replicate)

lemma cleanup_returned:
  "execute (eval_call k ge p xs) s = (ResVal v,t) \<Longrightarrow>
    cleanup_from (length (stack_slots s)) t = t"
  by (auto dest!: successful_call)


section \<open>Reverse declaration order\<close>

lemma retire_step:
  assumes lt: "i < length (stack_slots s)"
  shows "retire_slot i (retire_from (Suc i) s) = retire_from i s"
proof -
  have len: "length (stack_slots s) - i = Suc (length (stack_slots s) - Suc i)"
    using lt by arith
  show ?thesis by (simp add: retire_slot_def retire_from_def take_Suc_conv_app_nth[OF lt]
       list_update_append lt len min_def not_le[THEN iffD2, OF lt])
qed

lemma cleanup_slot_eq:
  assumes lt: "i < length (stack_slots s)"
  shows "cleanup_slot i s = retire_slot i (drop_slot (stack_slots s ! i) s)"
proof (cases "stack_slots s ! i")
  case StackDead
  have eq: "(stack_slots s)[i := StackDead] = stack_slots s" using StackDead by (metis list_update_id)
  show ?thesis by (simp add: lt StackDead cleanup_slot_def retire_slot_def eq)
qed (simp_all add: lt cleanup_slot_def)

lemma drop_retire:
  "drop_slot a (retire_from n s) = retire_from n (drop_slot a s)"
  by (cases a) (simp_all add: retire_from_def)

lemma cleanup_step:
  assumes lt: "i < length (stack_slots s)"
  shows "cleanup_from i s = cleanup_slot i (cleanup_from (Suc i) s)"
proof -
  let ?t = "fold drop_slot (rev (drop (Suc i) (stack_slots s))) s"
  have nth: "stack_slots (cleanup_from (Suc i) s) ! i = stack_slots s ! i"
    by (simp add: cleanup_from_def retire_from_def nth_append lt)
  have ok: "i < length (stack_slots (cleanup_from (Suc i) s))" using lt by simp
  have size: "i < length (stack_slots (drop_slot (stack_slots s ! i) ?t))"
    using lt by (cases "stack_slots s ! i") simp_all
  show ?thesis
    apply (subst cleanup_slot_eq[OF ok])
    apply (subst nth)
    unfolding cleanup_from_def
    by (simp only: Cons_nth_drop_Suc[OF lt, symmetric] rev.simps fold_append comp_apply
         fold_simps id_apply drop_retire retire_step[OF size])
qed

theorem cleanup_from_scope:
  "cleanup_from n s = cleanup_scope (rev [n..<length (stack_slots s)]) s"
proof (cases "n \<le> length (stack_slots s)")
  case True
  then show ?thesis
  proof (induction rule: inc_induct)
    case base then show ?case by (simp add: cleanup_scope_def)
  next
    case (step i)
    then show ?case by (simp only: cleanup_step[OF step.hyps(2)] step.IH
      upt_conv_Cons[OF step.hyps(2)] rev.simps cleanup_scope_def fold_append comp_apply
      fold_simps id_apply)
  qed
next
  case False then show ?thesis by (simp add: cleanup_from_def retire_from_def cleanup_scope_def)
qed


section \<open>What cleanup cannot change\<close>

definition owns_within where
  "owns_within U v \<longleftrightarrow> (\<forall>a\<in>set (owners v). owner_id a \<in> U)"

definition ownership_closed where
  "ownership_closed U s \<longleftrightarrow> (\<forall>h\<in>U. \<forall>v.
    root_value s (HeapCell h) = Some v \<longrightarrow> owns_within U v)"

lemma release_invariant:
  assumes enter: "\<And>s h v. P s \<Longrightarrow> h \<in> U \<Longrightarrow> root_value s (HeapCell h) = Some v \<Longrightarrow>
                   owns_within U v"
    and free: "\<And>s h. P s \<Longrightarrow> h \<in> U \<Longrightarrow> P (free_cell h s)"
    and dec: "\<And>s h. P s \<Longrightarrow> h \<in> U \<Longrightarrow> P (dec_rc h s)"
    and own: "owns_within U v" and pre: "P s"
  shows "P (release k v s)"
  using own pre
proof (induction k arbitrary: v s)
  case 0 then show ?case by simp
next
  case (Suc k)
  have one: "P (release_one (release k) a t)" if p: "P t" and u: "owner_id a \<in> U" for a t
  proof (cases "root_value t (HeapCell (owner_id a))")
    case None then show ?thesis using p by (simp only: release_one_def Let_def option.case)
  next
    case (Some x)
    have recurse: "P (release k x (free_cell (owner_id a) t))"
      by (rule Suc.IH[OF enter[OF p u Some] free[OF p u]])
    show ?thesis by (simp only: release_one_def Let_def Some option.case)
      (auto intro: p recurse dec[OF p u] split: if_splits nat.splits)
  qed
  have many: "(\<forall>a\<in>set as. owner_id a \<in> U) \<Longrightarrow> P t \<Longrightarrow>
      P (fold (release_one (release k)) as t)" for as t
    by (induction as arbitrary: t) (auto intro: one)
  show ?case unfolding release.simps by (rule many) (use Suc.prems in \<open>auto simp: owns_within_def\<close>)
qed

lemma kill_lookup:
  "at_nat (heap_cells (free_cell h s)) i =
    (if i = h \<and> i < length (heap_cells s) then Some HeapDead else at_nat (heap_cells s) i)"
  by (cases "i = h") (simp_all add: free_cell_def)

lemma dec_lookup:
  "at_nat (heap_cells (dec_rc h s)) i =
    (if i = h then map_option release_handle (at_nat (heap_cells s) i)
     else at_nat (heap_cells s) i)"
  by (cases "i = h") (simp_all add: dec_rc_def)

lemma release_handle_value[simp]: "heap_value (release_handle c) = heap_value c"
  by (induction c rule: release_handle.induct) simp_all

lemma dec_root[simp]: "root_value (dec_rc h s) (HeapCell i) = root_value s (HeapCell i)"
  by (cases "i = h"; cases "at_nat (heap_cells s) i") (auto simp: dec_lookup simp del: at_nat.simps)

lemma release_dead:
  assumes "at_nat (heap_cells s) h = Some HeapDead"
  shows "at_nat (heap_cells (release k v s)) h = Some HeapDead"
  apply (rule release_invariant[where U=UNIV and P="\<lambda>s. at_nat (heap_cells s) h = Some HeapDead"])
  using assms by (auto simp: owns_within_def kill_lookup dec_lookup simp del: at_nat.simps)

lemma freed_index:
  "at_nat (heap_cells s) h = Some c \<Longrightarrow> at_nat (heap_cells (free_cell h s)) h = Some HeapDead"
  by (auto simp: free_cell_def split: if_splits)

lemma last_owner_frees:
  "at_nat (heap_cells s) h = Some (BoxValue v) \<Longrightarrow>
    at_nat (heap_cells (drop_value (VBox h) s)) h = Some HeapDead"
  "at_nat (heap_cells s) h = Some BoxMoved \<Longrightarrow>
    at_nat (heap_cells (drop_value (VBox h) s)) h = Some HeapDead"
  "at_nat (heap_cells s) h = Some (RcValue 1 v) \<Longrightarrow>
    at_nat (heap_cells (drop_value (VRc h) s)) h = Some HeapDead"
  by (auto simp: drop_value_def release_one_def strong_count_def simp del: at_nat.simps
    intro: release_dead freed_index)

lemma free_closed:
  "ownership_closed U s \<Longrightarrow> ownership_closed U (free_cell h s)"
  by (auto simp: ownership_closed_def kill_lookup simp del: at_nat.simps split: if_splits)

text \<open>The caller may protect any cell outside a set closed under ownership.
  Borrowed pointers never force their referents into that set.\<close>
lemma drop_frame:
  assumes own: "owns_within U v" and c: "ownership_closed U s" and sep: "j \<notin> U"
  shows "ownership_closed U (drop_value v s) \<and>
     at_nat (heap_cells (drop_value v s)) j = at_nat (heap_cells s) j"
  unfolding drop_value_def
  apply (rule release_invariant[where U=U and P="\<lambda>t. ownership_closed U t \<and>
    at_nat (heap_cells t) j = at_nat (heap_cells s) j"])
      apply (auto simp: ownership_closed_def)[1]
     subgoal for t h using sep by (auto simp: kill_lookup simp del: at_nat.simps intro: free_closed)
    subgoal for t h using sep by (auto simp: ownership_closed_def dec_lookup simp del: at_nat.simps root_value.simps)
   apply (rule own)
  by (simp add: c)

lemma move_then_cleanup:
  assumes "execute (move_place (Place (StackSlot i) [])) s = (ResVal v,t)"
  shows "cleanup_slot i t = retire_slot i t \<and> heap_cells (cleanup_slot i t) = heap_cells s"
proof (cases "at_nat (stack_slots s) i")
  case None with assms show ?thesis
    by (simp add: move_place_def read_place_def bind_v_def emit_def del: at_nat.simps)
next
  case (Some a)
  have lt: "i < length (stack_slots s)" using Some by (auto split: if_splits)
  have eq: "t = s\<lparr>stack_slots := (stack_slots s)[i := StackMoved]\<rparr>"
    using assms by (cases a)
      (auto simp: move_place_def read_place_def bind_v_def emit_def pure_v_def Some
        simp del: at_nat.simps split: if_splits)
  show ?thesis by (simp add: eq lt cleanup_slot_def retire_slot_def)
qed


definition scope_within where
  "scope_within U ids s \<longleftrightarrow> (\<forall>i\<in>set ids. \<forall>v.
    at_nat (stack_slots s) i = Some (StackValue v) \<longrightarrow> owns_within U v)"

theorem cleanup_frame:
  assumes within: "scope_within U ids s" and closed: "ownership_closed U s" and outside: "j \<notin> U"
  shows "at_nat (heap_cells (cleanup_scope ids s)) j = at_nat (heap_cells s) j"
  using within closed
proof (induction ids arbitrary: s)
  case Nil then show ?case by (simp add: cleanup_scope_def)
next
  case (Cons i ids)
  let ?t = "cleanup_slot i s"
  have tail: "scope_within U ids ?t" using Cons.prems(1)
    by (auto simp: scope_within_def cleanup_slot_at simp del: at_nat.simps split: if_splits)
  have step: "ownership_closed U ?t \<and>
       at_nat (heap_cells ?t) j = at_nat (heap_cells s) j"
  proof -
    have own: "owns_within U v" if "at_nat (stack_slots s) i = Some (StackValue v)" for v
      using that Cons.prems(1) by (auto simp: scope_within_def simp del: at_nat.simps)
    have skip: "ownership_closed U (retire_slot i t) = ownership_closed U t" for t
      by (simp add: ownership_closed_def retire_slot_def)
    have heap: "heap_cells (retire_slot i t) = heap_cells t" for t
      by (simp_all add: retire_slot_def)
    show ?thesis using Cons.prems(2) drop_frame[OF own Cons.prems(2) outside]
      by (auto simp: cleanup_slot_def skip heap simp del: at_nat.simps split: option.splits stack_slot.splits)
  qed
  have "cleanup_scope (i # ids) s = cleanup_scope ids ?t" by (simp add: cleanup_scope_def)
  then show ?case using Cons.IH[OF tail step[THEN conjunct1]] step by (simp del: at_nat.simps)
qed

lemma cleanup_heap_dead:
  "at_nat (heap_cells s) j = Some HeapDead \<Longrightarrow>
   at_nat (heap_cells (cleanup_scope ids s)) j = Some HeapDead"
proof (induction ids arbitrary: s)
  case Nil then show ?case by (simp add: cleanup_scope_def)
next
  case (Cons i ids)
  have "at_nat (heap_cells (cleanup_slot i s)) j = Some HeapDead" using Cons.prems
    by (auto simp: cleanup_slot_def retire_slot_def drop_value_def simp del: at_nat.simps release.simps
      split: option.splits stack_slot.splits intro: release_dead)
  then show ?case using Cons.IH unfolding cleanup_scope_def by simp
qed

lemma drop_rc_decrements:
  assumes a: "at_nat (heap_cells s) h = Some (RcValue (Suc (Suc n)) v)"
  shows "Suc (strong_count (drop_value (VRc h) s) h) = strong_count s h"
  using a by (auto simp: drop_rc_shared[OF a] strong_count_def split: if_splits)

end
