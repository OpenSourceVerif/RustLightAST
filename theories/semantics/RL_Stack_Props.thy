theory RL_Stack_Props
  imports RL_Semantics
begin

section \<open>Slot states and projections\<close>

lemma live_allocated: "live s a \<Longrightarrow> allocated s a"
  by (cases a) (auto split: if_splits)

lemma writable_root_live: "writable_root s a \<Longrightarrow> live s a"
  by (cases a) simp_all

lemma replace_root_iff:
  "replace_root s a v \<noteq> None \<longleftrightarrow> writable_root s a"
  by (cases a) simp_all

lemma readable_live: "readable s (Place a ps) \<Longrightarrow> live s a"
  by (cases "root_value s a") simp_all

lemma writable_live: "writable s (Place a ps) \<Longrightarrow> live s a"
  using writable_root_live by (auto simp del: live_def)

lemma readable_iff:
  "readable s p \<longleftrightarrow> (\<exists>v. run_action (read_place p) s = (ResVal v,s))"
  by (cases p) (auto simp: read_place_def bind_v_def pure_v_def emit_def
     split: option.splits if_splits)

lemma replace_at_defined:
  "replace_at ps v y = None \<longleftrightarrow> project_value ps v = None"
proof (induction ps arbitrary: v)
  case Nil then show ?case by simp
next
  case (Cons f ps)
  show ?case
  proof (cases "field_value v f")
    case None then show ?thesis by simp
  next
    case (Some w)
    then show ?thesis using Cons.IH[of w] by (cases "replace_at ps w y") auto
  qed
qed

lemma writable_iff:
  "writable s p \<longleftrightarrow> (\<exists>t. run_action (write_place p y) s = (ResVal (),t))"
proof -
  obtain a ps where p: "p = Place a ps" by (cases p) auto
  show ?thesis
  proof (cases "root_value s a")
    case None then show ?thesis by (simp add: p)
  next
    case (Some v)
    have dom: "project_value ps v = None \<longleftrightarrow> replace_at ps v y = None"
      by (rule replace_at_defined[symmetric])
    show ?thesis
    proof (cases "replace_at ps v y")
      case None then show ?thesis using Some dom by (simp add: p)
    next
      case (Some u)
      then show ?thesis using \<open>root_value s a = Some v\<close> dom replace_root_iff[of s a u]
        by (cases "replace_root s a u") (auto simp: p)
    qed
  qed
qed

lemma write_denied:
  "\<not> writable s p \<Longrightarrow> run_action (write_place p y) s = (ResStuck,s)"
  using writable_iff[of s p y] by (cases p) (auto split: option.splits)

lemma read_denied:
  "\<not> readable s p \<Longrightarrow> run_action (read_place p) s = (ResStuck,s)"
  by (cases p) (auto simp: read_place_def bind_v_def pure_v_def emit_def split: option.splits if_splits)

lemma move_denied:
  "\<not> readable s p \<or> \<not> writable s p \<Longrightarrow>
    run_action (move_place p) s = (ResStuck,s)"
  by (cases "readable s p")
     (auto simp: move_place_def bind_v_def read_denied write_denied dest: readable_iff[THEN iffD1])

lemma dead_access:
  assumes d: "at_nat (stack_slots s) i = Some Dead"
  shows "run_action (peek_place (Place (StackSlot i) fs)) s = (ResStuck,s)"
    "run_action (read_place (Place (StackSlot i) fs)) s = (ResStuck,s)"
    "run_action (write_place (Place (StackSlot i) fs) x) s = (ResStuck,s)"
    "run_action (move_place (Place (StackSlot i) fs)) s = (ResStuck,s)"
    "replace_root s (StackSlot i) x = None"
  by (simp_all add: d read_place_def move_place_def bind_v_def emit_def del: at_nat.simps)

lemma moved_access:
  assumes m: "at_nat (stack_slots s) i = Some Moved"
  shows "run_action (read_place (Place (StackSlot i) [])) s = (ResStuck,s)"
    "run_action (write_place (Place (StackSlot i) []) (VBool b)) s =
       (ResVal (),s\<lparr>stack_slots := (stack_slots s)[i := Alive (VBool b)]\<rparr>)"
  by (simp_all add: m read_place_def bind_v_def emit_def pure_v_def del: at_nat.simps)

lemma allocation_preserves_dead:
  assumes d: "at_nat (stack_slots s) i = Some Dead"
      and a: "run_action (alloc_slot x) s = (ResVal p,t)"
  shows "at_nat (stack_slots t) i = Some Dead \<and> p \<noteq> Place (StackSlot i) fs"
  using assms by (auto simp: alloc_slot_def nth_append split: if_splits)

section \<open>The caller retains writes to existing locations\<close>

lemma retire_shape:
  "length (stack_slots (retire_from n t)) = length (stack_slots t)"
  "heap_cells (retire_from n t) = heap_cells t"
  by (simp_all add: retire_from_def min_def)

lemma retire_before:
  "i < n \<Longrightarrow> at_nat (stack_slots (retire_from n t)) i = at_nat (stack_slots t) i"
  by (auto simp: retire_from_def nth_append min_def)

lemma retire_after:
  "n \<le> i \<Longrightarrow> i < length (stack_slots t) \<Longrightarrow>
     at_nat (stack_slots (retire_from n t)) i = Some Dead"
  by (auto simp: retire_from_def nth_append min_def)

lemma retired_root:
  assumes after: "n \<le> i"
  shows "root_value (retire_from n t) (StackSlot i) = None"
proof (cases "i < length (stack_slots t)")
  case True
  show ?thesis by (simp add: retire_after[OF after True] del: at_nat.simps)
next
  case False
  show ?thesis by (simp add: retire_shape False)
qed

lemma retire_current[simp]:
  "retire_from (length (stack_slots t)) t = t"
  by (simp add: retire_from_def)

section \<open>Normal return from a function call\<close>

lemma finish_call_success:
  "run_action a s = (ResVal v,t) \<Longrightarrow>
   run_action (finish_call a) s = (ResVal v,cleanup_from (length (stack_slots s)) t)"
  by (simp add: finish_call_def)

lemma finish_call_other:
  "run_action a s = (r,t) \<Longrightarrow> (\<And>v. r \<noteq> ResVal v) \<Longrightarrow>
   run_action (finish_call a) s = (r,t)"
  by (cases r) (auto simp: finish_call_def)

lemma finish_callE:
  assumes "run_action (finish_call a) s = (ResVal v,t)"
  shows "\<exists>u. run_action a s = (ResVal v,u) \<and> t = cleanup_from (length (stack_slots s)) u"
  using assms by (auto simp: finish_call_def split: prod.splits outcome.splits)

lemma successful_call:
  assumes "run_action (eval_call k ge p vs) s = (ResVal v,t)"
  shows "\<exists>u. t = retire_from (length (stack_slots s)) u"
proof (cases k)
  case 0
  with assms show ?thesis by (simp add: eval_call_def timeout_evaluator_def emit_def)
next
  case (Suc m)
  have "run_action (finish_call (eval_call_step m (eval_fuel m) ge p [] vs)) s = (ResVal v,t)"
    using assms by (simp add: Suc eval_call_def eval_step_def)
  then obtain u where "t = cleanup_from (length (stack_slots s)) u" using finish_callE by blast
  then show ?thesis unfolding cleanup_from_def by blast
qed

lemma new_slots_dead:
  assumes c: "run_action (eval_call k ge p vs) s = (ResVal v,t)"
      and n: "length (stack_slots s) \<le> i" and i: "i < length (stack_slots t)"
  shows "at_nat (stack_slots t) i = Some Dead"
proof -
  obtain u where t: "t = retire_from (length (stack_slots s)) u" using successful_call[OF c] by blast
  have "i < length (stack_slots u)" using i t by (simp add: retire_shape)
  then show ?thesis unfolding t by (rule retire_after[OF n])
qed

end
