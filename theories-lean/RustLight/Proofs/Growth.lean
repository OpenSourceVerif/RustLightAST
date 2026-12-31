import RustLight.Proofs.Memory
import RustLight.Semantics.Run

/-!
# The order of memories

Whatever is done with memory, storage that has ended has ended for good, and an
index is never used for another storage: `m.Later m'`. Isabelle has this for the
operations of `RL_Store.thy` and `RL_Cleanup.thy`. Here are the operations on memory;
the evaluator is in `Proofs/Evaluator.lean`.

`grows` proves that an action only goes forward by following its text. Every
lemma here extends it.
-/

namespace RustLight

/-! ## The order of memories -/

/-- `m'` comes later than `m`. -/
structure Mem.Later (m m' : Mem) : Prop where
  dead : ∀ a, m.entry a = some .Dead → m'.entry a = some .Dead
  there : ∀ a, (m.entry a).isSome → (m'.entry a).isSome

theorem Mem.Later.refl (m : Mem) : m.Later m := ⟨fun _ h => h, fun _ h => h⟩

theorem Mem.Later.trans {a b c : Mem} (x : a.Later b) (y : b.Later c) : a.Later c :=
  ⟨fun p h => y.dead p (x.dead p h), fun p h => y.there p (x.there p h)⟩

/-- Memories with the same entries. -/
theorem Mem.Later.of_eq {m m' : Mem} (h : ∀ a, m'.entry a = m.entry a) : m.Later m' :=
  ⟨fun a d => by rw [h, d], fun a d => by rw [h]; exact d⟩

theorem Mem.Keeps.later {m m' : Mem} (h : m.Keeps m') : m.Later m' :=
  ⟨fun a d => by rw [h a (by simp [d]), d], fun a d => by rw [h a d]; exact d⟩

/-- An entry may change, but not one that is dead, unless it stays so. -/
theorem Mem.Later.set_entry (m : Mem) (a : Address) (s : SlotState) (h : m.entry a = some .Dead → s = .Dead) :
    m.Later (m.set_entry a s) := by
  constructor <;> intro b hb <;> rw [entry_set_entry] <;> split
  · rename_i e; exact congrArg some (h (e.1 ▸ hb))
  · exact hb
  · rfl
  · exact hb

/-- A storage with a value gets another one. -/
theorem Mem.Later.set_value (m : Mem) (a : Address) (s : SlotState) (h : (m.root_value a).isSome) :
    m.Later (m.set_entry a s) :=
  .set_entry _ _ _ fun d => by simp [root_value_dead d] at h

theorem Mem.Later.apply (m : Mem) (a : Address) (c : Change) : m.Later (m.apply a c) := by
  unfold Mem.apply
  split
  · exact .refl m
  · rename_i live
    have there : (m.root_value a).isSome := by simpa [Mem.live, Option.isSome_iff_ne_none] using live
    have set : m.Later (((m.turn_borrows a c).without_padding a (some (c.start, c.size))).set_entry a (value_slot c.value)) :=
      .trans (.trans (.of_eq (turn_borrows_entry _ _ _)) (.of_eq (without_padding_entry _ _ _)))
        (.set_value _ _ _ (by rw [without_padding_root_value, turn_borrows_root_value]; exact there))
    dsimp only
    split
    · exact set
    · exact set.trans (.of_eq fun b => by cases b <;> rfl)

theorem Mem.Later.write_bytes (m : Mem) (a : Address) (o : Int) (bs : List AByte) : m.Later (m.write_bytes a o bs) := by
  unfold Mem.write_bytes
  split
  · exact .refl m
  · exact .apply m a _

theorem Mem.Later.write (m : Mem) (p : Pointer) (v : Val) : m.Later (m.write p v) := by
  unfold Mem.write
  split
  · split
    · rename_i x hx
      have there : (m.root_value p.root).isSome := by
        cases h : m.root_value p.root <;> simp [h] at hx ⊢
      dsimp only
      split
      · exact .set_value _ _ _ there
      · exact .trans (.of_eq (without_padding_entry _ _ _)) (.set_value _ _ _ (by rw [without_padding_root_value]; exact there))
    · exact .refl m
  · split
    · split
      · exact .write_bytes _ _ _ _
      · exact .refl m
    · exact .refl m

/-! ## Actions -/

/-- The action only goes forward. -/
structure Act.Grows {α : Type} (a : Act α) : Prop where
  later : ∀ m : Mem, m.Later (a m).2

theorem emit_grows {α : Type} (r : Outcome α) : (emit r).Grows := ⟨fun m => .refl m⟩
theorem pure_grows {α : Type} (x : α) : (pure x : Act α).Grows := ⟨fun m => .refl m⟩
theorem stuck_grows {α : Type} (w : Fault) : (stuck w : Act α).Grows := ⟨fun m => .refl m⟩
theorem look_grows {α : Type} (f : Mem → α) : (look f).Grows := ⟨fun m => .refl m⟩
theorem require_grows {α : Type} (x : Option α) (w : Fault) : (require_v x w).Grows := by
  cases x
  · exact stuck_grows w
  · exact pure_grows _

theorem bind_v_grows {α β : Type} {a : Act α} {f : α → Act β} (ha : a.Grows) (hf : ∀ x, (f x).Grows) :
    (bind_v a f).Grows := by
  refine ⟨fun m => ?_⟩
  have := ha.later m
  simp only [bind_v]
  split <;> rename_i h <;> rw [h] at this <;> first | exact this.trans ((hf _).later _) | exact this

theorem bind_grows {α β : Type} {a : Act α} {f : α → Act β} (ha : a.Grows) (hf : ∀ x, (f x).Grows) :
    (a >>= f).Grows := bind_v_grows ha hf

theorem modify_grows {f : Mem → Mem} (h : ∀ m : Mem, m.Later (f m)) : (modify_mem f).Grows := ⟨h⟩

/-- Changes of what is not storage. -/
theorem modify_same {f : Mem → Mem} (h : ∀ (m : Mem) a, (f m).entry a = m.entry a) : (modify_mem f).Grows :=
  ⟨fun m => .of_eq (h m)⟩

instance : LawfulMonad Act := LawfulMonad.mk'
  (id_map := by intro α x; funext m; simp only [Functor.map, bind_v]; split <;> simp_all [emit])
  (pure_bind := by intros; rfl)
  (bind_assoc := by
    intro α β γ x f g; funext m
    simp only [bind, bind_v]
    cases h : x m with | mk o m₁ => cases o <;> simp)

theorem mapM_grows {α β : Type} {f : α → Act β} (h : ∀ x, (f x).Grows) : ∀ xs : List α, (xs.mapM f).Grows
  | [] => by simpa using pure_grows _
  | x :: xs => by
    simp only [List.mapM_cons]
    exact bind_grows (h x) fun _ => bind_grows (mapM_grows h xs) fun _ => pure_grows _

theorem forM_grows {α : Type} {f : α → Act Unit} (h : ∀ x, (f x).Grows) : ∀ xs : List α, (xs.forM f).Grows
  | [] => by simpa using pure_grows _
  | x :: xs => bind_grows (h x) fun _ => forM_grows h xs

theorem foldr_grows {α : Type} {f : α → Act Unit → Act Unit} (h : ∀ x a, a.Grows → (f x a).Grows) :
    ∀ xs : List α, (xs.foldr f (pure ())).Grows
  | [] => pure_grows _
  | x :: xs => h x _ (foldr_grows h xs)

theorem option_mapM_grows {α β : Type} {f : α → Act β} (h : ∀ x, (f x).Grows) (x : Option α) : (x.mapM f).Grows := by
  cases x
  · exact pure_grows _
  · exact bind_grows (h _) fun _ => pure_grows _

theorem modify_keeps {f : Mem → Mem} (h : ∀ m : Mem, m.Keeps (f m)) : (modify_mem f).Grows := ⟨fun m => (h m).later⟩

/-- One step of `grows`. Each lemma about an operation is added to it. -/
syntax "grows_step" : tactic
macro_rules | `(tactic| grows_step) => `(tactic| dsimp only)
macro_rules | `(tactic| grows_step) => `(tactic| intro _)
macro_rules | `(tactic| grows_step) => `(tactic| split)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | assumption
  | exact emit_grows _ | exact pure_grows _ | exact stuck_grows _ | exact look_grows _ | exact require_grows _ _
  | apply bind_grows | apply bind_v_grows | apply mapM_grows | apply option_mapM_grows | apply forM_grows | apply foldr_grows)

/-- Follows the structure of an action. -/
macro "grows" : tactic => `(tactic| repeat' grows_step)

/-! ## The operations on memory -/

theorem Mem.Later.sorted_out (m : Mem) (a : Address) (t : Ty) (s : SlotState) : m.Later (m.sorted_out a t s) := by
  unfold Mem.sorted_out
  split
  · split
    · split
      · exact .write_bytes _ _ _ _
      · exact .refl m
    · exact .refl m
  · exact .refl m

/-- An allocation adds an entry, and then sorts it out. -/
macro "new_entry" f:ident : tactic => `(tactic| (
  refine ⟨fun m => .trans ?_ (.sorted_out _ _ _ _)⟩
  constructor <;> intro a h <;> cases a <;> simp [$f:ident, Mem.entry, Array.getElem?_push] at * <;> grind))

theorem alloc_slot_grows (t : Ty) (s : SlotState) : (alloc_slot t s).Grows := by new_entry alloc_slot

theorem alloc_temp_grows (ext : Bool) (t : Ty) (v : Val) : (alloc_temp ext t v).Grows := by new_entry alloc_temp

theorem alloc_heap_grows (t : Ty) (s : SlotState) (align : Option Nat) : (alloc_heap t s align).Grows := by
  new_entry alloc_heap

theorem alloc_counted_grows (t : Ty) (v : Val) : (alloc_counted t v).Grows := by new_entry alloc_counted

theorem alloc_static_grows (t : Ty) (v : Val) (w : Bool) (n : Option Nat) : (alloc_static t v w n).Grows := by
  new_entry alloc_static

theorem alloc_absent_grows (t : Ty) (n : Nat) : (alloc_absent t n).Grows :=
  ⟨fun m => by constructor <;> intro a h <;> cases a <;> simp [alloc_absent, Mem.entry, Array.getElem?_push] at * <;> grind⟩

theorem next_slot_grows : next_slot.Grows := look_grows _

theorem may_write_grows (p : Pointer) : (may_write p).Grows := look_grows _

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | exact alloc_slot_grows _ _ | exact alloc_temp_grows _ _ _ | exact alloc_heap_grows _ _ _
  | exact alloc_static_grows _ _ _ _ | exact alloc_counted_grows _ _ | exact alloc_absent_grows _ _
  | exact next_slot_grows | exact may_write_grows _)

theorem access_grows (a : Access) (p : Pointer) : (access a p).Grows := by
  refine ⟨fun m => ?_⟩
  simp only [access, bind_eq, bind_v, get_mem]
  cases h : m.access a p with
  | none => exact .refl m
  | some m₁ =>
    obtain ⟨_, rfl⟩ := access_same h
    simp only [require_v, pure_eq]
    split
    · exact .refl m
    · exact .of_eq fun a => by cases a <;> rfl

theorem peek_place_grows (p : Pointer) : (peek_place p).Grows := by
  refine ⟨fun m => ?_⟩
  unfold peek_place
  dsimp only
  split <;> exact (Mem.Keeps.before_view m p).later

theorem with_address_grows (a : Address) : (modify_mem (·.with_address a)).Grows :=
  modify_same fun m => with_address_entry m a
theorem with_addresses_grows (bs : List AByte) : (modify_mem (·.with_addresses bs)).Grows :=
  modify_keeps fun m => .with_addresses m bs
theorem with_function_grows (v : Val) : (modify_mem (·.with_function v)).Grows := modify_keeps fun m => .with_function m v
theorem target_type_grows (p : Pointer) : (target_type p).Grows := look_grows _

theorem write_grows (p : Pointer) (v : Val) : (modify_mem (·.write p v)).Grows :=
  modify_grows fun m => .write m p v

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | exact access_grows _ _ | exact peek_place_grows _ | exact write_grows _ _ | exact with_address_grows _
  | exact with_addresses_grows _ | exact with_function_grows _ | exact target_type_grows _)

theorem settle_grows (t : Ty) (v : Val) : (settle t v).Grows := by unfold settle; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact settle_grows _ _)

theorem read_place_grows (p : Pointer) : (read_place p).Grows := by
  unfold read_place; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact read_place_grows _)

theorem open_hole_grows (p : Pointer) : (open_hole p).Grows := by
  unfold open_hole; grows
  all_goals exact modify_same fun m a => by cases a <;> rfl
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact open_hole_grows _)

theorem open_holes_grows (p : Pointer) : (open_holes p).Grows := by
  unfold open_holes; grows
  exact modify_same fun m a => by cases a <;> rfl
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact open_holes_grows _)

theorem write_place_grows (p : Pointer) (v : Val) : (write_place p v).Grows := by
  unfold write_place; grows

theorem moved_out_grows (p : Pointer) (v : Val) : (modify_mem fun m => (m.write p v).moved_out p).Grows :=
  modify_grows fun m => .trans (.write m p v) (.of_eq fun a => by unfold Mem.moved_out; split <;> cases a <;> rfl)

theorem move_place_grows (p : Pointer) : (move_place p).Grows := by
  unfold move_place; grows; exact moved_out_grows _ _

theorem disown_grows (p : Pointer) : (disown p).Grows := by
  unfold disown; grows
  all_goals
    refine modify_same fun m a => ?_
    split <;> cases a <;> rfl

theorem Mem.Later.forget_unowned (m : Mem) (p : Pointer) : m.Later (m.forget_unowned p) := by
  unfold Mem.forget_unowned
  split
  · exact .refl m
  · dsimp only
    generalize List.partition _ _ = parts
    have : ∀ (xs : List (Address × List Member)) (m : Mem),
        m.Later (xs.foldl (fun m (x : Address × List Member) => m.write { root := x.1, path := x.2 } .VHole) m) := by
      intro xs
      induction xs with
      | nil => exact .refl
      | cons x xs ih => exact fun m => .trans (.write m _ _) (ih _)
    exact .trans (.of_eq fun a => by cases a <;> rfl) (this _ _)

theorem forget_unowned_grows (p : Pointer) : (modify_mem (·.forget_unowned p)).Grows :=
  modify_grows fun m => .forget_unowned m p

theorem mark_aligned_grows (p : Pointer) : (mark_aligned p).Grows := by unfold mark_aligned; grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | exact disown_grows _ | exact forget_unowned_grows _ | exact mark_aligned_grows _)

theorem follow_grows (v : Val) : (follow v).Grows := by unfold follow; grows

theorem set_mem_grows_of {α : Type} {f : Mem → Act α} (h : ∀ m : Mem, m.Later (f m m).2) : (get_mem >>= f).Grows := ⟨h⟩

theorem not_null_grows (p : Pointer) : (not_null p).Grows := by unfold not_null; grows

theorem expect_target_grows (p : Pointer) : (expect_target p).Grows := by unfold expect_target; grows

theorem reborrow_grows (m : Mut) (g : Option Guard) (ps : List (Way × Bool)) (p : Pointer) :
    (reborrow m g ps p).Grows := by
  unfold reborrow
  refine bind_grows (look_grows _) fun _ => ?_
  split
  · exact pure_grows _
  refine bind_grows (look_grows _) fun p => bind_grows (not_null_grows p) fun _ => bind_grows (expect_target_grows p) fun _ =>
    bind_grows (mark_aligned_grows p) fun p => set_mem_grows_of fun s => ?_
  split
  · split <;> exact .refl s
  · dsimp only
    generalize Borrows.reborrow _ _ _ _ _ _ _ _ _ = r
    cases r with
    | none => exact .refl s
    | some r =>
      simp only [bind_eq, bind_v, require_v, pure_eq]
      split
      · exact .refl s
      · exact .of_eq fun a => by cases a <;> rfl

theorem write_counters_grows (p : Pointer) : (write_counters p).Grows := by unfold write_counters; grows

theorem use_counters_grows (p : Pointer) : (use_counters p).Grows := by
  unfold use_counters
  refine set_mem_grows_of fun m => ?_
  simp only [bind_eq, bind_v]
  cases h : m.read_frozen p with
  | none => exact .refl m
  | some m₁ =>
    obtain ⟨_, rfl⟩ := read_frozen_same h
    exact .trans (.of_eq fun a => by cases a <;> rfl) ((write_counters_grows p).later _)

theorem retain_rc_grows (p : Pointer) (weak : Bool) : (retain_rc p weak).Grows := by
  have more : ∀ h, (modify_mem fun m => { m with rc_extra := h :: m.rc_extra }).Grows := fun h =>
    modify_same fun m a => by cases a <;> rfl
  unfold retain_rc
  grows
  all_goals first | exact write_counters_grows _ | exact use_counters_grows _ | exact more _

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | exact write_place_grows _ _ | exact move_place_grows _ | exact follow_grows _
  | exact reborrow_grows _ _ _ _ | exact retain_rc_grows _ _ | exact write_counters_grows _
  | exact use_counters_grows _)

/-! ## Drop and the end of scopes -/

/-- The `Drop` implementations only go forward. -/
structure Dropper.Grows (d : Dropper) : Prop where
  user : ∀ c run, d.user c = some run → ∀ p, (run p).Grows
  lend : ∀ p a, (∀ q, (a q).Grows) → (d.lend p a).Grows

/-- A dropper for what has no implementation of `Drop`. -/
theorem no_dropper_grows : ({ fuel := 0, user := fun _ => none } : Dropper).Grows :=
  ⟨by simp, fun p _ h => h p⟩

theorem free_cell_grows (h : Nat) (tag : Tag) : (free_cell h tag).Grows := by
  unfold free_cell
  have ends : (modify_mem fun m =>
      ({ m with borrows := m.borrows.filter (·.1 != Address.HeapCell h) }.without_padding (.HeapCell h)).set_entry
        (.HeapCell h) .Dead).Grows :=
    modify_grows fun m => .trans (.of_eq fun a => by rw [without_padding_entry]; cases a <;> rfl)
      (.set_entry _ _ _ fun _ => rfl)
  grows <;> exact ends

theorem free_block_grows (p : Pointer) : (free_block p).Grows := by
  unfold free_block; grows <;> exact free_cell_grows _ _

theorem then_always_grows {a b : Act Unit} (ha : a.Grows) (hb : b.Grows) : (then_always a b).Grows := by
  refine ⟨fun m => ?_⟩
  have first := ha.later m
  simp only [then_always]
  cases h : a m with
  | mk o m₁ =>
    rw [h] at first
    have both := first.trans (hb.later m₁)
    cases o with
    | ResPanic r =>
      cases h' : b m₁ with
      | mk o' m₂ => rw [h'] at both; cases o' <;> simpa [h'] using both
    | ResVal => exact both
    | _ => exact first

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | exact free_cell_grows _ _ | exact free_block_grows _ | apply then_always_grows)

theorem release_weak_grows (h : Nat) (tag : Tag) : (release_weak h tag).Grows := by
  have weak : (modify_mem fun m => { m with rc_weak := m.rc_weak.erase h }).Grows :=
    modify_same fun m a => by cases a <;> rfl
  have dead : (modify_mem fun m => { m with dying := m.dying.erase h }).Grows :=
    modify_same fun m a => by cases a <;> rfl
  unfold release_weak
  grows <;> first | exact weak | exact dead

theorem release_last_grows (h : Nat) (tag : Tag) {a : Act Unit} (ha : a.Grows) : (release_last h tag a).Grows := by
  have dying : (modify_mem fun m => { m with dying := h :: m.dying, rc_weak := h :: m.rc_weak }).Grows :=
    modify_same fun m a => by cases a <;> rfl
  unfold release_last
  grows <;> first | exact dying | exact ha | exact release_weak_grows _ _

theorem end_guard_grows (m : Mut) (p : Pointer) : (end_guard m p).Grows := by
  unfold end_guard
  
  grows
  all_goals first | exact read_place_grows _ | exact write_place_grows _ _

theorem drop_at_grows {d : Dropper} (hd : d.Grows) : ∀ k p, (drop_at d k p).Grows
  | 0, _ => emit_grows _
  | k + 1, p => by
    have ih := drop_at_grows hd k
    have count : ∀ h, (modify_mem fun m => { m with rc_extra := m.rc_extra.erase h }).Grows := fun h =>
      modify_same fun m a => by cases a <;> rfl
    simp only [drop_at]
    repeat with_reducible first
      | grows_step | intro _ | exact ih _ | exact count _ | exact release_last_grows _ _ (ih _)
      | exact release_weak_grows _ _ | exact end_guard_grows _ _ | exact hd.user _ _ ‹_› _
      | refine hd.lend _ _ fun _ => ?_

theorem drop_place_grows {d : Dropper} (hd : d.Grows) (p : Pointer) : (drop_place d p).Grows := by
  unfold drop_place; grows; exact drop_at_grows hd _ _

theorem retire_slot_grows (i : Nat) : (retire_slot i).Grows := by
  refine ⟨fun m => ?_⟩
  constructor <;> intro a h <;> rw [retire_slot_entry] <;> split <;> simp_all

theorem cleanup_slot_grows {d : Dropper} (hd : d.Grows) (i : Nat) : (cleanup_slot d i).Grows := by
  unfold cleanup_slot; grows <;> first | exact drop_place_grows hd _ | exact retire_slot_grows _

theorem cleanup_slots_grows {d : Dropper} (hd : d.Grows) : ∀ is, (cleanup_slots d is).Grows
  | [] => pure_grows _
  | i :: is => then_always_grows (cleanup_slot_grows hd i) (cleanup_slots_grows hd is)

theorem after_later {α : Type} {c : Act Unit} (hc : c.Grows) (r : Outcome α) (m : Mem) : m.Later (after c r m).2 := by
  have := hc.later m
  simp only [after]
  split <;> rename_i h <;> rw [h] at this <;> exact this

theorem after_grows {α : Type} {c : Act Unit} (hc : c.Grows) (r : Outcome α) : (after c r).Grows :=
  ⟨after_later hc r⟩

theorem local_scope_grows {α : Type} {d : Dropper} {a : Act α} (hd : d.Grows) (ha : a.Grows) :
    (local_scope d a).Grows := by
  refine ⟨fun m => (ha.later m).trans ?_⟩
  simp only [local_scope]
  cases a m with | mk o m₁ => ?_
  cases o
  case ResTimeout | ResStuck => exact .refl _
  all_goals
    refine after_later ?_ _ _
    unfold cleanup_from
    exact bind_grows (look_grows _) fun _ => cleanup_slots_grows hd _

theorem let_scope_grows {α : Type} {d : Dropper} {vars : α → List Nat} {a : Act α} (hd : d.Grows) (ha : a.Grows) :
    (let_scope d vars a).Grows := by
  refine ⟨fun m => (ha.later m).trans ?_⟩
  simp only [let_scope]
  cases a m with | mk o m₁ => ?_
  cases o
  case ResTimeout | ResStuck => exact .refl _
  all_goals exact .trans (.of_eq fun a => by cases a <;> rfl) (after_later (cleanup_slots_grows hd _) _ _)

theorem discard_grows {d : Dropper} (hd : d.Grows) (v : Val) : (discard d v).Grows := by
  unfold discard; grows; exact cleanup_slot_grows hd _

theorem holding_grows {α : Type} {d : Dropper} {a : Act α} (hd : d.Grows) (v : Val) (ha : a.Grows) :
    (holding d v a).Grows := by
  refine ⟨fun m => (ha.later m).trans ?_⟩
  simp only [holding]
  cases a m with | mk o m₁ => ?_
  cases o <;> first | exact .refl _ | exact after_later (discard_grows hd v) _ _

theorem assign_place_grows {d : Dropper} (hd : d.Grows) (p : Pointer) (v : Val) : (assign_place d p v).Grows := by
  unfold assign_place; exact bind_grows (holding_grows hd _ (drop_place_grows hd _)) fun _ => write_place_grows _ _

/-! ## The end of a call, and addresses -/

theorem end_guards_grows : ∀ gs, (end_guards gs).Grows
  | [] => pure_grows _
  | (a, tag) :: rest => by
    unfold end_guards
    refine set_mem_grows_of fun m => ?_
    have next := end_guards_grows rest
    cases h : m.borrows.lookup a with
    | none => exact (bind_grows (pure_grows ()) fun _ => next).later m
    | some bs =>
      cases h' : bs.end_call m.active (m.exposed_tags a) tag with
      | none => simpa [h', require_v, bind_v] using Mem.Later.refl m
      | some bs => simpa [h', require_v, bind_v, set_mem] using
          Mem.Later.trans (Mem.Later.of_eq fun a => by cases a <;> rfl) (next.later _)

theorem guarded_call_grows {α : Type} {a : Act α} (ha : a.Grows) : (guarded_call a).Grows := by
  refine ⟨fun m => ?_⟩
  have first : m.Later (a { m with guarded := [] }).2 := .trans (.of_eq fun a => by cases a <;> rfl) (ha.later _)
  simp only [guarded_call]
  cases h : a { m with guarded := [] } with | mk o m₁ => ?_
  rw [h] at first
  cases o
  case ResTimeout | ResStuck => exact first
  all_goals exact first.trans (.trans (.of_eq fun a => by cases a <;> rfl) (after_later (end_guards_grows _) _ _))

theorem address_number_grows (p : Pointer) : (address_number p).Grows := by unfold address_number; grows
theorem function_cell_grows (v : Val) : (function_cell v).Grows := by unfold function_cell; grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | exact address_number_grows _ | exact function_cell_grows _ | apply guarded_call_grows)

theorem expose_pointer_grows (p : Pointer) : (expose_pointer p).Grows := by
  unfold expose_pointer; grows
  exact modify_same fun m a => by cases a <;> rfl

theorem from_exposed_grows (t : Ty) (n : Nat) (length : Option Nat) : (from_exposed t n length).Grows := by unfold from_exposed; grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | exact expose_pointer_grows _ | exact from_exposed_grows _ _ _)

/-! ## Copies of a storage -/

theorem read_raw_grows (p : Pointer) : (read_raw p).Grows := by unfold read_raw; grows
theorem copy_padding_grows (a b : Address) : (modify_mem (·.copy_padding a b)).Grows := by
  refine modify_same fun m x => ?_
  unfold Mem.copy_padding
  split <;> cases x <;> rfl
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact copy_padding_grows _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact read_raw_grows _)
theorem write_bytes_grows (a : Address) (o : Int) (bs : List AByte) : (modify_mem (·.write_bytes a o bs)).Grows :=
  modify_grows fun m => .write_bytes m a o bs
theorem load_bytes_grows (p : Pointer) : (load_bytes p).Grows := by unfold load_bytes; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | exact write_bytes_grows _ _ _ | exact load_bytes_grows _)
theorem copy_cell_grows (c : Bool) (t : Ty) (p : Pointer) : (copy_cell c t p).Grows := by unfold copy_cell; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact copy_cell_grows _ _ _)

/-! ## Clone -/

theorem clone_at_grows {user : AdtId → Option (Pointer → Act Val)} (hu : ∀ c run, user c = some run → ∀ p, (run p).Grows) :
    ∀ k p v, (clone_at user k p v).Grows
  | 0, _, _ => emit_grows _
  | k + 1, p, v => by
    have ih := clone_at_grows hu k
    have weak : ∀ h, (modify_mem fun m => { m with rc_weak := h :: m.rc_weak }).Grows := fun h =>
      modify_same fun m a => by cases a <;> rfl
    simp only [clone_at]
    grows
    all_goals with_reducible first | exact ih _ _ | exact weak _ | exact copy_cell_grows _ _ _ | exact hu _ _ ‹_› _

end RustLight
