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

namespace RustSource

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

/-- An entry may change, but not one that is dead, unless it stays so. -/
theorem Mem.Later.set_entry (m : Mem) (a : Address) (s : SlotState) (h : m.entry a = some .Dead → s = .Dead) :
    m.Later (m.set_entry a s) := by
  constructor <;> intro b hb <;> rw [entry_set_entry] <;> split
  · rename_i e; exact congrArg some (h (e.1 ▸ hb))
  · exact hb
  · rfl
  · exact hb

theorem Mem.Later.write (m : Mem) (p : Pointer) (v : Val) : m.Later (m.write p v) := by
  simp only [Mem.write]
  split
  · rename_i x hx
    refine .set_entry _ _ _ fun d => ?_
    simp [root_value_dead d] at hx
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

theorem alloc_slot_grows (s : SlotState) : (alloc_slot s).Grows := by
  refine ⟨fun m => ?_⟩
  constructor <;> intro a h <;> cases a <;> simp [alloc_slot, Mem.entry, Array.getElem?_push] at * <;> grind

theorem alloc_temp_grows (ext : Bool) (v : Val) : (alloc_temp ext v).Grows := by
  refine ⟨fun m => ?_⟩
  constructor <;> intro a h <;> cases a <;> simp [alloc_temp, Mem.entry, Array.getElem?_push] at * <;> grind

theorem alloc_heap_grows (s : SlotState) : (alloc_heap s).Grows := by
  refine ⟨fun m => ?_⟩
  constructor <;> intro a h <;> cases a <;> simp [alloc_heap, Mem.entry, Array.getElem?_push] at * <;> grind

theorem alloc_static_grows (v : Val) (w : Bool) : (alloc_static v w).Grows := by
  refine ⟨fun m => ?_⟩
  constructor <;> intro a h <;> cases a <;> simp [alloc_static, Mem.entry, Array.getElem?_push] at * <;> grind

theorem next_slot_grows : next_slot.Grows := look_grows _

theorem may_write_grows (a : Address) : (may_write a).Grows := look_grows _

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | exact alloc_slot_grows _ | exact alloc_temp_grows _ _ | exact alloc_heap_grows _ | exact alloc_static_grows _ _
  | exact next_slot_grows | exact may_write_grows _)

theorem access_same {m m' : Mem} {a : Access} {p : Pointer} (h : m.access a p = some m') (b : Address) :
    m'.entry b = m.entry b := by
  simp only [Mem.access] at h
  split at h
  · simp at h; rw [h]
  · split at h
    · split at h <;> simp at h; rw [h]
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      cases b <;> rfl

theorem access_grows (a : Access) (p : Pointer) : (access a p).Grows := by
  refine ⟨fun m => ?_⟩
  simp only [access, bind_eq, bind_v, get_mem]
  cases h : m.access a p with
  | none => exact .refl m
  | some m₁ => exact .of_eq (access_same h)

theorem peek_place_grows (p : Pointer) : (peek_place p).Grows := by
  refine ⟨fun m => ?_⟩; simp only [peek_place]; split <;> exact .refl m

theorem write_grows (p : Pointer) (v : Val) : (modify_mem (·.write p v)).Grows :=
  modify_grows fun m => .write m p v

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | exact access_grows _ _ | exact peek_place_grows _ | exact write_grows _ _)

theorem read_place_grows (p : Pointer) : (read_place p).Grows := by
  unfold read_place; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact read_place_grows _)

theorem write_place_grows (p : Pointer) (v : Val) : (write_place p v).Grows := by
  unfold write_place; grows

theorem move_place_grows (p : Pointer) : (move_place p).Grows := by
  unfold move_place; grows

theorem follow_grows (v : Val) : (follow v).Grows := by unfold follow; grows

theorem reborrow_grows (m : Mut) (g : Option Guard) (ps : List (List Member × Bool)) (p : Pointer) :
    (reborrow m g ps p).Grows := by
  unfold reborrow
  refine bind_grows (peek_place_grows p) fun _ => ⟨fun s => ?_⟩
  simp only [bind_eq, bind_v, get_mem]
  split
  · exact .refl s
  · generalize Borrows.reborrow _ _ _ _ _ _ _ = r
    cases r <;> split <;> exact .of_eq fun a => by cases a <;> rfl

theorem retain_rc_grows (h : Nat) : (retain_rc h).Grows := by
  refine ⟨fun m => ?_⟩
  simp only [retain_rc, bind_eq, bind_v, get_mem]
  split <;> exact .of_eq fun a => by cases a <;> rfl

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible first
  | exact write_place_grows _ _ | exact move_place_grows _ | exact follow_grows _
  | exact reborrow_grows _ _ _ _ | exact retain_rc_grows _)

/-! ## Drop and the end of scopes -/

/-- The `Drop` implementations only go forward. -/
abbrev Dropper.Grows (d : Dropper) : Prop := ∀ c run, d.user c = some run → ∀ p, (run p).Grows

theorem free_cell_grows (h : Nat) (tag : Tag) : (free_cell h tag).Grows := by
  unfold free_cell
  have ends : (modify_mem fun m =>
      { m with borrows := m.borrows.filter (·.1 != Address.HeapCell h) }.set_entry (.HeapCell h) .Dead).Grows :=
    modify_grows fun m => .trans (.of_eq fun a => by cases a <;> rfl) (.set_entry _ _ _ fun _ => rfl)
  grows <;> exact ends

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
  | exact free_cell_grows _ _ | apply then_always_grows)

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
    have dying : ∀ h, (modify_mem fun m => { m with dying := h :: m.dying }).Grows := fun h =>
      modify_same fun m a => by cases a <;> rfl
    have dead : ∀ h, (modify_mem fun m => { m with dying := m.dying.erase h }).Grows := fun h =>
      modify_same fun m a => by cases a <;> rfl
    have weak : ∀ h, (modify_mem fun m => { m with rc_weak := m.rc_weak.erase h }).Grows := fun h =>
      modify_same fun m a => by cases a <;> rfl
    simp only [drop_at]
    grows
    all_goals with_reducible first
      | exact ih _ | exact count _ | exact dying _ | exact dead _ | exact weak _ | exact end_guard_grows _ _
      | exact hd _ _ ‹_› _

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

theorem clone_at_grows {user : AdtId → Option (Pointer → Act Val)} (hu : ∀ c run, user c = some run → ∀ p, (run p).Grows) :
    ∀ k p v, (clone_at user k p v).Grows
  | 0, _, _ => emit_grows _
  | k + 1, p, v => by
    have ih := clone_at_grows hu k
    have weak : ∀ h, (modify_mem fun m => { m with rc_weak := h :: m.rc_weak }).Grows := fun h =>
      modify_same fun m a => by cases a <;> rfl
    simp only [clone_at]
    grows
    all_goals with_reducible first | exact ih _ _ | exact weak _ | exact hu _ _ ‹_› _

end RustSource
