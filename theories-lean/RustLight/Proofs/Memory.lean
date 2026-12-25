import RustLight.Semantics.Memory

/-!
# Properties of memory

The main lemmas of `RL_Stack_Props.thy`:

* nothing can be done with storage that has ended (`dead_access`);
* a new slot is a new one, and changes no other (`alloc_slot_entry`);
* what is written is read back (`peek_write`), nothing else changes
  (`write_entry`), and what was moved cannot be read (`read_after_move`);
* the end of a slot ends this slot only (`retire_slot_entry`).

That no program brings back storage that has ended is in `Proofs/Evaluator.lean`.
-/

namespace RustSource

/-! ## Entries -/

@[simp] theorem slot_value_value_slot (v : Val) : slot_value (value_slot v) = some v := by
  cases v <;> rfl

theorem entry_set_entry (m : Mem) (a b : Address) (s : SlotState) :
    (m.set_entry a s).entry b = if b = a ∧ (m.entry a).isSome then some s else m.entry b := by
  cases a <;> cases b <;>
    simp [Mem.set_entry, Mem.entry, Array.getElem?_setIfInBounds] <;> grind

theorem live_iff (m : Mem) (a : Address) :
    m.live a = true ↔ ∃ s, m.entry a = some s ∧ s ≠ .Dead := by
  simp only [Mem.live, Mem.root_value]
  cases h : m.entry a with
  | none => simp
  | some s => cases s <;> simp [slot_value]

theorem root_value_dead {m : Mem} {a : Address} (h : m.entry a = some .Dead) : m.root_value a = none := by
  simp [Mem.root_value, h, slot_value]

/-- `allocation_preserves_dead`: a new slot changes no other, and is not one that
has been there before. -/
theorem alloc_slot_entry {m m' : Mem} {s : SlotState} {p : Pointer} (h : alloc_slot s m = (.ResVal p, m')) :
    m'.entry p.root = some s ∧ m.entry p.root = none ∧
      ∀ a, (m.entry a).isSome → m'.entry a = m.entry a := by
  simp only [alloc_slot, Prod.mk.injEq, Outcome.ResVal.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨by simp [Mem.entry], by simp [Mem.entry], ?_⟩
  intro a
  cases a <;> simp [Mem.entry, Array.getElem?_push] <;> grind

/-! ## Actions, step by step -/

@[simp] theorem bind_eq {α β : Type} (a : Act α) (f : α → Act β) : (a >>= f) = bind_v a f := rfl
@[simp] theorem pure_eq {α : Type} (x : α) (m : Mem) : (pure x : Act α) m = (.ResVal x, m) := rfl
@[simp] theorem emit_eq {α : Type} (r : Outcome α) (m : Mem) : emit r m = (r, m) := rfl
@[simp] theorem stuck_eq {α : Type} (w : Fault) (m : Mem) : (stuck w : Act α) m = (.ResStuck w, m) := rfl
@[simp] theorem look_eq {α : Type} (f : Mem → α) (m : Mem) : look f m = (.ResVal (f m), m) := rfl
@[simp] theorem modify_eq (f : Mem → Mem) (m : Mem) : modify_mem f m = (.ResVal (), f m) := rfl

/-! ## Storage that has ended -/

/-- `dead_access`, `dead_heap_access`: nothing can be done with dead storage. The
pointers to it are known to be dangling, whatever has been allocated since. -/
theorem dead_access {m : Mem} {p : Pointer} (h : m.entry p.root = some .Dead) (v : Val) :
    peek_place p m = (.ResStuck .Dangling, m) ∧ read_place p m = (.ResStuck .Dangling, m) ∧
      write_place p v m = (.ResStuck .Dangling, m) ∧ move_place p m = (.ResStuck .Dangling, m) := by
  have peek : peek_place p m = (.ResStuck .Dangling, m) := by
    simp [peek_place, Mem.peek, Mem.why, root_value_dead h]
  have read : read_place p m = (.ResStuck .Dangling, m) := by simp [read_place, bind_v, peek]
  exact ⟨peek, read, by simp [write_place, bind_v, peek], by simp [move_place, bind_v, read]⟩

/-! ## Read and write -/

theorem lookup_replace (n : SymId) (v : Val) (fs : List (SymId × Val)) (h : (fs.lookup n).isSome) :
    (fs.map fun f => if f.1 = n then (f.1, v) else f).lookup n = some v := by
  induction fs with
  | nil => simp at h
  | cons f fs ih =>
    obtain ⟨k, w⟩ := f
    by_cases e : k = n
    · subst e; simp
    · have e' : (n == k) = false := by simpa using fun x => e x.symm
      simpa [e, List.lookup_cons, e'] using ih (by simpa [List.lookup_cons, e'] using h)

/-- What `replace_field` puts in a part is found there. (The state of a `RefCell`
is left out: an integer of another type does not keep its type there.) -/
theorem field_value_replace_field {v w : Val} {f : Member} {x : Val} (h : replace_field v f x = some w)
    (d : (field_value v f).isSome) (cell : ∀ n u, v = .VRefCell n u → f ≠ .TupleIdx 0) :
    field_value w f = some x := by
  unfold replace_field at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [field_value] at d ⊢
  case h_1 | h_2 =>
    simp only [Option.isSome_iff_exists, List.getElem?_eq_some_iff] at d
    obtain ⟨_, lt, _⟩ := d
    simp [lt]
  case h_3 | h_4 => exact lookup_replace _ _ _ d
  case h_7 => exact absurd rfl (cell _ _ rfl)

/-- The path does not lead to the state of a `RefCell`. -/
def no_state : List Member → Val → Prop
  | [], _ => True
  | f :: fs, v => (∀ n u, v = .VRefCell n u → f ≠ .TupleIdx 0) ∧ ∀ x, field_value v f = some x → no_state fs x

/-- What `replace_at` puts at a path is found there. -/
theorem project_replace_at : ∀ (ps : List Member) (old v new : Val), no_state ps old →
    replace_at ps old v = some new → project_value ps new = some v
  | [], _, _, _, _, h => by simpa [replace_at, project_value] using h.symm
  | f :: fs, old, v, new, no, h => by
    simp only [replace_at, bind, Option.bind_eq_some_iff] at h
    obtain ⟨child, hc, x, hx, hr⟩ := h
    have := field_value_replace_field hr (by simp [hc]) no.1
    simp [project_value, this, project_replace_at fs child v x (no.2 child hc) hx]

/-- A write changes no other entry. -/
theorem write_entry (m : Mem) (p : Pointer) (v : Val) {a : Address} (h : a ≠ p.root) :
    (m.write p v).entry a = m.entry a := by
  simp only [Mem.write]
  split
  · simp [entry_set_entry, h]
  · rfl

/-- A write is read back: `write_reinitializes`, at any path. -/
theorem peek_write {m : Mem} {p : Pointer} {old v new : Val} (r : m.root_value p.root = some old)
    (e : p.elems = none) (no : no_state p.path old) (h : replace_at p.path old v = some new) :
    (m.write p v).peek p = some v := by
  have there : (m.entry p.root).isSome := by
    simp only [Mem.root_value, Option.bind_eq_some_iff] at r
    obtain ⟨s, hs, _⟩ := r
    simp [hs]
  have w : m.write p v = m.set_entry p.root (value_slot new) := by simp [Mem.write, r, replace_target, e, h]
  simp [w, Mem.peek, Mem.root_value, entry_set_entry, there, e, project_replace_at _ _ _ _ no h]

/-- An access changes the borrows only. -/
theorem access_root_value {a : Access} {p : Pointer} {m m' : Mem} (h : access a p m = (.ResVal (), m')) (b : Address) :
    m'.root_value b = m.root_value b := by
  have same : ∀ m₁, m.access a p = some m₁ → m₁.root_value b = m.root_value b := by
    intro m₁ h₁
    simp only [Mem.access] at h₁
    split at h₁
    · simp at h₁; rw [h₁]
    · split at h₁
      · split at h₁ <;> simp at h₁; rw [h₁]
      · simp only [Option.map_eq_some_iff] at h₁
        obtain ⟨_, _, rfl⟩ := h₁
        cases b <;> rfl
  simp only [access, bind_eq, bind_v, get_mem] at h
  cases hm : m.access a p with
  | none => simp [hm, require_v] at h
  | some m₁ =>
    simp only [hm, require_v, pure_eq, set_mem, Prod.mk.injEq, true_and] at h
    exact h ▸ same m₁ hm

/-- What a read gives was there, and is whole; no value changes. -/
theorem read_place_eq {m m' : Mem} {p : Pointer} {v : Val} (h : read_place p m = (.ResVal v, m')) :
    m.peek p = some v ∧ intact v = true ∧ ∀ b, m'.root_value b = m.root_value b := by
  simp only [read_place, bind_eq, bind_v, peek_place] at h
  cases hp : m.peek p with
  | none => simp [hp] at h
  | some u =>
    simp only [hp] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i whole
        simp only [bind_v] at h
        split at h <;> simp at h
        rename_i m₁ ha
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, by simpa using whole, access_root_value ha⟩

/-- `second_move_is_stuck`: what was moved out of a place cannot be read. -/
theorem read_after_move {m m' : Mem} {p : Pointer} {old v new : Val} (r : m.root_value p.root = some old)
    (e : p.elems = none) (no : no_state p.path old) (h : replace_at p.path old .VHole = some new)
    (mv : move_place p m = (.ResVal v, m')) : (read_place p m').1 = .ResStuck .Uninit := by
  simp only [move_place, bind_eq, bind_v] at mv
  cases hr : read_place p m with
  | mk o m₁ =>
    cases o <;> simp [hr] at mv
    obtain ⟨rfl, rfl⟩ := mv
    have peek := peek_write (m := m₁) ((read_place_eq hr).2.2 _ ▸ r) e no h
    simp [read_place, bind_v, peek_place, peek, Pointer.behind, e, intact]

/-! ## The end of a slot -/

/-- The end of a slot ends this slot, and changes no other. -/
theorem retire_slot_entry (i : Nat) (m : Mem) (a : Address) :
    (retire_slot i m).2.entry a =
      if a = .StackSlot i ∧ (m.entry a).isSome then some .Dead else m.entry a := by
  simp only [retire_slot, entry_set_entry]
  have : ∀ a, Mem.entry { m with
      open_slots := m.open_slots.erase i
      borrows := if m.borrows.isEmpty then [] else m.borrows.filter (·.1 != .StackSlot i) } a = m.entry a := by
    intro a; cases a <;> rfl
  rw [this, this]
  by_cases h : a = .StackSlot i <;> simp [h]

end RustSource
