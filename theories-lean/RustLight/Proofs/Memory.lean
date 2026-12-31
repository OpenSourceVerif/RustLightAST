import RustLight.Semantics.Memory

/-!
# Properties of memory

The main lemmas of `RL_Stack_Props.thy`:

* nothing can be done with storage that has ended, also not through a pointer that was
  cast (`dead_access`);
* a new slot is a new one, and changes no other (`alloc_slot_entry`);
* what is written is read back (`peek_write`), nothing else changes
  (`write_entry`), and what was moved is not there (`peek_after_move`);
* a read changes no storage (`read_place_eq`), nor does asking for an address
  (`with_address_entry`);
* the end of a slot ends this slot only (`retire_slot_entry`).

The bytes of values are in `Proofs/Bytes.lean`.

That no program brings back storage that has ended is in `Proofs/Evaluator.lean`.
-/

namespace RustLight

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

/-! ## Actions, step by step -/

@[simp] theorem bind_eq {α β : Type} (a : Act α) (f : α → Act β) : (a >>= f) = bind_v a f := rfl
@[simp] theorem pure_eq {α : Type} (x : α) (m : Mem) : (pure x : Act α) m = (.ResVal x, m) := rfl
@[simp] theorem emit_eq {α : Type} (r : Outcome α) (m : Mem) : emit r m = (r, m) := rfl
@[simp] theorem stuck_eq {α : Type} (w : Fault) (m : Mem) : (stuck w : Act α) m = (.ResStuck w, m) := rfl
@[simp] theorem look_eq {α : Type} (f : Mem → α) (m : Mem) : look f m = (.ResVal (f m), m) := rfl
@[simp] theorem modify_eq (f : Mem → Mem) (m : Mem) : modify_mem f m = (.ResVal (), f m) := rfl

theorem bind_v_value {α β : Type} {a : Act α} {f : α → Act β} {m m' : Mem} {y : β}
    (h : bind_v a f m = (.ResVal y, m')) : ∃ x m₁, a m = (.ResVal x, m₁) ∧ f x m₁ = (.ResVal y, m') := by
  simp only [bind_v] at h
  cases ha : a m with | mk o m₁ => cases o <;> simp [ha] at h; exact ⟨_, _, rfl, h⟩

/-! ## Changes that touch no storage -/

/-- Every storage of `m` is in `m'` as it was. There may be new ones. -/
def Mem.Keeps (m m' : Mem) : Prop := ∀ a, (m.entry a).isSome → m'.entry a = m.entry a

theorem Mem.Keeps.refl (m : Mem) : m.Keeps m := fun _ _ => rfl

theorem Mem.Keeps.trans {a b c : Mem} (x : a.Keeps b) (y : b.Keeps c) : a.Keeps c := fun p h => by
  rw [y p (by rw [x p h]; exact h), x p h]

theorem Mem.Keeps.of_eq {m m' : Mem} (h : ∀ a, m'.entry a = m.entry a) : m.Keeps m' := fun a _ => h a

theorem Mem.Keeps.root_value {m m' : Mem} (k : m.Keeps m') {a : Address} {v : Val} (h : m.root_value a = some v) :
    m'.root_value a = some v := by
  have : (m.entry a).isSome := by
    simp only [Mem.root_value, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, _⟩ := h
    simp [hs]
  simpa [Mem.root_value, k a this] using h

theorem set_block_entry (m : Mem) (a : Address) (x : Block) (b : Address) : (m.set_block a x).entry b = m.entry b := by
  cases a <;> cases b <;> rfl

/-- An address changes no storage. -/
theorem with_address_entry (m : Mem) (a b : Address) : (m.with_address a).entry b = m.entry b := by
  unfold Mem.with_address
  split
  · rfl
  · split
    · rfl
    · dsimp only
      split
      · exact set_block_entry m a _ b
      · rw [← set_block_entry m a _ b]
        cases b <;> rfl

theorem without_padding_entry (m : Mem) (a : Address) (r : Option (Nat × Nat)) (b : Address) :
    (m.without_padding a r).entry b = m.entry b := by
  unfold Mem.without_padding
  split
  · rfl
  · cases b <;> rfl

theorem without_padding_root_value (m : Mem) (a : Address) (r : Option (Nat × Nat)) (b : Address) :
    (m.without_padding a r).root_value b = m.root_value b := by
  simp [Mem.root_value, without_padding_entry]

/-- The address of a function is a new cell, or one that was there. -/
theorem Mem.Keeps.with_function (m : Mem) (v : Val) : m.Keeps (m.with_function v) := by
  unfold Mem.with_function
  split
  · exact .refl m
  · intro a h
    cases a <;> simp [Mem.entry, Array.getElem?_push] at * <;> grind

theorem Mem.Keeps.with_cell (m : Mem) (v : Val) : m.Keeps (m.with_cell v) := by
  unfold Mem.with_cell
  split
  · exact .with_function _ _
  · exact .with_function _ _
  · exact .refl m

/-- So is the storage of a string literal. -/
theorem Mem.Keeps.with_literal (m : Mem) (bs : Bytes) : m.Keeps (m.with_literal bs) := by
  unfold Mem.with_literal
  split
  · exact .refl m
  · intro a h
    cases a <;> simp [Mem.entry, Array.getElem?_push] at * <;> grind

theorem Mem.Keeps.with_addresses (m : Mem) (bs : List AByte) : m.Keeps (m.with_addresses bs) := by
  unfold Mem.with_addresses
  induction bs generalizing m with
  | nil => exact .refl m
  | cons b bs ih =>
    rw [List.foldl_cons]
    refine Keeps.trans ?_ (ih _)
    dsimp only
    have both : ∀ (m' : Mem) (p : Option Pointer), m.Keeps m' →
        m.Keeps (match p with | some p => m'.with_address p.root | none => m') := by
      intro m' p h; cases p
      · exact h
      · exact h.trans (.of_eq (with_address_entry _ _))
    split <;> first | exact both _ _ (.with_cell _ _) | exact .refl m

theorem Mem.Keeps.before_view (m : Mem) (p : Pointer) : m.Keeps (m.before_view p) := by
  unfold Mem.before_view
  split
  · exact .refl m
  · exact .with_addresses _ _

@[simp] theorem before_view_none (m : Mem) {p : Pointer} (h : p.view = none) : m.before_view p = m := by
  simp [Mem.before_view, h]

/-! ## Storage that has ended -/

theorem bytes_dead {m : Mem} {a : Address} (h : m.root_value a = none) (o : Int) (n : Nat) : m.bytes a o n = none := by
  simp [Mem.bytes, h]

theorem before_view_dead {m : Mem} {p : Pointer} (h : m.root_value p.root = none) : m.before_view p = m := by
  unfold Mem.before_view
  split
  · rfl
  · have : ∀ x : Option Nat, x.bind (m.bytes p.root ‹View›.offset) = none := by
      intro x; cases x <;> simp [bytes_dead h]
    simp [this, Mem.with_addresses]

theorem peek_dead {m : Mem} {p : Pointer} (h : m.root_value p.root = none) : m.peek p = none := by
  have : ∀ r, m.base_with r p = none := by
    intro r
    unfold Mem.base_with
    split
    · exact h
    · cases size_of m.ge ‹View›.ty <;> simp [bytes_dead h]
  simp [Mem.peek, this]

/-- `dead_access`, `dead_heap_access`: nothing can be done with dead storage. The
pointers to it are known to be dangling, whatever has been allocated since, and as
whatever type they see it. (Where nothing had been allocated, or for a pointer made from a
number, there is no storage: `Mem.gone`.) A
static never ends, so what is dead may be written. -/
theorem dead_access {m : Mem} {p : Pointer} (h : m.entry p.root = some .Dead) (v : Val)
    (w : ∀ n, p.root ≠ .StaticCell n) :
    peek_place p m = (.ResStuck (m.gone p), m) ∧ read_place p m = (.ResStuck (m.gone p), m) ∧
      write_place p v m = (.ResStuck (m.gone p), m) ∧ move_place p m = (.ResStuck (m.gone p), m) := by
  have dead := root_value_dead h
  have why : m.why p = m.gone p := by
    simp [Mem.why, Mem.live, dead]
  have peek : peek_place p m = (.ResStuck (m.gone p), m) := by
    have : m.why_not p = m.gone p := by
      simp only [Mem.why_not, why]
      unfold Mem.gone
      split <;> rfl
    simp [peek_place, before_view_dead dead, peek_dead dead, this]
  have read : read_place p m = (.ResStuck (m.gone p), m) := by simp [read_place, bind_v, peek]
  have write : may_write p m = (.ResVal true, m) := by
    unfold may_write look
    cases r : p.root with
    | StaticCell n => exact absurd r (w n)
    | _ => rfl
  exact ⟨peek, read, by simp [write_place, bind_v, write, peek], by simp [move_place, bind_v, read]⟩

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
  case h_8 => exact absurd rfl (cell _ _ rfl)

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

theorem turn_borrows_entry (m : Mem) (r : Address) (c : Change) (a : Address) : (m.turn_borrows r c).entry a = m.entry a := by
  unfold Mem.turn_borrows
  split
  · cases a <;> rfl
  · rfl

theorem turn_borrows_root_value (m : Mem) (r : Address) (c : Change) (a : Address) :
    (m.turn_borrows r c).root_value a = m.root_value a := by
  simp [Mem.root_value, turn_borrows_entry]

/-- A write to bytes changes no other entry. -/
theorem write_bytes_entry (m : Mem) (r : Address) (o : Int) (bs : List AByte) {a : Address} (h : a ≠ r) :
    (m.write_bytes r o bs).entry a = m.entry a := by
  unfold Mem.write_bytes
  split
  · rfl
  · rename_i c _
    have : (((m.turn_borrows r c).without_padding r (some (c.start, c.size))).set_entry r (value_slot c.value)).entry a =
        m.entry a := by
      simp [entry_set_entry, h, without_padding_entry, turn_borrows_entry]
    unfold Mem.apply
    split
    · rfl
    · dsimp only
      split
      · exact this
      · rw [← this]; cases a <;> rfl

theorem sorted_out_entry (m : Mem) (r : Address) (t : Ty) (s : SlotState) {a : Address} (h : a ≠ r) :
    (m.sorted_out r t s).entry a = m.entry a := by
  unfold Mem.sorted_out
  split
  · split
    · split
      · exact write_bytes_entry _ _ _ _ h
      · rfl
    · rfl
  · rfl

theorem sorted_out_plain (m : Mem) (r : Address) (t : Ty) {s : SlotState} (h : ∀ v, s = .Alive v → v.loose = false) :
    m.sorted_out r t s = m := by
  unfold Mem.sorted_out
  split
  · simp [h _ rfl]
  · rfl

/-- `allocation_preserves_dead`: a new slot changes no other, and is not one that
has been there before. It has the value `s`, where a `MaybeUninit` with bytes that are no part of
its value is sorted out. -/
theorem alloc_slot_entry {m m' : Mem} {t : Ty} {s : SlotState} {p : Pointer} (h : alloc_slot t s m = (.ResVal p, m')) :
    ((∀ v, s = .Alive v → v.loose = false) → m'.entry p.root = some s) ∧ m.entry p.root = none ∧
      ∀ a, (m.entry a).isSome → m'.entry a = m.entry a := by
  simp only [alloc_slot, Prod.mk.injEq, Outcome.ResVal.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have new : m.entry (.StackSlot m.stack_slots.size) = none := by simp [Mem.entry]
  refine ⟨fun plain => by rw [sorted_out_plain _ _ _ plain]; simp [Mem.entry], new, fun a there => ?_⟩
  rw [sorted_out_entry _ _ _ _ fun e => by simp [e, new] at there]
  revert there
  cases a <;> simp [Mem.entry, Array.getElem?_push] <;> grind

/-- A write changes no other entry. -/
theorem write_entry (m : Mem) (p : Pointer) (v : Val) {a : Address} (h : a ≠ p.root) :
    (m.write p v).entry a = m.entry a := by
  unfold Mem.write
  split
  · split
    · dsimp only; split <;> simp [entry_set_entry, h, without_padding_entry]
    · rfl
  · split
    · split
      · exact write_bytes_entry _ _ _ _ h
      · rfl
    · rfl

/-- A write is read back: `write_reinitializes`, at any path. -/
theorem peek_write {m : Mem} {p : Pointer} {old v new : Val} (r : m.root_value p.root = some old)
    (plain : v.loose = false) (typed : p.view = none) (e : p.elems = none) (no : no_state p.path old) (h : replace_at p.path old v = some new) :
    (m.write p v).peek p = some v := by
  have there : (m.entry p.root).isSome := by
    simp only [Mem.root_value, Option.bind_eq_some_iff] at r
    obtain ⟨s, hs, _⟩ := r
    simp [hs]
  have w : (m.write p v).root_value p.root = some new := by
    simp only [Mem.write, typed, plain, r, replace_target, e, h, Option.bind_some]
    split <;> simp [Mem.root_value, entry_set_entry, without_padding_entry, there]
  simp [Mem.peek, Mem.base_with, typed, w, e, project_replace_at _ _ _ _ no h]

/-! The bytes of a value do not depend on the borrows. -/

theorem with_address_borrows (m : Mem) (b : List (Address × Borrows)) (a : Address) :
    Mem.with_address { m with borrows := b } a = { m.with_address a with borrows := b } := by
  have : Mem.block { m with borrows := b } a = m.block a := by cases a <;> rfl
  have value : Mem.root_value { m with borrows := b } a = m.root_value a := by cases a <;> rfl
  have e : Mem.extent { m with borrows := b } a = m.extent a := by simp only [Mem.extent, this, value]
  have none_ : Mem.no_block { m with borrows := b } a = m.no_block a := by simp only [Mem.no_block, this]
  unfold Mem.with_address
  rw [this, e]
  split
  · rfl
  · split
    · rfl
    · dsimp only
      rw [none_]
      split <;> cases a <;> rfl

theorem with_function_borrows (m : Mem) (b : List (Address × Borrows)) (v : Val) :
    Mem.with_function { m with borrows := b } v = { m.with_function v with borrows := b } := by
  unfold Mem.with_function
  dsimp only
  split <;> rfl

theorem with_cell_borrows (m : Mem) (b : List (Address × Borrows)) (v : Val) :
    Mem.with_cell { m with borrows := b } v = { m.with_cell v with borrows := b } := by
  unfold Mem.with_cell
  split
  · exact with_function_borrows _ _ _
  · exact with_function_borrows _ _ _
  · rfl

theorem with_addresses_borrows (m : Mem) (b : List (Address × Borrows)) (bs : List AByte) :
    Mem.with_addresses { m with borrows := b } bs = { m.with_addresses bs with borrows := b } := by
  unfold Mem.with_addresses
  induction bs generalizing m with
  | nil => rfl
  | cons x bs ih =>
    rw [List.foldl_cons, List.foldl_cons, ← ih]
    congr 1
    have both : ∀ (n : Mem) (v : Val),
        (match Mem.pointer_of { n with borrows := b } v with
          | some p => Mem.with_address { n with borrows := b } p.root
          | none => { n with borrows := b }) =
        { (match n.pointer_of v with | some p => n.with_address p.root | none => n) with borrows := b } := by
      intro n v
      have : Mem.pointer_of { n with borrows := b } v = n.pointer_of v := rfl
      rw [this]
      cases n.pointer_of v
      · rfl
      · exact with_address_borrows _ _ _
    split <;> first | (simp only [with_cell_borrows]; exact both _ _) | rfl

theorem place_borrows (m : Mem) (b : List (Address × Borrows)) : Mem.place { m with borrows := b } = m.place := rfl

theorem pointer_at_borrows (m : Mem) (b : List (Address × Borrows)) :
    Mem.pointer_at { m with borrows := b } = m.pointer_at := by
  funext a tag t o
  unfold Mem.pointer_at
  rw [place_borrows]
  rfl

theorem slice_at_borrows (m : Mem) (b : List (Address × Borrows)) :
    Mem.slice_at { m with borrows := b } = m.slice_at := by
  funext a tag t o n
  unfold Mem.slice_at
  rw [pointer_at_borrows]

theorem same_bytes_borrows (m : Mem) (b : List (Address × Borrows)) :
    Mem.same_bytes { m with borrows := b } = m.same_bytes := by
  funext p
  unfold Mem.same_bytes
  rw [pointer_at_borrows, slice_at_borrows]
  rfl

theorem reader_borrows (m : Mem) (b : List (Address × Borrows)) : Mem.reader { m with borrows := b } = m.reader := by
  have retype : Mem.retype { m with borrows := b } = m.retype := by
    funext t p
    unfold Mem.retype
    rw [pointer_at_borrows, slice_at_borrows, same_bytes_borrows, place_borrows]
  have of : Mem.pointer_of { m with borrows := b } = m.pointer_of := rfl
  have byte : Mem.pointer_byte { m with borrows := b } = m.pointer_byte := by
    have : Mem.address { m with borrows := b } = m.address := by
      funext p
      unfold Mem.address
      rw [same_bytes_borrows, place_borrows]
      cases p.root <;> rfl
    funext x
    unfold Mem.pointer_byte
    rw [this, of]
  have value : Mem.pointer_value { m with borrows := b } = m.pointer_value := by
    funext t v
    unfold Mem.pointer_value
    have empty : Mem.no_reference { m with borrows := b } = m.no_reference := rfl
    simp only [retype, of, place_borrows, slice_at_borrows, empty]
  unfold Mem.reader Mem.slice_value
  rw [byte, value, slice_at_borrows, of, place_borrows]

theorem decode_borrows (m : Mem) (b : List (Address × Borrows)) (t : Ty) (bs : List AByte) :
    Mem.decode { m with borrows := b } t bs = m.decode t bs := by
  unfold Mem.decode
  rw [reader_borrows]
  rfl

/-- An access changes the borrows only. -/
theorem access_same {m m' : Mem} {a : Access} {p : Pointer} (h : m.access a p = some m') :
    ∃ bs, m' = { m with borrows := bs } := by
  simp only [Mem.access, Mem.access_ways] at h
  split at h
  · simp only [Option.some.injEq] at h; exact ⟨m.borrows, h ▸ rfl⟩
  · split at h
    · split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      exact ⟨m.borrows, h ▸ rfl⟩
    · split at h
      · split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
        exact ⟨m.borrows, h ▸ rfl⟩
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, _, rfl⟩ := h
        exact ⟨_, rfl⟩

theorem read_frozen_same {m m' : Mem} {p : Pointer} (h : m.read_frozen p = some m') :
    ∃ bs, m' = { m with borrows := bs } := by
  simp only [Mem.read_frozen, Mem.access_ways] at h
  split at h
  · simp only [Option.some.injEq] at h; exact ⟨m.borrows, h ▸ rfl⟩
  · split at h
    · simp only [Option.some.injEq] at h; exact ⟨m.borrows, h ▸ rfl⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      exact ⟨_, rfl⟩

theorem access_borrows {a : Access} {p : Pointer} {m m' : Mem} (h : access a p m = (.ResVal (), m')) :
    ∃ bs, m' = { m with borrows := bs } := by
  simp only [access, bind_eq, bind_v, get_mem] at h
  cases hm : m.access a p with
  | none => simp [hm, require_v] at h
  | some m₁ =>
    simp only [hm, require_v, pure_eq] at h
    split at h
    · simp at h
    · simp only [set_mem, Prod.mk.injEq, true_and] at h
      exact h ▸ access_same hm

theorem access_entry {a : Access} {p : Pointer} {m m' : Mem} (h : access a p m = (.ResVal (), m')) (b : Address) :
    m'.entry b = m.entry b := by
  obtain ⟨_, rfl⟩ := access_borrows h
  cases b <;> rfl

/-- An access gives nothing back: it is allowed, or it is a fault. -/
theorem access_result (a : Access) (p : Pointer) (m : Mem) :
    (∃ m', access a p m = (.ResVal (), m')) ∨ ∃ why, access a p m = (.ResStuck why, m) := by
  simp only [access, bind_eq, bind_v, get_mem]
  cases m.access a p with
  | none => exact .inr ⟨_, rfl⟩
  | some _ =>
    simp only [require_v, pure_eq]
    split
    · exact .inr ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩

/-- What `settle` gives is whole, and it changes no storage. -/
theorem settle_eq {m m' : Mem} {t : Ty} {v w : Val} (h : settle t v m = (.ResVal w, m')) :
    flaw w = none ∧ (flaw v = none → w = v) ∧ m.Keeps m' := by
  unfold settle at h
  cases hv : flaw v with
  | none =>
    simp [hv] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hv, fun _ => rfl, .refl _⟩
  | some why =>
    simp only [hv, bind_eq, bind_v, look_eq, modify_eq] at h
    cases hb : m.encode t v with
    | none => simp [hb, require_v] at h
    | some bs =>
      simp only [hb, require_v, pure_eq] at h
      cases hw : flaw ((m.with_addresses bs).decode t bs) with
      | none =>
        simp [hw] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hw, fun n => by simp at n, .with_addresses _ _⟩
      | some _ => simp [hw, bind_v] at h

theorem settle_stuck {m : Mem} {t : Ty} {v : Val} (hv : flaw v ≠ none)
    (h : ∀ bs, m.encode t v = some bs → flaw ((m.with_addresses bs).decode t bs) ≠ none) :
    ∃ why m', settle t v m = (.ResStuck why, m') := by
  unfold settle
  cases hf : flaw v with
  | none => exact absurd hf hv
  | some why =>
    simp only [bind_eq, bind_v, look_eq, modify_eq]
    cases hb : m.encode t v with
    | none => simp [require_v]
    | some bs =>
      simp only [require_v, pure_eq]
      cases hw : flaw ((m.with_addresses bs).decode t bs) with
      | none => exact absurd hw (h bs hb)
      | some _ => simp [bind_v]

theorem with_all_bytes_plain (m : Mem) (p : Pointer) {v : Val} (h : v.has_maybe = false) : m.with_all_bytes p v = v := by
  simp [Mem.with_all_bytes, h]

/-- What a read gives was there and is whole; no storage changes. Something that is not
whole as it is there, such as the bytes of a pointer in the place of a number, may have
been read as another value; and a `MaybeUninit` takes along what is not a part of its value. -/
theorem read_place_eq {m m' : Mem} {p : Pointer} {v : Val} (h : read_place p m = (.ResVal v, m')) :
    flaw v = none ∧ m.Keeps m' ∧ ∃ u, (m.before_view p).peek p = some u ∧ (flaw u = none → u.has_maybe = false → v = u) := by
  obtain ⟨u, m₀, hp, h⟩ := bind_v_value h
  have peek : (m.before_view p).peek p = some u ∧ m.before_view p = m₀ := by
    unfold peek_place at hp
    dsimp only at hp
    split at hp <;> simp at hp
    rename_i h
    exact ⟨hp.1 ▸ h, hp.2⟩
  obtain ⟨_, m₁, ha, h⟩ := bind_v_value h
  obtain ⟨w, _, hw, h⟩ := bind_v_value h
  simp only [look_eq, Prod.mk.injEq, Outcome.ResVal.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  have same := fun plain => with_all_bytes_plain m₁ p (v := u) plain
  have read : flaw v = none ∧ (flaw u = none → u.has_maybe = false → v = u) ∧ m₁.Keeps m' := by
    split at h
    · rename_i whole
      simp only [pure_eq, Prod.mk.injEq, Outcome.ResVal.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simpa using whole, fun _ => same, .refl _⟩
    · obtain ⟨t, _, ht, h⟩ := bind_v_value h
      simp only [target_type, look_eq, Prod.mk.injEq] at ht
      have := settle_eq h
      rw [← ht.2] at this
      exact ⟨this.1, fun f plain => by rw [this.2.1 (by rw [same plain]; exact f), same plain], this.2.2⟩
  exact ⟨read.1, (peek.2 ▸ Mem.Keeps.before_view m p).trans (.trans (.of_eq (access_entry ha)) read.2.2),
    u, peek.1, read.2.1⟩

theorem moved_out_peek (m : Mem) (p : Pointer) {q : Pointer} (typed : q.view = none) : (m.moved_out p).peek q = m.peek q := by
  have root : ∀ a, (m.moved_out p).root_value a = m.root_value a := by
    intro a; unfold Mem.moved_out; split <;> cases a <;> rfl
  simp [Mem.peek, Mem.base_with, typed, root]

/-- What was moved out of a place is not there. -/
theorem peek_after_move {m m' : Mem} {p : Pointer} {old v new : Val} (r : m.root_value p.root = some old)
    (typed : p.view = none) (e : p.elems = none) (no : no_state p.path old) (h : replace_at p.path old .VHole = some new)
    (mv : move_place p m = (.ResVal v, m')) : m'.peek p = some .VHole := by
  simp only [move_place, bind_eq, bind_v] at mv
  cases hr : read_place p m with
  | mk o m₁ =>
    cases o <;> simp [hr, typed] at mv
    obtain ⟨rfl, rfl⟩ := mv
    exact (moved_out_peek _ p typed).trans (peek_write ((read_place_eq hr).2.1.root_value r) rfl typed e no h)

/-- `second_move_is_stuck`: it cannot be read. The exception is a type that has a value
whose bytes were never written: `MaybeUninit`, or a type without bytes. -/
theorem read_after_move {m m' : Mem} {p : Pointer} {old v new : Val} (r : m.root_value p.root = some old)
    (typed : p.view = none) (e : p.elems = none) (no : no_state p.path old) (h : replace_at p.path old .VHole = some new)
    (mv : move_place p m = (.ResVal v, m'))
    (written : ∀ bs, m'.encode (m'.type_at p) .VHole = some bs →
      flaw ((m'.with_addresses bs).decode (m'.type_at p) bs) ≠ none) :
    ∃ why, (read_place p m').1 = .ResStuck why := by
  have peek := peek_after_move r typed e no h mv
  rcases access_result .Read p m' with ⟨m₁, ha⟩ | ⟨why, ha⟩
  · obtain ⟨bs, rfl⟩ := access_borrows ha
    obtain ⟨why, m₂, hs⟩ := settle_stuck (m := { m' with borrows := bs }) (t := m'.type_at p) (v := .VHole) (by simp [flaw])
      fun bytes h => by rw [with_addresses_borrows, decode_borrows]; exact written bytes h
    exact ⟨why, by
      simp [read_place, bind_v, peek_place, typed, peek, target_type, ha, with_all_bytes_plain _ p (v := .VHole) rfl, flaw]
      exact congrArg Prod.fst hs⟩
  · exact ⟨why, by simp [read_place, bind_v, peek_place, typed, peek, ha]⟩

/-! ## The end of a slot -/

/-- The end of a slot ends this slot, and changes no other. -/
theorem retire_slot_entry (i : Nat) (m : Mem) (a : Address) :
    (retire_slot i m).2.entry a =
      if a = .StackSlot i ∧ (m.entry a).isSome then some .Dead else m.entry a := by
  simp only [retire_slot, entry_set_entry, without_padding_entry]
  have : ∀ a, Mem.entry { m with
      open_slots := m.open_slots.erase i
      borrows := if m.borrows.isEmpty then [] else m.borrows.filter (·.1 != .StackSlot i) } a = m.entry a := by
    intro a; cases a <;> rfl
  rw [this, this]
  by_cases h : a = .StackSlot i <;> simp [h]

end RustLight
