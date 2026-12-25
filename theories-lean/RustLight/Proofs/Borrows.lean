import RustLight.Semantics.Borrows

/-!
# Properties of the aliasing rules

What the permissions are for: a write by someone else takes all permissions from
a reference (`write_disables`), for good (`disabled_forever`); a shared reference
never allows a write (`frozen_no_write`); reads of others do not disturb it
(`read_keeps_frozen`); the content of a cell is free for all (`cell_free`).

And a borrow that nobody has can be forgotten (`access_forget`), which is what loops
do (`Mem.sweep`).
-/

namespace RustSource

/-- After a write that does not come through the reference it allows nothing. The
exceptions are the content of cells, and a `&mut` to it that has not been used. -/
theorem write_disables (g : Bool) {p : Perm} (cell : p ≠ .Cell) (im : p ≠ .ReservedIM) :
    p.foreign g .Write = .Disabled := by
  cases p <;> simp_all [Perm.foreign]

/-- Nothing gives back a permission that has been lost. -/
theorem disabled_forever {g child : Bool} {a : Access} {s t : LocState} (h : s.step g child a = some t)
    (d : s.perm = .Disabled) : t.perm = .Disabled := by
  obtain ⟨p, u⟩ := s
  subst d
  cases child <;> cases a <;> simp_all [LocState.step, Perm.child, Perm.foreign] <;> grind

/-- An access through a reference that has lost its permission is not allowed. -/
theorem disabled_no_access (g : Bool) (a : Access) (u : Bool) : LocState.step g true a ⟨.Disabled, u⟩ = none := by
  cases a <;> rfl

/-- There is no write through a shared reference. -/
theorem frozen_no_write (g u : Bool) : LocState.step g true .Write ⟨.Frozen, u⟩ = none := rfl

/-- Any number of shared references can be read, in any order. -/
theorem read_keeps_frozen (g child u : Bool) :
    (LocState.step g child .Read ⟨.Frozen, u⟩).map (·.perm) = some .Frozen := by
  cases g <;> cases child <;> cases u <;> rfl

/-- The content of a cell can be read and written by everyone. -/
theorem cell_free (g child : Bool) (a : Access) (u : Bool) :
    (LocState.step g child a ⟨.Cell, u⟩).map (·.perm) = some .Cell := by
  cases g <;> cases child <;> cases a <;> cases u <;> rfl

/-- While a function runs, nobody else may write to what it has read through a
reference that is its argument. -/
theorem guard_protects {p : Perm} (cell : p ≠ .Cell) : LocState.step true false .Write ⟨p, true⟩ = none := by
  cases p <;> simp_all [LocState.step, Perm.foreign]

/-! ## Borrows that nobody has -/

mutual

theorem Perms.all_total {f : LocState → Option LocState} (h : ∀ s, (f s).isSome) : ∀ t : Perms, (t.all f).isSome
  | .node s parts => by
    obtain ⟨s', hs⟩ := Option.isSome_iff_exists.mp (h s)
    obtain ⟨ps', hp⟩ := Option.isSome_iff_exists.mp (all_parts_total h parts)
    simp [Perms.all, hs, hp]

theorem all_parts_total {f : LocState → Option LocState} (h : ∀ s, (f s).isSome) :
    ∀ parts : List (Step × Perms), (all_parts f parts).isSome
  | [] => rfl
  | (m, t) :: parts => by
    obtain ⟨t', ht⟩ := Option.isSome_iff_exists.mp (Perms.all_total h t)
    obtain ⟨ps', hp⟩ := Option.isSome_iff_exists.mp (all_parts_total h parts)
    simp [all_parts, ht, hp]

end

theorem change_items_total {f : Perms → Option Perms} (h : ∀ t, (f t).isSome) (rest : Perms) (hi : Nat) :
    ∀ (parts : List (Step × Perms)) (lo : Nat), (change_items f rest hi lo parts).isSome := by
  have get : ∀ t, ∃ u, f t = some u := fun t => Option.isSome_iff_exists.mp (h t)
  obtain ⟨r, hr⟩ := get rest
  intro parts
  induction parts with
  | nil => intro lo; simp only [change_items]; split <;> simp [hr]
  | cons part parts ih =>
    intro lo
    have ih : ∀ lo, ∃ ps, change_items f rest hi lo parts = some ps := fun lo => Option.isSome_iff_exists.mp (ih lo)
    obtain ⟨m, t⟩ := part
    obtain ⟨u, hu⟩ := get t
    cases m with
    | Field n => obtain ⟨ps, hp⟩ := ih lo; simp [change_items, hp]
    | Items a b =>
      obtain ⟨ps, hp⟩ := ih lo
      obtain ⟨qs, hq⟩ := ih (min b hi)
      simp only [change_items]
      split
      · rfl
      · split
        · simp [hp]
        · split
          · simp [hr]
          · split <;> simp [hr, hu, hq]

theorem Perms.at_total {f : Perms → Option Perms} (h : ∀ t, (f t).isSome) : ∀ (ms : Way) (t : Perms), (t.at f ms).isSome
  | [], t => h t
  | .Field n :: ms, .node s parts => by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (Perms.at_total h ms ((parts.lookup (.Field n)).getD (.node s [])))
    simp [Perms.at, hu]
  | .Items lo hi :: ms, .node s parts => by
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp
      (change_items_total (Perms.at_total h ms) (.node s []) hi parts lo)
    simp [Perms.at, hu]

/-- An access that does not come through a tag only takes permissions from it; it can
only be forbidden for an argument of a call that goes on. -/
theorem foreign_total (a : Access) (ps : List Way) (t : Perms) :
    (ps.foldlM (fun (t : Perms) p => t.at (Perms.all (LocState.step false false a)) p) t).isSome := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp
      (Perms.at_total (Perms.all_total fun s : LocState =>
        (by simp [LocState.step] : (LocState.step false false a s).isSome)) p t)
    rw [List.foldlM_cons, hu]
    exact ih u

/-- Whether an access through another tag is allowed, and what it does to the other
borrows, does not depend on a borrow that no other one was made from and that does not
belong to a call that goes on. -/
theorem access_forget {active : Guard → Bool} {b : Borrow} (free : b.guard.any active = false) (a : Access)
    (ps : List Way) (ys : Borrows) : ∀ (xs : Borrows) (tag : Tag), tag ≠ b.tag → (∀ c ∈ xs, c.parent ≠ b.tag) →
      (Borrows.access active a tag ps (xs ++ b :: ys)).map (·.eraseIdx xs.length) =
        Borrows.access active a tag ps (xs ++ ys)
  | [], tag, other, _ => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (foreign_total a ps b.perms)
    simp only [List.nil_append, Borrows.access, free, Ne.symm other, decide_false]
    rw [ht]
    simp only [ite_false, Option.bind_eq_bind, Option.bind_some]
    generalize Borrows.access active a tag ps ys = r
    cases r <;> simp
  | c :: xs, tag, other, childless => by
    have next : (if c.tag = tag then c.parent else tag) ≠ b.tag := by
      split
      · exact childless c (by simp)
      · exact other
    have ih := access_forget free a ps ys xs _ next fun d h => childless d (by simp [h])
    simp only [List.cons_append, Borrows.access, ← ih, Option.bind_eq_bind, Option.map_bind]
    congr 1
    funext t
    simp only [Function.comp]
    generalize Borrows.access active a _ ps (xs ++ b :: ys) = r
    cases r <;> rfl

end RustSource
