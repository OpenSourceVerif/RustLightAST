import RustLight.Memory.TreeBorrows

/-!
# Properties of the aliasing rules

What the permissions are for: a write by someone else takes all permissions from
a reference (`write_disables`), for good (`disabled_forever`); a shared reference
never allows a write (`frozen_no_write`); reads of others do not disturb it
(`read_keeps_frozen`); the content of a cell is free for all (`cell_free`).

A pointer made from a number may do what one of the exposed pointers may
(`access_any_isSome`).

And a borrow that nobody has can be forgotten (`access_forget`), which is what loops
do (`Mem.sweep`).
-/

namespace RustLight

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

/-! ## Pointers made from numbers -/

/-- What an access to the parts `ps` does to the permissions of a borrow. -/
def Borrow.after (active : Guard → Bool) (a : Access) (ps : List Way) (child : Bool) (b : Borrow) : Option Perms :=
  ps.foldlM (fun t p => t.at (Perms.all (LocState.step (b.guard.any active) child a)) p) b.perms

/-- An access may come through a borrow that allows it and whose parent it may come through. -/
def Borrow.through (active : Guard → Bool) (a : Access) (exposed : Std.HashSet Tag) (ps : List Way) (bs : Borrows)
    (b : Borrow) : Bool :=
  let (_, tags, any) := bs.visits active a exposed ps
  (b.after active a ps true).isSome && if b.parent = ANY_TAG then any else tags.contains b.parent

section
variable {active : Guard → Bool} {a : Access} {exposed : Std.HashSet Tag} {ps : List Way}

theorem visits_tags_cons (b : Borrow) (bs : Borrows) (tag : Tag) :
    (Borrows.visits active a exposed ps (b :: bs)).2.1.contains tag =
      (b.through active a exposed ps bs && b.tag == tag ||
        (b.after active a ps false).isSome && (Borrows.visits active a exposed ps bs).2.1.contains tag) := by
  have : (Borrows.visits active a exposed ps (b :: bs)).2.1 =
      let tags := if (b.after active a ps false).isSome then (Borrows.visits active a exposed ps bs).2.1 else {}
      if b.through active a exposed ps bs then tags.insert b.tag else tags := by
    simp only [Borrows.visits, Borrow.through, Borrow.after]
    split <;> split <;> split <;> simp_all
  rw [this]
  cases b.through active a exposed ps bs <;> cases (b.after active a ps false).isSome <;>
    simp [Std.HashSet.contains_insert]

theorem visits_any_cons (b : Borrow) (bs : Borrows) :
    (Borrows.visits active a exposed ps (b :: bs)).2.2 =
      ((b.after active a ps false).isSome && (Borrows.visits active a exposed ps bs).2.2 ||
        b.through active a exposed ps bs && exposed.contains b.tag) := by
  simp only [Borrows.visits, Borrow.through, Borrow.after]
  split <;> simp_all

theorem access_cons (b : Borrow) (bs : Borrows) (tag : Tag) :
    (Borrows.access active a tag ps (b :: bs)).isSome =
      ((b.after active a ps (b.tag = tag)).isSome &&
        (Borrows.access active a (if b.tag = tag then b.parent else tag) ps bs).isSome) := by
  simp only [Borrows.access, Borrow.after]
  cases List.foldlM (fun t p => Perms.at (Perms.all (LocState.step (b.guard.any active) (decide (b.tag = tag)) a)) p t) b.perms ps
  · rfl
  · cases Borrows.access active a (if b.tag = tag then b.parent else tag) ps bs <;> rfl

theorem visits_nil (tag : Tag) : (Borrows.visits active a exposed ps []).2.1.contains tag = (0 == tag) := by
  show ((∅ : Std.HashSet Tag).insert 0).contains tag = _
  simp [Std.HashSet.contains_insert]

theorem visits_tags_mem {tag : Tag} : ∀ {bs : Borrows},
    (Borrows.visits active a exposed ps bs).2.1.contains tag → tag ∈ 0 :: bs.map (·.tag)
  | [], h => by
    rw [visits_nil] at h
    exact eq_of_beq h ▸ List.mem_cons_self
  | b :: bs, h => by
    rw [visits_tags_cons] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [List.map_cons, List.mem_cons]
    rcases h with h | h
    · exact .inr (.inl (eq_of_beq h.2).symm)
    · rcases List.mem_cons.mp (visits_tags_mem h.2) with h | h
      · exact .inl h
      · exact .inr (.inr h)

/-- The tags that an access may come through are those that allow it, where it is known of every
borrow what it was made from. -/
theorem visits_tags : ∀ {bs : Borrows} (tag : Tag), bs.known → (0 :: bs.map (·.tag)).Nodup →
    (Borrows.visits active a exposed ps bs).2.1.contains tag = (Borrows.access active a tag ps bs).isSome
  | [], tag, _, _ => by
    rw [visits_nil]
    simp only [Borrows.access]
    by_cases h : tag = 0
    · subst h; rfl
    · have : (0 == tag) = false := by simpa using Ne.symm h
      rw [this, ite_eq_right h]; rfl
  | b :: bs, tag, k, d => by
    simp only [Borrows.known, List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at k
    have rest : (0 :: bs.map (·.tag)).Nodup ∧ b.tag ∉ 0 :: bs.map (·.tag) := by
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at d ⊢
      exact ⟨⟨d.1.2, d.2.2⟩, Ne.symm d.1.1, d.2.1⟩
    have ih := fun tag => visits_tags (bs := bs) tag k.2 rest.1
    rw [visits_tags_cons, access_cons]
    simp only [Borrow.through, ite_eq_right k.1, ih]
    by_cases same : b.tag = tag
    · subst same
      have : (Borrows.access active a b.tag ps bs).isSome = false := by
        rw [← ih]
        cases h : (Borrows.visits active a exposed ps bs).2.1.contains b.tag
        · rfl
        · exact absurd (visits_tags_mem h) rest.2
      simp [this]
    · simp [same]

/-- `any` tells whether an exposed tag is among those that an access may come through. -/
theorem visits_any : ∀ bs : Borrows, (Borrows.visits active a exposed ps bs).2.2 = true ↔
    ∃ tag, exposed.contains tag ∧ (Borrows.visits active a exposed ps bs).2.1.contains tag
  | [] => by
    show exposed.contains 0 = true ↔ _
    constructor
    · intro h; exact ⟨0, h, by rw [visits_nil]; rfl⟩
    · rintro ⟨tag, h, h'⟩
      rw [visits_nil] at h'
      exact eq_of_beq h' ▸ h
  | b :: bs => by
    have ih := visits_any bs
    rw [visits_any_cons]
    simp only [visits_tags_cons, Bool.or_eq_true, Bool.and_eq_true, ih]
    constructor
    · rintro (⟨h, tag, h', h''⟩ | ⟨h, h'⟩)
      · exact ⟨tag, h', .inr ⟨h, h''⟩⟩
      · exact ⟨b.tag, h', .inl ⟨h, beq_self_eq_true _⟩⟩
    · rintro ⟨tag, h, ⟨h', h''⟩ | ⟨h', h''⟩⟩
      · exact .inr ⟨h', eq_of_beq h'' ▸ h⟩
      · exact .inl ⟨h', tag, h, h''⟩

end

/-- An access through a pointer that was made from a number is allowed if it is through one of the
pointers that were exposed. That holds also where there are references that were made from numbers
themselves. -/
theorem access_any_isSome (active : Guard → Bool) (a : Access) (exposed : List Tag) (ps : List Way) (bs : Borrows)
    (tags : ANY_TAG ∉ exposed) (d : (0 :: bs.map (·.tag)).Nodup) :
    (Borrows.access_from active a exposed ANY_TAG ps bs).isSome ↔
      ∃ tag ∈ exposed, (Borrows.access_from active a exposed tag ps bs).isSome := by
  have one : ∀ tag ∈ exposed, ((Borrows.access_from active a exposed tag ps bs).isSome =
      (Borrows.visits active a (.ofList exposed) ps bs).2.1.contains tag) := by
    intro tag h
    have : tag ≠ ANY_TAG := fun e => tags (e ▸ h)
    unfold Borrows.access_from
    split
    · rename_i k
      simp only [Bool.and_eq_true] at k
      exact (visits_tags tag k.2 d).symm
    · dsimp only
      split
      · rename_i h; rw [h]; rfl
      · rename_i h; rw [Bool.not_eq_true] at h; rw [h]; rfl
  have any : (Borrows.access_from active a exposed ANY_TAG ps bs).isSome =
      (Borrows.visits active a (.ofList exposed) ps bs).2.2 := by
    simp only [Borrows.access_from, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
    split
    · rename_i h; rw [h]; rfl
    · rename_i h; rw [Bool.not_eq_true] at h; rw [h]; rfl
  rw [any, visits_any]
  constructor
  · rintro ⟨tag, h, h'⟩
    have h : tag ∈ exposed := by simpa using h
    exact ⟨tag, h, by rw [one tag h]; exact h'⟩
  · rintro ⟨tag, h, h'⟩
    exact ⟨tag, by simpa using h, by rw [← one tag h]; exact h'⟩

/-! The two ways to compute an access agree, and a borrow that nobody has can be forgotten also
where it is not known what some references were made from. -/

section
variable {active : Guard → Bool} {a : Access} {exposed : Std.HashSet Tag} {ps : List Way}

/-- What is found out about a borrow. -/
def Borrow.visit (active : Guard → Bool) (a : Access) (exposed : Std.HashSet Tag) (ps : List Way) (bs : Borrows)
    (b : Borrow) : Visit :=
  { borrow := b, child := b.after active a ps true, other := b.after active a ps false
    through := b.through active a exposed ps bs
    older := (b.after active a ps false).isSome && (Borrows.visits active a exposed ps bs).2.2 }

theorem visits_cons (b : Borrow) (bs : Borrows) : (Borrows.visits active a exposed ps (b :: bs)).1 =
    b.visit active a exposed ps bs :: (Borrows.visits active a exposed ps bs).1 := by
  have : ∀ (c : Bool) (tags : Std.HashSet Tag) (any : Bool), (if c then (tags, any) else ({}, false)).2 = (c && any) := by
    intro c _ _; cases c <;> rfl
  simp only [Borrows.visits, Borrow.visit, Borrow.through, Borrow.after, this]

/-- Where the parents are known, an access through one tag does what `Borrows.access` says. -/
theorem visited_one : ∀ {bs : Borrows} (tag : Tag) (after : Borrows), bs.known → (0 :: bs.map (·.tag)).Nodup →
    Borrows.access active a tag ps bs = some after →
      Borrows.visited exposed [tag] false (Borrows.visits active a exposed ps bs).1 = after
  | [], tag, after, _, _, h => by
    simp only [Borrows.access] at h
    split at h <;> simp at h
    subst h; rfl
  | b :: bs, tag, after, k, d, h => by
    simp only [Borrows.known, List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at k
    have rest : (0 :: bs.map (·.tag)).Nodup := by
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at d ⊢
      exact ⟨d.1.2, d.2.2⟩
    rw [visits_cons]
    simp only [Borrows.access] at h
    by_cases same : b.tag = tag
    · subst same
      simp only [decide_true, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨perms, hp, others, ho, h⟩ := h
      have ih := visited_one b.parent others k.2 rest ho
      have hp : b.after active a ps true = some perms := hp
      simp only [Borrows.visited, Borrow.visit, hp]
      simp only [Option.some.injEq] at h
      simp [k.1, ih, h]
    · simp only [same, decide_false, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨perms, hp, others, ho, h⟩ := h
      have ih := visited_one tag others k.2 rest ho
      have hp : b.after active a ps false = some perms := hp
      simp only [Option.some.injEq] at h
      simp [Borrows.visited, Borrow.visit, hp, same, Ne.symm same, ih, h]

/-- If no exposed tag allows the access, none is taken into account. -/
theorem visited_none : ∀ {bs : Borrows} (tags : List Tag) (any : Bool), (Borrows.visits active a exposed ps bs).2.2 = false →
    Borrows.visited exposed tags any (Borrows.visits active a exposed ps bs).1 =
      Borrows.visited exposed tags false (Borrows.visits active a exposed ps bs).1
  | [], _, _, _ => rfl
  | b :: bs, tags, any, h => by
    rw [visits_any_cons, Bool.or_eq_false_iff] at h
    rw [visits_cons]
    simp only [Borrows.visited, Borrow.visit, h.1, h.2, Bool.and_assoc, Bool.and_false, Bool.or_false, Bool.false_and]

/-- What is found out does not depend on a borrow that no other one was made from, that is not
exposed, and that does not belong to a call that goes on. -/
theorem visits_forget {b : Borrow} (free : b.guard.any active = false) (hidden : exposed.contains b.tag = false)
    (ys : Borrows) : ∀ (xs : Borrows), (∀ c ∈ xs, c.parent ≠ b.tag) →
      (Borrows.visits active a exposed ps (xs ++ b :: ys)).2.2 = (Borrows.visits active a exposed ps (xs ++ ys)).2.2 ∧
      ∀ tag, tag ≠ b.tag → (Borrows.visits active a exposed ps (xs ++ b :: ys)).2.1.contains tag =
        (Borrows.visits active a exposed ps (xs ++ ys)).2.1.contains tag
  | [], _ => by
    have total : (b.after active a ps false).isSome = true := by
      unfold Borrow.after; rw [free]; exact foreign_total a ps b.perms
    refine ⟨?_, fun tag h => ?_⟩
    · simp [visits_any_cons, total, hidden]
    · have : (b.tag == tag) = false := by simpa using Ne.symm h
      simp [visits_tags_cons, total, this]
  | c :: xs, childless => by
    obtain ⟨any, tags⟩ := visits_forget free hidden ys xs fun d h => childless d (by simp [h])
    have through : c.through active a exposed ps (xs ++ b :: ys) = c.through active a exposed ps (xs ++ ys) := by
      simp only [Borrow.through, any, tags _ (childless c (by simp))]
    refine ⟨?_, fun tag h => ?_⟩
    · simp only [List.cons_append, visits_any_cons, any, through]
    · simp only [List.cons_append, visits_tags_cons, tags tag h, through]

theorem visited_forget {b : Borrow} (free : b.guard.any active = false) (hidden : exposed.contains b.tag = false)
    (ys : Borrows) : ∀ (xs : Borrows) (tags : List Tag) (any : Bool), (∀ c ∈ xs, c.parent ≠ b.tag) → b.tag ∉ tags →
      (Borrows.visited exposed tags any (Borrows.visits active a exposed ps (xs ++ b :: ys)).1).eraseIdx xs.length =
        Borrows.visited exposed tags any (Borrows.visits active a exposed ps (xs ++ ys)).1
  | [], tags, any, _, other => by
    have total : (b.after active a ps false).isSome = true := by
      unfold Borrow.after; rw [free]; exact foreign_total a ps b.perms
    have here : tags.contains b.tag = false := by simpa using other
    have same : tags.filter (· != b.tag) = tags := by
      rw [List.filter_eq_self]
      intro t h
      simpa using fun e : t = b.tag => other (e ▸ h)
    simp only [List.nil_append, List.length_nil, visits_cons, Borrows.visited, Borrow.visit, hidden, here, same, total,
      List.eraseIdx_cons_zero, Bool.and_false, Bool.or_false, Bool.false_and, Bool.false_eq_true, ite_false, Bool.true_and]
    cases h : (Borrows.visits active a exposed ps ys).2.2
    · rw [Bool.and_false, ← visited_none tags any h]
    · rw [Bool.and_true]
  | c :: xs, tags, any, childless, other => by
    obtain ⟨any_, tags_⟩ := visits_forget (a := a) (ps := ps) free hidden ys xs fun d h => childless d (by simp [h])
    have visit : c.visit active a exposed ps (xs ++ b :: ys) = c.visit active a exposed ps (xs ++ ys) := by
      simp only [Borrow.visit, Borrow.through, any_, tags_ _ (childless c (by simp))]
    simp only [List.cons_append, visits_cons, visit, Borrows.visited, List.length_cons, List.eraseIdx_cons_succ]
    congr 1
    refine visited_forget free hidden ys xs _ _ (fun d h => childless d (by simp [h])) ?_
    have : b.tag ∉ tags.filter (· != c.tag) := fun h => other (List.mem_filter.mp h).1
    split
    · simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm (childless c (by simp)), this⟩
    · exact this

end

/-- `access_forget` for all accesses. -/
theorem access_from_forget {active : Guard → Bool} {b : Borrow} (free : b.guard.any active = false) (a : Access)
    (exposed : List Tag) (hidden : b.tag ∉ exposed) (ps : List Way) (xs ys : Borrows) (tag : Tag) (other : tag ≠ b.tag)
    (childless : ∀ c ∈ xs, c.parent ≠ b.tag) (d : (0 :: (xs ++ ys).map (·.tag)).Nodup) :
    (Borrows.access_from active a exposed tag ps (xs ++ b :: ys)).map (·.eraseIdx xs.length) =
      Borrows.access_from active a exposed tag ps (xs ++ ys) := by
  have hidden' : (Std.HashSet.ofList exposed).contains b.tag = false := by simpa using hidden
  obtain ⟨any, tags⟩ := visits_forget (a := a) (ps := ps) free hidden' ys xs childless
  have slow : tag ≠ ANY_TAG →
      ((if (Borrows.visits active a (.ofList exposed) ps (xs ++ b :: ys)).2.1.contains tag then
        some (Borrows.visited (.ofList exposed) [tag] false (Borrows.visits active a (.ofList exposed) ps (xs ++ b :: ys)).1)
        else none).map (·.eraseIdx xs.length)) =
      if (Borrows.visits active a (.ofList exposed) ps (xs ++ ys)).2.1.contains tag then
        some (Borrows.visited (.ofList exposed) [tag] false (Borrows.visits active a (.ofList exposed) ps (xs ++ ys)).1)
        else none := by
    intro _
    rw [tags tag other]
    split
    · simp only [Option.map_some]
      rw [visited_forget free hidden' ys xs [tag] false childless (by simpa using Ne.symm other)]
    · rfl
  unfold Borrows.access_from
  by_cases h : tag = ANY_TAG
  · simp only [h, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, any]
    split
    · simp only [Option.map_some]
      rw [visited_forget free hidden' ys xs [] true childless (by simp)]
    · rfl
  · have ne : (tag != ANY_TAG) = true := by simpa using h
    simp only [ne, Bool.true_and, ite_eq_right h]
    by_cases k : Borrows.known (xs ++ b :: ys) = true
    · have k' : Borrows.known (xs ++ ys) = true := by
        simp only [Borrows.known, List.all_append, List.all_cons, Bool.and_eq_true] at k ⊢
        exact ⟨k.1, k.2.2⟩
      simp only [k, k', ite_true]
      exact access_forget free a ps ys xs tag other childless
    · simp only [k, Bool.false_eq_true, ite_false]
      rw [slow h]
      by_cases k' : Borrows.known (xs ++ ys) = true
      · simp only [k', ite_true]
        have := visits_tags (active := active) (a := a) (exposed := .ofList exposed) (ps := ps) tag k' d
        cases r : Borrows.access active a tag ps (xs ++ ys) with
        | none => simp [this, r]
        | some after =>
          rw [this, r]
          simp only [Option.isSome_some, ite_true]
          rw [visited_one tag after k' d r]
      · simp only [k', Bool.false_eq_true, ite_false]

end RustLight
