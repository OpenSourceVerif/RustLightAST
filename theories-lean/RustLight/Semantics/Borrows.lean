import RustLight.Semantics.Values

/-!
# Which pointers may be used: Tree Borrows

Isabelle has nothing of this. The rules are those of Tree Borrows as Miri checks
them (`src/tools/miri/src/borrow_tracker/tree_borrows` of rustc 1.94). The type
checker and the borrow checker keep safe code within them; for unsafe code they
say what is undefined.

Each borrow of a storage gets a new tag, the child of the tag it is made from,
and has a permission for each location. An access through a tag is a *child*
access for the tag itself and those above it, and a *foreign* one for all others.
A child access has to be permitted; a foreign access takes permissions away.

A location is a way into the value, and has the permission of its longest prefix
that is recorded (`Perms`). Miri has a permission for each byte.

Left out: the access that Miri makes for a protected argument when the function
returns.
-/

namespace RustSource

/-! ## The permission of a tag for a location -/

/-- * `Cell`: a shared reference to the content of a cell; everything is allowed;
* `Reserved`: a `&mut` that has not been written through. `conflicted`: something
  else has read during the call that the reference is an argument of;
* `ReservedIM`: the same for the content of a cell, outside of a call;
* `Unique`: a `&mut` that has been written through;
* `Frozen`: only reads are allowed;
* `Disabled`: nothing is allowed. -/
inductive Perm
  | Cell
  | Reserved (conflicted : Bool)
  | ReservedIM
  | Unique
  | Frozen
  | Disabled
  deriving Repr, DecidableEq, Inhabited

inductive Access
  | Read
  | Write
  deriving Repr, DecidableEq

/-- An access through the tag, or through one made from it. `guarded`: the tag
is that of an argument of a call that has not returned. -/
def Perm.child (guarded : Bool) : Access → Perm → Option Perm
  | _, .Cell => some .Cell
  | _, .Disabled => none
  | .Read, p => some p
  | .Write, .Frozen => none
  | .Write, .Reserved true => if guarded then none else some .Unique
  | .Write, _ => some .Unique

/-- An access that does not come through the tag. -/
def Perm.foreign (guarded : Bool) : Access → Perm → Perm
  | _, .Cell => .Cell
  | .Read, .Reserved c => .Reserved (c || guarded)
  | .Read, .Unique => if guarded then .Disabled else .Frozen
  | .Read, p => p
  | .Write, .ReservedIM => if guarded then .Disabled else .ReservedIM
  | .Write, _ => .Disabled

/-- A permission, and whether the location has been accessed through the tag. -/
structure LocState where
  perm : Perm
  accessed : Bool
  deriving Repr, DecidableEq, Inhabited

/-- What an access does to the state; `none`: it is not allowed. A guarded tag
must not lose a location it has accessed. -/
def LocState.step (guarded child : Bool) (a : Access) (s : LocState) : Option LocState :=
  if child then (s.perm.child guarded a).map fun p => ⟨p, true⟩
  else
    let p := s.perm.foreign guarded a
    if guarded && s.accessed && p == .Disabled then none else some ⟨p, s.accessed⟩

/-! ## The permissions of a tag -/

/-- A step to a part of a value: a named field, or the parts `lo ≤ i < hi` of an
array or a tuple. -/
inductive Step
  | Field (s : SymId)
  | Items (lo hi : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

def Step.of : Member → Step
  | .NamedField s => .Field s
  | .TupleIdx i => .Items i (i + 1)

/-- The way to a location, or to one of a row of them. -/
abbrev Way := List Step

/-- The state of a value, and of those of its parts that have a state of their
own. The `Items` are in order, and neighbours with the same state are together, so
a loop over an array does not leave a part for each of its elements. -/
inductive Perms
  | node (s : LocState) (parts : List (Step × Perms))
  deriving Repr, BEq, Inhabited

mutual

/-- `f` for a value and all its parts. -/
def Perms.all (f : LocState → Option LocState) : Perms → Option Perms
  | .node s parts => do
    let s ← f s
    let parts ← all_parts f parts
    some (.node s parts)

def all_parts (f : LocState → Option LocState) : List (Step × Perms) → Option (List (Step × Perms))
  | [] => some []
  | (m, t) :: parts => do
    let t ← t.all f
    let parts ← all_parts f parts
    some ((m, t) :: parts)

end

/-- `f` for the items from `lo` up to `hi`. Those that are not in the list have the
state `rest`. -/
def change_items (f : Perms → Option Perms) (rest : Perms) (hi : Nat) :
    Nat → List (Step × Perms) → Option (List (Step × Perms))
  | lo, [] => if lo < hi then do return [(.Items lo hi, ← f rest)] else some []
  | lo, (.Field n, t) :: parts => do return (.Field n, t) :: (← change_items f rest hi lo parts)
  | lo, (.Items a b, t) :: parts =>
    if hi ≤ lo then some ((.Items a b, t) :: parts)
    else if b ≤ lo then do return (.Items a b, t) :: (← change_items f rest hi lo parts)
    else if hi ≤ a then do return (.Items lo hi, ← f rest) :: (.Items a b, t) :: parts
    else do
      let before ← if lo < a then do pure [(Step.Items lo a, ← f rest)] else pure (if a < lo then [(.Items a lo, t)] else [])
      let behind := if hi < b then [(Step.Items hi b, t)] else []
      return before ++ (.Items (max a lo) (min b hi), ← f t) :: behind ++ (← change_items f rest hi (min b hi) parts)

/-- The parts whose state is not that of the whole, the same ones together. -/
def join_items (rest : Perms) : List (Step × Perms) → List (Step × Perms)
  | [] => []
  | (m, t) :: parts =>
    let parts := join_items rest parts
    if t == rest then parts
    else match m, parts with
      | .Items a b, (.Items c d, u) :: others => if b = c && t == u then (.Items a d, t) :: others else (m, t) :: parts
      | _, _ => (m, t) :: parts

/-- `f` for the part, or for each of the parts, at a location. -/
def Perms.at (f : Perms → Option Perms) : Way → Perms → Option Perms
  | [], t => f t
  | .Field n :: ms, .node s parts => do
    let part ← Perms.at f ms ((parts.lookup (.Field n)).getD (.node s []))
    let others := parts.filter (·.1 != .Field n)
    some (.node s (if part == .node s [] then others else (.Field n, part) :: others))
  | .Items lo hi :: ms, .node s parts => do
    return .node s (join_items (.node s []) (← change_items (Perms.at f ms) (.node s []) hi lo parts))

mutual

/-- Nothing can be accessed any more. -/
def Perms.dead : Perms → Bool
  | .node s parts => s.perm == .Disabled && dead_parts parts

def dead_parts : List (Step × Perms) → Bool
  | [] => true
  | (_, t) :: parts => t.dead && dead_parts parts

end

mutual

/-- Something has been accessed through the tag, not counting the content of cells. -/
def Perms.used : Perms → Bool
  | .node s parts => s.accessed && s.perm != .Cell || used_parts parts

def used_parts : List (Step × Perms) → Bool
  | [] => false
  | (_, t) :: parts => t.used || used_parts parts

end

/-! ## The borrows of a storage -/

/-- What protects the tag of an argument: the stack slot of the argument, as the
call lasts as long as this slot. `owner`: the argument is a `Box`, which the
function may free. -/
structure Guard where
  slot : Nat
  owner : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A borrow: its tag, the tag it was made from, and its permissions. -/
structure Borrow where
  tag : Tag
  parent : Tag
  guard : Option Guard := none
  perms : Perms
  deriving Repr, BEq, Inhabited

/-- The borrows, the newest first. So a parent comes after its children. -/
abbrev Borrows := List Borrow

/-- An access to the parts `ps` through a tag; `none`: it is not allowed. `active`
says of a guard whether the call goes on. The access is a child access for the tag
and those it was made from: the first one of them in the list is always `tag`. In
the end that is 0, the owner, if the tag is known. -/
def Borrows.access (active : Guard → Bool) (a : Access) (tag : Tag) (ps : List Way) : Borrows → Option Borrows
  | [] => if tag = 0 then some [] else none
  | b :: bs => do
    let child := b.tag = tag
    let step := Perms.all (LocState.step (b.guard.any active) child a)
    let perms ← ps.foldlM (fun t p => t.at step p) b.perms
    let bs ← Borrows.access active a (if child then b.parent else tag) ps bs
    some ({ b with perms } :: bs)

/-- The storage may be freed: no reference that was used and is an argument of a
call that has not returned leads to it. -/
def Borrows.may_end (active : Guard → Bool) (bs : Borrows) : Bool :=
  !bs.any fun b => b.guard.any (fun g => !g.owner && active g) && b.perms.used

/-- The permission a new reference starts with. `frozen`: not the content of a
cell. -/
def initial_perm (m : Mut) (guarded frozen : Bool) : Perm :=
  match m, frozen with
  | .Shared, true => .Frozen
  | .Shared, false => .Cell
  | .Mut, true => .Reserved false
  | .Mut, false => if guarded then .Reserved false else .ReservedIM

/-- The borrows without those that allow nothing: an unknown tag allows nothing,
too. The guard of a call that has returned is removed. -/
def Borrows.tidy (active : Guard → Bool) (bs : Borrows) : Borrows :=
  (bs.filter (!·.perms.dead)).map fun b => { b with guard := b.guard.filter active }

/-- A new reference to the parts `ps`, each with whether it is frozen, made from
the tag `parent`: its tag, which is `tag` if a new one is needed, and the borrows.
It counts as a read of the parts, but not of the content of a cell by a shared
reference.

Two shared references with the same parent and the same permissions cannot be told
apart, and neither can one from its parent, as no tag made from them can write
where they cannot; so they get one tag. It is guarded as long as one of them is:
calls are nested, so that is the time of the oldest guard. -/
def Borrows.reborrow (active : Guard → Bool) (parent tag : Tag) (m : Mut) (guard : Option Guard)
    (ps : List (Way × Bool)) (bs : Borrows) : Option (Tag × Borrows) := do
  let start := fun frozen => initial_perm m guard.isSome frozen
  let read := ps.filter fun p => start p.2 != .Cell
  let bs ← Borrows.access active .Read parent (read.map (·.1)) bs
  let outside := .node ⟨start (ps.all (·.2)), false⟩ []
  let perms ← ps.foldlM (fun t (p, frozen) =>
    t.at (fun _ => some (.node ⟨start frozen, start frozen != .Cell⟩ [])) p) outside
  let bs := bs.tidy active
  let same := fun (b : Borrow) => (b.parent = parent || b.tag = parent) && b.perms == perms
  match if m == .Shared then bs.find? same else none with
  | some old => some (old.tag, bs.map fun b =>
      if b.tag = old.tag then { b with guard := b.guard <|> guard } else b)
  | none => some (tag, { tag, parent, guard, perms } :: bs)

end RustSource
