import RustLight.BorrowCheck.Graph

/-!
# Moves, initialisation and mutability

Which variables have a value at each point, and which parts of them were moved
away. Every use of a place needs its value, and every write a place that may be
written.
-/

namespace RustLight.BorrowCheck

/-- What an error is about: a loan when it is made and when it becomes a full one, at
the point `n`; a loan when the storage it is of ends; the use of a place after some
moves; a variable that has no value yet; or something else. -/
inductive Cause
  | Borrowed (l n : Nat)
  | Activated (l n : Nat)
  | Ended (l : Nat)
  | Moved (moves : Bits) (p : Place)
  | Unset (x : Nat)
  | Other
  deriving Repr, BEq, Inhabited

/-- An error: where it is in the source, the code of rustc, and the message. -/
structure Fault where
  pos : Nat
  code : String
  what : String
  cause : Cause := .Other
  deriving Repr, Inhabited

def err (pos : Nat) (code what : String) : Fault := { pos, code, what }

/-! ## Names -/

/-- A place for a message. -/
def show_place (ge : Genv) (g : Graph) (p : Place) : String :=
  let root := match (g.locals.getD p.root default).name with
    | some (.Local s _) | some (.Raw s) => show_symbol ge.symbols s
    | _ => "value"
  "`" ++ p.path.foldl (fun s x => match x with
    | .Field _ (.NamedField n) => s!"{s}.{show_symbol ge.symbols n}"
    | .Field _ (.TupleIdx i) => s!"{s}.{i}"
    | .Deref => s!"*{s}"
    | .Index | .Elem _ _ _ => s!"{s}[_]"
    | .Part _ _ _ => s!"{s}[..]") root ++ "`"

/-! ## What has a value -/

/-- What is known before a point. `gone`: the moves, by their number, whose place
may be without a value because of them; `unset`: the variables that may not have
a value yet; `written`: those that may have got one since their storage began;
`present`: those with something left to drop. -/
structure Known where
  gone : Bits := 0
  unset : Bits := 0
  written : Bits := 0
  present : Bits := 0
  deriving Repr, BEq, Inhabited

def Known.join (a b : Known) : Known :=
  ⟨a.gone ||| b.gone, a.unset ||| b.unset, a.written ||| b.written, a.present ||| b.present⟩

/-- Why the value cannot be moved out of a place, along the way to it. -/
def illegal_move (ge : Genv) : List Proj → List RTy → Option (String × String)
  | x :: xs, t :: ts => match x, t.con with
    | .Deref, .Ref _ => some ("E0507", "which is behind a reference")
    | .Deref, .Ptr _ => some ("E0507", "which is behind a raw pointer")
    | .Index, _ | .Elem _ _ _, .Slice | .Part _ _ _, .Slice =>
      some ("E0508", "which is an element of an array or a slice")
    | .Field _ _, .Adt p =>
      if has_drop_impl ge p then some ("E0509", "whose type implements the `Drop` trait") else illegal_move ge xs ts
    | _, _ => illegal_move ge xs ts
  | _, _ => none

/-- The types around a place, from the root on. -/
def Graph.around (g : Graph) (ge : Genv) (p : Place) : List RTy := heads ge (g.locals.getD p.root default).ty p.path

def Graph.illegal_move (g : Graph) (ge : Genv) (p : Place) : Option (String × String) :=
  BorrowCheck.illegal_move ge p.path (g.around ge p)

/-- What has no value after a move out of `p`: a union is moved as a whole. -/
def Graph.moved (g : Graph) (ge : Genv) (p : Place) : Place :=
  { p with path := ((p.path.zip (g.around ge p)).takeWhile fun (_, t) => !of_union ge t).map (·.1) }

/-- `p` is a field of a union. -/
def Graph.in_union (g : Graph) (ge : Genv) (p : Place) : Bool := (g.around ge p).getLast?.any (of_union ge)

/-- What has a value after an assignment to `p`: the union, if it is a field of one. -/
def Graph.filled (g : Graph) (ge : Genv) (p : Place) : Place :=
  if g.in_union ge p then { p with path := p.path.dropLast } else p

/-- What has to have a value before an assignment to `p`, if something is moved out of
it: what is around `p`, but not a union that `p` is a field of, unless it is dropped by an
implementation of `Drop`. -/
def Graph.needed (g : Graph) (ge : Genv) : Nat → Place → Option Place
  | 0, _ => none
  | k + 1, p =>
    let around := { p with path := p.path.dropLast }
    let dropped := match (g.around ge p).getLast?.map (·.con) with
      | some (.Adt q) => has_drop_impl ge q
      | _ => false
    if p.path.isEmpty then none
    else if g.in_union ge p && !dropped then g.needed ge k around else some around

/-- The places something is moved out of, by variable, each with a number and the
point. A move that is an error by itself leaves the value where it is. -/
abbrev MoveTable := Array (List (Nat × Nat × Place))

def move_table (ge : Genv) (g : Graph) : MoveTable :=
  let moves := g.nodes.toList.zipIdx.flatMap fun (n, point) => n.acts.filterMap fun a => match a with
    | .Move p => if (g.illegal_move ge p).isNone then some (point, g.moved ge p) else none
    | _ => none
  moves.zipIdx.foldl (fun table (m, i) => table.modify m.2.root ((i, m) :: ·)) (Array.replicate g.locals.size [])

/-- The moves of a place that `test` holds of. -/
def moves_where (table : MoveTable) (root : Nat) (test : Place → Bool) : Bits :=
  Bits.of (((table.getD root []).filter fun (_, _, q) => test q).map (·.1))

/-- The move of the place at the point `i`. -/
def move_at (table : MoveTable) (i : Nat) (p : Place) : Bits :=
  Bits.of (((table.getD p.root []).filter fun (_, j, q) => i == j && p == q).map (·.1))

def set_variable (table : MoveTable) (x : Nat) (s : Known) : Known :=
  let one := Bits.one x
  { gone := s.gone.without (moves_where table x fun _ => true), unset := s.unset.without one
    written := s.written ||| one, present := s.present ||| one }

def known_step (ge : Genv) (g : Graph) (table : MoveTable) (i : Nat) (s : Known) (a : Act) : Known :=
  match a with
  | .Move p =>
    let p := g.moved ge p
    { s with
      gone := s.gone.without (moves_where table p.root p.contains) ||| move_at table i p
      present := if p.path.isEmpty then s.present.without (Bits.one p.root) else s.present }
  | .Assign p =>
    let p := g.filled ge p
    if p.path.isEmpty then set_variable table p.root s
    else { s with gone := s.gone.without (moves_where table p.root p.contains) }
  | .Given x => set_variable table x s
  | .Drop x => { s with present := s.present.without (Bits.one x) }
  | .Dead x =>
    let one := Bits.one x
    { gone := s.gone.without (moves_where table x fun _ => true), unset := s.unset ||| one
      written := s.written.without one, present := s.present.without one }
  | _ => s

/-- What is known before every point that is reached. -/
def known_states (ge : Genv) (g : Graph) (table : MoveTable) : Array (Option Known) :=
  let first : Known := { unset := (1 <<< g.locals.size) - 1 }
  let start := g.entries.foldl (fun (a : Array (Option Known)) i => a.setIfInBounds i (some first))
    (Array.replicate g.nodes.size none)
  flow Known.join (fun n s => (g.nodes.getD n default).acts.foldl (known_step ge g table n) s) g.succs g.order
    (g.nodes.size + 1) start

/-! ## Uses without a value -/

/-- The place, or the whole array if it is an element that is not known. -/
def Place.known_part (p : Place) : Place := { p with path := p.path.takeWhile (· != .Index) }

/-- The place that the use of a place is said to be one of: the array for a part of it. -/
def Place.used (p : Place) : Place := match p.path.getLast? with
  | some (.Part _ _ _) => { p with path := p.path.dropLast }
  | _ => p

/-- The error of a use of the place at the point `i`, if a part of it may be without
a value. `around`: only what is around the place counts, as for an element that is
not known: there is a check of its own for the parts of the array. A move in an earlier round
of a loop is not to blame if there may be no value when the loop starts. -/
def missing_value (ge : Genv) (g : Graph) (table : MoveTable) (s : Known) (i pos : Nat) (p : Place)
    (around : Bool := false) : List Fault :=
  let known := p.known_part
  let moves := moves_where table p.root fun q =>
    q.overlaps known && (q.path.length ≤ known.path.length || !around && known == p)
  let unset := fun (_ : Unit) => s.unset.has p.root &&
    let first := ((known_states ge g.forward table).getD i none).getD {}
    first.gone &&& moves == 0 && first.unset.has p.root
  if s.gone &&& moves != 0 && !unset () then
    [⟨pos, "E0382", s!"use of moved value: {show_place ge g p}", .Moved (s.gone &&& moves) p.used⟩]
  else if s.unset.has p.root then
    [⟨pos, "E0381", s!"used binding {show_place ge g ⟨p.root, []⟩} isn't initialized", .Unset p.root⟩]
  else []

/-! ## Mutability -/

/-- The place may be written; the way to it is given from the last step back.
`owner`: the variable at the root is `mut`, or does not have to be. -/
def writable (owner : Bool) : List (Proj × RTy) → Bool
  | [] => owner
  | (.Deref, .mk (.Ref .Shared) _ _) :: _ | (.Deref, .mk (.Ptr .Shared) _ _) :: _ => false
  | (.Deref, .mk (.Ptr .Mut) _ _) :: _ => true
  | (.Deref, .mk (.Ref .Mut) _ _) :: more => writable true more
  | _ :: more => writable owner more

def writable_place (ge : Genv) (g : Graph) (p : Place) : Bool :=
  let l := g.locals.getD p.root default
  writable l.mutable (p.path.zip (heads ge l.ty p.path)).reverse

/-! ## The errors -/

def move_faults_at (ge : Genv) (g : Graph) (table : MoveTable) (i : Nat) (n : Node) (s : Known) (a : Act) : List Fault :=
  let missing := missing_value ge g table s i n.pos
  -- What never had a value is not said to be immutable.
  let set := fun (p : Place) => (g.locals.getD p.root default).body != n.body || s.written.has p.root
  match a with
  | .Read p | .Look p | .Check p => missing p
  | .Move p => match missing p, g.illegal_move ge p with
    | [], some (code, why) => [err n.pos code s!"cannot move out of {show_place ge g p}, {why}"]
    | faults, _ => faults
  | .Borrow l =>
    let loan := g.loans.getD l default
    missing loan.place ++
      if loan.kind == .Mut && !loan.closure && !writable_place ge g loan.place && set loan.place then
        [⟨n.pos, "E0596", s!"cannot borrow {show_place ge g loan.place} as mutable", .Borrowed l i⟩]
      else []
  | .Assign p =>
    let owner := g.locals.getD p.root default
    if p.path.isEmpty then
      if owner.mutable then []
      else if owner.body != n.body then [err n.pos "E0594" s!"cannot assign to {show_place ge g p}, as it is not declared as mutable"]
      else if s.written.has p.root then [err n.pos "E0384" s!"cannot assign twice to immutable variable {show_place ge g p}"]
      else []
    else (match g.needed ge p.path.length p with
        | some q => missing_value ge g table s i n.pos q true
        -- A union that never had a value does not get one by a field.
        | none => if s.gone &&& moves_where table p.root (fun _ => true) == 0 then missing ⟨p.root, []⟩ else []) ++
      if writable_place ge g p || !set p then []
      -- A closure that borrows the place already fails to do that.
      else if owner.body != n.body && g.loans.any fun l => l.closure && l.kind == .Mut && l.place.contains p &&
          !writable true (l.place.path.zip l.heads).reverse then
        [err n.pos "E0596" s!"cannot borrow {show_place ge g p} as mutable"]
      else [err n.pos "E0594" s!"cannot assign to {show_place ge g p}"]
  | _ => []

/-- rustc speaks once of the uses after the same moves: of the last one, but not of
one of the whole after one of a part. It speaks once of a variable without a value,
and of one that ends too early. -/
def add_fault (g : Graph) (faults : List Fault) (f : Fault) : List Fault :=
  match f.cause with
  | .Moved moves p =>
    let same := fun (f : Fault) => match f.cause with
      | .Moved moves' q => if moves == moves' && p.root == q.root then some q else none
      | _ => none
    match faults.findSome? same with
    | some q => if p.contains q then faults else f :: faults.filter fun f => (same f).isNone
    | none => f :: faults
  | .Unset x => if faults.any (·.cause == .Unset x) then faults else f :: faults
  | .Ended l =>
    let root := fun l => (g.loans.getD l default).place.root
    if faults.any fun f => match f.cause with
      | .Ended k => root k == root l
      | _ => false
    then faults else f :: faults
  | _ => f :: faults

/-- The errors at the points, without those that rustc leaves out. -/
def collect (g : Graph) (faults : Nat → List Fault) : List Fault :=
  ((g.orders.2.flatMap faults).foldl (add_fault g) []).reverse

/-- Several mutable borrows of a variable that is not `mut` are one error, at its
declaration. -/
def merge_immutable (g : Graph) (faults : List Fault) : List Fault :=
  let owner := fun (f : Fault) => match f.code, f.cause with
    | "E0596", .Borrowed l n =>
      let l := g.loans.getD l default
      let x := g.locals.getD l.place.root default
      if x.mutable || x.by_ref || x.body != (g.nodes.getD n default).body || !writable true (l.place.path.zip l.heads).reverse then none else some (l.place.root, x)
    | _, _ => none
  faults.map fun f => match owner f with
    | some (r, x) => if (faults.filter fun f => (owner f).any (·.1 == r)).length > 1 then { f with pos := x.pos } else f
    | none => f

def move_faults (ge : Genv) (g : Graph) (table : MoveTable) (states : Array (Option Known)) : List Fault :=
  merge_immutable g <| collect g fun i => match states.getD i none with
    | none => []
    | some s =>
      let n := g.nodes.getD i default
      (n.acts.foldl (fun (s, faults) a =>
        (known_step ge g table i s a, faults ++ move_faults_at ge g table i n s a)) (s, [])).2

end RustLight.BorrowCheck
