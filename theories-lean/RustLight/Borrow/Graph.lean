import RustLight.Borrow.Signature

/-!
# Control-flow graphs

A body as a graph of simple actions on places, like the MIR of rustc. It is only
made for the borrow checker. The body of a closure is a part of its own in the
graph of the function around it: it uses the same variables and regions.
-/

namespace RustLight.Borrow

/-! ## Places -/

/-- A step into a place. A field of an enum belongs to a variant.

A pattern leads to known elements: `Elem i back least` is the `i`-th one, from the
end with `back`, of at least `least` elements. `Part lo hi back` are those from `lo`
on up to `hi`; with `back`, up to the last `hi` ones. In an array, whose length is
known, nothing is counted from the end. -/
inductive Proj
  | Field (variant : Option SymId) (f : Member)
  | Deref
  | Index
  | Elem (i : Nat) (back : Bool) (least : Nat)
  | Part (lo hi : Nat) (back : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The step leads to an element, or to some of them. -/
def Proj.of_array : Proj → Bool
  | .Index | .Elem _ _ _ | .Part _ _ _ => true
  | _ => false

/-- A local variable or temporary, and the way from there. -/
structure Place where
  root : Nat
  path : List Proj := []
  deriving Repr, BEq, DecidableEq, Inhabited

def Place.step (p : Place) (x : Proj) : Place := { p with path := p.path ++ [x] }

/-- Both steps from the same place may lead to the same place. The fields of two
variants never do, since a value is of one variant; two elements may, unless it is
known which ones they are. -/
def Proj.meets : Proj → Proj → Bool
  | .Field v f, .Field w g => v == w && f == g
  | .Deref, .Deref => true
  | .Elem i false n, .Elem j true m | .Elem j true m, .Elem i false n => max n m ≤ i + j + 1
  | .Elem i _ _, .Elem j _ _ => i == j
  | .Elem i false _, .Part lo hi back | .Part lo hi back, .Elem i false _ => lo ≤ i && (back || i < hi)
  | .Elem i true _, .Part _ hi true | .Part _ hi true, .Elem i true _ => hi ≤ i
  | .Part a b false, .Part c d false => c < b && a < d
  | x, y => x.of_array && y.of_array

/-- `p` is `q` or a place around it. -/
def Place.contains (p q : Place) : Bool := p.root == q.root && p.path.isPrefixOf q.path

/-- One of the places may be in the other one, or they may share elements. -/
def Place.overlaps (p q : Place) : Bool := p.root == q.root && (p.path.zip q.path).all fun (x, y) => x.meets y

/-- The type of a step into a place of type `t`. -/
def project (ge : Genv) (t : RTy) (x : Proj) : Option RTy :=
  let .mk c rs ts := strip t
  match c, x with
  | .Ref _, .Deref | .Ptr _, .Deref | .Box, .Deref | .Rc, .Deref => ts.head?
  | .Array _, .Index | .Array _, .Elem _ _ _ | .Slice, .Index | .Slice, .Elem _ _ _ => ts.head?
  | .Array _, .Part lo hi _ => some (.mk (.Array (hi - lo)) [] ts)
  | .Slice, .Part _ _ _ => some (.mk .Slice [] ts)
  | .Tuple, .Field _ (.TupleIdx i) => ts[i]?
  | .Adt p, .Field v f => (ctor_fields ge (p ++ v.toList) rs ts).lookup f
  | _, _ => none

/-- The heads of the types around a place, from the root on, one for each step. -/
def heads (ge : Genv) (t : RTy) : List Proj → List RTy
  | [] => []
  | x :: xs => strip t :: match project ge t x with
    | some u => heads ge u xs
    | none => []

def project_all (ge : Genv) (t : RTy) (path : List Proj) : Option RTy := path.foldlM (project ge) t

/-! ## Actions -/

/-- A borrow. `reserved`: a two-phase borrow, which only counts as a read until
the reference is used. `tracked` is false if the place is behind a shared
reference or a raw pointer, and for `&raw`: then what happens to the place later
does not matter. `raw`: the borrow is a `&raw`. `unique`: a closure writes through a `&mut` whose
variable is not `mut`. -/
structure Loan where
  place : Place
  kind : Mut
  region : Nat
  reserved : Bool := false
  tracked : Bool := true
  raw : Bool := false
  closure : Bool := false
  unique : Bool := false
  heads : List RTy := []
  pos : Nat := 0
  deriving Repr, Inhabited

/-- What happens at a point. Loans are given by their number.

* `Look`: read which variant is there; `Check`: the place has to have a value;
  `Mention`: nothing but a use of the variable; `whole`: a closure captures all of the place.
* `Activate l k`: the reserved loan `l` becomes the loan `k`.
* `Replace`: the drop of the old value before an assignment.
* `Given`: a variable that has its value from outside of the body.
* `Dead`: the storage of a variable ends. -/
inductive Act
  | Read (p : Place)
  | Move (p : Place)
  | Look (p : Place)
  | Check (p : Place)
  | Mention (p : Place) (whole : Bool := false)
  | Borrow (l : Nat)
  | Activate (l k : Nat)
  | Assign (p : Place)
  | Replace (p : Place)
  | Given (x : Nat)
  | Drop (x : Nat)
  | Dead (x : Nat)
  deriving Repr, BEq, Inhabited

/-- A point: what happens there, the points after it, the place in the source,
and the body it is in (0 for the function, then one for each closure). -/
structure Node where
  acts : List Act := []
  succs : List Nat := []
  pos : Nat := 0
  body : Nat := 0
  deriving Repr, Inhabited

/-- A variable of the source, declared at `pos`, or a temporary if there is no name.
`by_ref`: a pattern makes it a reference to what it matches. -/
structure Local where
  name : Option Name := none
  pos : Nat := 0
  by_ref : Bool := false
  mutable : Bool := true
  ty : RTy
  body : Nat := 0
  deriving Repr, Inhabited

/-- Why a region has to outlive another one. `Branch`: the value of a branch is that
of the whole expression. -/
inductive Reason
  | Return | Argument | Assignment | Branch | Other
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `longer` outlives `shorter`; `node` is where that is asked, and `pos` the
expression that asks for it. -/
structure Constraint where
  longer : Nat
  shorter : Nat
  reason : Reason
  node : Nat
  pos : Nat
  deriving Repr, Inhabited

/-- `universal`: the regions that come with the signature of the function.
`pinned`: regions that last at every point of a body, since they come from
outside of it; `kept`: the loans in a closure of what is its own, with the point
where a call ends, and whether it is a `FnMut`; `loops`: the first point of each
loop, and the one before it. -/
structure Graph where
  nodes : Array Node := #[]
  locals : Array Local := #[]
  loans : Array Loan := #[]
  constraints : Array Constraint := #[]
  regions : Nat := 1
  entries : List Nat := []
  universal : List Nat := []
  pinned : List (Nat × Nat) := []
  kept : List (Nat × Nat × Bool) := []
  loops : List (Nat × Nat) := []
  deriving Repr, Inhabited

/-! ## Conflicts of places -/

/-- How far an access goes. `Shallow`: the place without what a pointer in it
leads to; `Deep`: all of it; `Dropping`: what the drop of the value touches. -/
inductive Depth
  | Shallow | Deep | Dropping
  deriving Repr, BEq, DecidableEq


/-- The type is a union: two of its fields share their memory. -/
def of_union (ge : Genv) (t : RTy) : Bool := match (strip t).con with
  | .Adt p => is_union ge p
  | _ => false

/-- An access to `p` touches the place of a loan (`places_conflict` in rustc). Another
field of a union is touched as a whole, as nothing is known of how the two overlap. -/
def Loan.touches (ge : Genv) (l : Loan) (p : Place) (d : Depth) : Bool :=
  let rec inside : List Proj → List RTy → Bool
    | [], _ => true
    | _, [] => false
    | x :: xs, t :: ts => match x, t.con with
      | .Deref, .Ref _ => d == .Deep && inside xs ts
      | .Deref, _ => d != .Shallow && inside xs ts
      | .Field _ _, .Adt p => (d == .Dropping && has_drop_impl ge p) || inside xs ts
      | _, _ => inside xs ts
  let rec along : List Proj → List RTy → List Proj → Bool
    | [], _, _ => true
    | _, [], _ => false
    | xs, ts, [] => inside xs ts
    | x :: xs, t :: ts, y :: ys => if x.meets y then along xs ts ys else of_union ge t
  l.place.root == p.root && along l.place.path l.heads p.path

/-! ## Data flow -/

/-- A set of numbers. -/
abbrev Bits := Nat

def Bits.has (s : Bits) (i : Nat) : Bool := s.testBit i
def Bits.one (i : Nat) : Bits := 1 <<< i
def Bits.of (is : List Nat) : Bits := is.foldl (fun s i => s ||| 1 <<< i) 0
/-- The numbers of `s` that are not in `t`. -/
def Bits.without (s t : Bits) : Bits := s ^^^ (s &&& t)

variable {σ : Type} [BEq σ]

/-- One pass over the points `order`: the state after each goes to `next`. -/
def flow_round (join : σ → σ → σ) (step : Nat → σ → σ) (next : Array (List Nat)) (order : List Nat)
    (states : Array (Option σ)) : Array (Option σ) × Bool :=
  order.foldl (fun (states, changed) n => match states.getD n none with
    | none => (states, changed)
    | some s =>
      let out := step n s
      (next.getD n []).foldl (fun (states, changed) k => match states.getD k none with
        | none => (states.setIfInBounds k (some out), true)
        | some old =>
          let new := join old out
          if new == old then (states, changed) else (states.setIfInBounds k (some new), true)) (states, changed))
    (states, false)

/-- The least solution of a data flow problem: the state before every point, or
`none` if nothing reaches it. -/
def flow (join : σ → σ → σ) (step : Nat → σ → σ) (next : Array (List Nat)) (order : List Nat) :
    Nat → Array (Option σ) → Array (Option σ)
  | 0, states => states
  | k + 1, states =>
    let (states, changed) := flow_round join step next order states
    if changed then flow join step next order k states else states

def Graph.succs (g : Graph) : Array (List Nat) := g.nodes.map (·.succs)

def Graph.preds (g : Graph) : Array (List Nat) :=
  g.nodes.toList.zipIdx.foldl (fun ps (n, i) => n.succs.foldl (fun ps k => ps.modify k (i :: ·)) ps)
    (Array.replicate g.nodes.size [])

def Graph.order (g : Graph) : List Nat := List.range g.nodes.size

/-- The graph without the steps back to the start of a loop. -/
def Graph.forward (g : Graph) : Graph :=
  { g with nodes := g.nodes.mapIdx fun n x =>
      { x with succs := x.succs.filter fun k => !g.loops.any fun (head, before) => k == head && n != before } }

/-- A walk through the points that a run may reach. `stack`: the points on the way,
with what still has to be visited after each; `found`: the points so far, the last
one first; `done`: those with nothing left after them, the last one first. -/
def Graph.walk (g : Graph) : Nat → List (Nat × List Nat) → Array Bool → List Nat → List Nat → List Nat × List Nat
  | 0, _, _, found, done | _, [], _, found, done => (found.reverse, done)
  | k + 1, (n, []) :: stack, seen, found, done => g.walk k stack seen found (n :: done)
  | k + 1, (n, m :: ms) :: stack, seen, found, done =>
    if seen.getD m true then g.walk k ((n, ms) :: stack) seen found done
    else g.walk k ((m, (g.nodes.getD m default).succs) :: (n, ms) :: stack) (seen.setIfInBounds m true) (m :: found) done

/-- The points in the two orders in which rustc goes through them: in the first it
numbers the loans, and in the second it looks for errors, where a point comes before
those that follow it, if there is no way back. -/
def Graph.orders (g : Graph) : List Nat × List Nat :=
  let edges := g.nodes.foldl (fun k n => k + n.succs.length + 1) 1
  (g.entries.map fun e => g.walk edges [(e, (g.nodes.getD e default).succs)]
    ((Array.replicate g.nodes.size false).setIfInBounds e true) [e] []).foldr
    (fun (a, b) (c, d) => (a ++ c, b ++ d)) ([], [])

/-- The points that a run may reach. -/
def Graph.reachable (g : Graph) : Array Bool :=
  let start := g.entries.foldl (fun (a : Array (Option Unit)) i => a.setIfInBounds i (some ()))
    (Array.replicate g.nodes.size none)
  (flow (fun _ _ => ()) (fun _ _ => ()) g.succs g.order (g.nodes.size + 1) start).map (·.isSome)

end RustLight.Borrow
