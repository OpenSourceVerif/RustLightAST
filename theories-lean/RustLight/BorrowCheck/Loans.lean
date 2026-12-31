import RustLight.BorrowCheck.Moves

/-!
# Loans

The regions are the least sets of points for which every reference that may still
be used lasts, and every constraint holds. A loan is in force as long as its
region goes on, and the places it is of are not replaced. Every access is
compared with the loans in force: the rules are those of `rustc_borrowck`.
-/

namespace RustLight.BorrowCheck

/-! ## Live variables -/

/-- The variables that a point uses, those it only drops, and those it gives a new
value. -/
def used_variables (g : Graph) (known : Known) (n : Node) : Bits × Bits × Bits :=
  n.acts.foldl (fun (uses, drops, defs) a =>
    let use := fun (p : Place) => (uses ||| Bits.one p.root, drops, defs)
    match a with
    | .Read p | .Move p | .Look p | .Check p | .Mention p _ => use p
    | .Borrow l => use (g.loans.getD l default).place
    | .Assign p => if p.path.isEmpty then (uses, drops, defs ||| Bits.one p.root) else use p
    | .Replace p => if p.path.isEmpty then
        (uses, if known.present.has p.root then drops ||| Bits.one p.root else drops, defs) else use p
    | .Drop x => (uses, if known.present.has x then drops ||| Bits.one x else drops, defs)
    | .Given x | .Dead x => (uses, drops, defs ||| Bits.one x)
    | .Activate _ _ => (uses, drops, defs)) (0, 0, 0)

/-- For every point the variables that may be used later, and those that may be
dropped later, with a value until then. -/
def live_variables (g : Graph) (known : Array (Option Known)) : Array (Bits × Bits) :=
  let facts := (g.nodes.toList.zip known.toList).toArray.map fun (n, s) =>
    let s := s.getD {}
    (used_variables g s n, s.present)
  let step := fun i ((live, dropped) : Bits × Bits) =>
    let ((uses, drops, defs), present) := facts.getD i default
    (uses ||| live.without defs, (drops ||| dropped.without defs) &&& present)
  let last := flow (fun (a, b) (c, d) => (a ||| c, b ||| d)) step g.preds g.order.reverse (g.nodes.size + 1)
    (Array.replicate g.nodes.size (some (0, 0)))
  last.mapIdx fun i s => step i (s.getD (0, 0))

/-! ## Regions -/

/-- The bit for the end of the caller's region `u`, after those of the points. -/
def end_bit (g : Graph) (u : Nat) : Nat := g.nodes.size + u

/-- The points where each region has to last, before the constraints. -/
def region_seeds (ge : Genv) (g : Graph) (live : Array (Bits × Bits)) : Array Bits :=
  let points := fun (test : Nat → Bool) => Bits.of (g.order.filter test)
  let add := fun (values : Array Bits) (rs : List Nat) (s : Bits) =>
    if s == 0 then values else rs.eraseDups.foldl (fun values r => values.modify r (· ||| s)) values
  let everywhere := points fun _ => true
  let start := (0 :: g.universal).foldl (fun values u => add values [u] (everywhere ||| Bits.one (end_bit g u)))
    (Array.replicate g.regions 0)
  let start := g.pinned.foldl (fun values (r, body) =>
    add values [r] (points fun i => (g.nodes.getD i default).body == body)) start
  g.locals.toList.zipIdx.foldl (fun values (l, x) =>
    let rs := free_regions l.ty
    if rs.isEmpty then values
    else
      let values := add values rs (points fun i => (live.getD i default).1.has x)
      add values ((dropped_regions ge l.ty).getD []) (points fun i => (live.getD i default).2.has x)) start

def solve_round (cs : List Constraint) (values : Array Bits) : Array Bits × Bool :=
  cs.foldl (fun (values, changed) c =>
    let old := values.getD c.longer 0
    let new := old ||| values.getD c.shorter 0
    if new == old then (values, changed) else (values.setIfInBounds c.longer new, true)) (values, false)

def solve_regions (cs : List Constraint) : Nat → Array Bits → Array Bits
  | 0, values => values
  | k + 1, values =>
    let (values, a) := solve_round cs values
    let (values, b) := solve_round cs.reverse values
    if a || b then solve_regions cs k values else values

/-- The shortest way from the region `r` to one that `goal` holds of. -/
def path_to (cs : List Constraint) (goal : Nat → Bool) : Nat → List Nat → List (Nat × List Constraint) → List Constraint
  | 0, _, _ => []
  | _, _, [] => []
  | k + 1, seen, (r, way) :: rest =>
    if goal r then way.reverse
    else
      let next := (cs.filter fun c => c.longer == r && !seen.contains c.shorter)
      let next := next.foldl (fun acc c => if acc.any (·.shorter == c.shorter) then acc else acc ++ [c]) []
      path_to cs goal k (next.map (·.shorter) ++ seen) (rest ++ next.map fun c => (c.shorter, c :: way))

/-- The constraint to blame for a way: a returned value, else the last one that is
an argument or an assignment. -/
def blame (way : List Constraint) : Option Constraint :=
  (way.find? (·.reason == .Return)).orElse fun _ =>
    (way.reverse.find? fun c => c.reason != .Other && c.reason != .Branch).orElse fun _ => way.getLast?

/-- Where the value that is returned is made: if it is that of branches, in one of
them. -/
def returned_at (way : List Constraint) : Nat :=
  (((way.reverse.takeWhile fun c => c.reason == .Return || c.reason == .Branch).find? (·.pos != 0)).map (·.pos)).getD 0

/-! ## Loans in force -/

/-- What is known for a graph once its regions are found. `lasts`: for every point
the loans whose region has the point; `live`: the variables used or dropped later. -/
structure Solution where
  constraints : List Constraint
  live : Array (Bits × Bits)
  values : Array Bits
  lasts : Array Bits
  deriving Inhabited

def solve (ge : Genv) (g : Graph) (known : Array (Option Known)) : Solution :=
  let reached := known.map (·.isSome)
  let constraints := g.constraints.toList.filter fun c => reached.getD c.node false
  let live := live_variables g known
  let values := solve_regions constraints (g.regions + 1) (region_seeds ge g live)
  let loans := g.loans.toList.zipIdx.map fun (l, i) => (values.getD l.region 0, i)
  { constraints, live, values
    lasts := (Array.range g.nodes.size).map fun n => Bits.of ((loans.filter fun (v, _) => v.has n).map (·.2)) }

/-- The loans of a part of the place, when the place gets a new value: they are of
the old one. An element is not known to be the same. -/
def ended_loans (g : Graph) (p : Place) : Bits :=
  if p.path.any (·.of_array) then 0
  else Bits.of ((g.loans.toList.zipIdx.filter fun (l, _) => p.contains l.place).map (·.2))

def loan_step (g : Graph) (s : Bits) (a : Act) : Bits :=
  match a with
  | .Borrow l => if (g.loans.getD l default).tracked then s ||| Bits.one l else s
  | .Activate l k => if s.has l then s.without (Bits.one l) ||| Bits.one k else s
  | .Assign p => s.without (ended_loans g p)
  | .Dead x => s.without (ended_loans g ⟨x, []⟩)
  | _ => s

/-- The loans in force before every point. -/
def loans_in_force (g : Graph) (sol : Solution) : Array Bits :=
  let start := g.entries.foldl (fun (a : Array (Option Bits)) i => a.setIfInBounds i (some 0))
    (Array.replicate g.nodes.size none)
  let states := flow (· ||| ·) (fun n s =>
    (g.nodes.getD n default).acts.foldl (loan_step g) (s &&& sol.lasts.getD n 0)) g.succs g.order (g.nodes.size + 1) start
  states.mapIdx fun n s => s.getD 0 &&& sol.lasts.getD n 0

/-! ## Conflicts -/

/-- Two borrows of the same place, the second while the first is in force. -/
def conflicting_borrows (name : String) (new old : Loan) : String × String :=
  if new.unique && old.unique then ("E0524", s!"two closures require unique access to {name} at the same time")
  else if new.unique then ("E0500", s!"closure requires unique access to {name} but it is already borrowed")
  else if old.unique then ("E0501", s!"cannot borrow {name} because a previous closure requires unique access")
  else match new.kind, old.kind with
    | .Mut, .Mut => ("E0499", s!"cannot borrow {name} as mutable more than once at a time")
    | .Mut, .Shared => ("E0502", s!"cannot borrow {name} as mutable because it is also borrowed as immutable")
    | .Shared, _ => ("E0502", s!"cannot borrow {name} as immutable because it is also borrowed as mutable")

/-- The regions that go on after the point `n` because a variable is used or dropped
later. A variable whose value goes out of the body as a whole does not count. -/
def used_later (ge : Genv) (g : Graph) (sol : Solution) (n body : Nat) : List Nat :=
  let (uses, drops) := sol.live.getD n (0, 0)
  let inside := Bits.of (g.order.filter fun i => (g.nodes.getD i default).body == body)
  let outside := fun r =>
    let v := sol.values.getD r 0
    v >>> g.nodes.size != 0 || (body != 0 && v &&& inside == inside)
  g.locals.toList.zipIdx.flatMap fun (l, x) =>
    let rs := free_regions l.ty
    if rs.all outside then []
    else if uses.has x then rs
    else if drops.has x then (dropped_regions ge l.ty).getD []
    else []

/-- The error when the storage of the variable of loan `i` ends, or its value is
dropped, while the loan is in force. If the reference goes out of the body, how it
does decides. -/
def outlived (ge : Genv) (g : Graph) (sol : Solution) (n : Nat) (l : Loan) (i : Nat) : Fault :=
  let name := show_place ge g l.place
  let body := (g.nodes.getD n default).body
  let later := used_later ge g sol n body
  let outside := fun r => r == 0 || g.universal.contains r || (body != 0 && g.pinned.contains (r, body))
  let way := path_to sol.constraints (fun r => later.contains r || outside r) (g.regions + 1) [l.region] [(l.region, [])]
  let last := (way.getLast?.map (·.shorter)).getD l.region
  let blamed := if later.contains last then none else blame way
  let reason := blamed.map (·.reason)
  let dropped := (l.place.path.zip l.heads).any fun (x, t) => match x, t.con with
    | .Field _ _, .Adt p => has_drop_impl ge p
    | _, _ => false
  let (code, what) :=
    if dropped then ("E0713", s!"borrow may still be in use when destructor runs")
    else if l.closure && (reason == some .Return || reason == some .Argument) then
      ("E0373", s!"closure may outlive the current function, but it borrows {name}, which is owned by the current function")
    else if reason == some .Return then ("E0515", s!"cannot return value referencing local variable {name}")
    else if (g.locals.getD l.place.root default).name.isNone then ("E0716", "temporary value dropped while borrowed")
    else ("E0597", s!"{name} does not live long enough")
  if body != 0 && (code == "E0597" || code == "E0716") && reason == some .Assignment && last != 0 && !g.universal.contains last then
    ⟨(blamed.map (·.pos)).getD l.pos, "E0521", "borrowed data escapes outside of closure", .Ended i⟩
  else ⟨if code == "E0515" then returned_at way else l.pos, code, what, .Ended i⟩

def loan_faults_at (ge : Genv) (g : Graph) (sol : Solution) (known : Known) (k : Nat) (n : Node)
    (inForce : List (Loan × Nat)) (a : Act) : List Fault :=
  let hits := fun (p : Place) (d : Depth) (test : Loan → Bool) =>
    inForce.filter fun (l, _) => test l && l.touches ge p d
  let writes := fun (l : Loan) => l.kind == .Mut && !l.reserved
  let report := fun code what (ls : List (Loan × Nat)) => if ls.isEmpty then [] else [err n.pos code what]
  let name := show_place ge g
  let used := fun p => s!"cannot use {name p} because it was mutably borrowed"
  let written := fun p => s!"cannot assign to {name p} because it is borrowed"
  let against := fun (new : Loan) (cause : Cause) (olds : List (Loan × Nat)) => match olds with
    | [] => []
    | (old, _) :: _ =>
      let (code, what) := conflicting_borrows (name new.place) new old
      [Fault.mk n.pos code what cause]
  let ends := fun (ls : List (Loan × Nat)) => (ls.take 1).map fun (l, i) => outlived ge g sol k l i
  match a with
  | .Read p => report "E0503" (used p) (hits p .Deep writes)
  | .Look p => report "E0503" (used p) (hits p .Shallow writes)
  | .Move p => report "E0505" s!"cannot move out of {name p} because it is borrowed" (hits p .Deep fun _ => true)
  | .Assign p => report "E0506" (written p) (hits p .Shallow fun _ => true)
  | .Replace p => report "E0506" (written p) (hits p .Dropping fun _ => true)
  | .Borrow i =>
    let l := g.loans.getD i default
    against l (.Borrowed i k) (hits l.place .Deep fun old => match l.kind with
      | .Shared => writes old
      | .Mut => !l.reserved || old.kind == .Mut)
  | .Activate i j =>
    let l := g.loans.getD j default
    if !l.tracked then []
    else against l (.Activated i k) (inForce.filter fun (old, o) => o != i && o != j && old.touches ge l.place .Deep)
  | .Drop x => if known.present.has x then ends (hits ⟨x, []⟩ .Dropping fun _ => true) else []
  | .Dead x => ends (hits ⟨x, []⟩ .Shallow fun _ => true)
  | .Check _ | .Mention _ _ | .Given _ => []

def loan_faults (ge : Genv) (g : Graph) (known : Array (Option Known)) (sol : Solution) : List Fault :=
  let force := loans_in_force g sol
  -- Of several loans, rustc speaks of the one it found first.
  let numbered := g.orders.1.flatMap fun n => (g.nodes.getD n default).acts.flatMap fun a => match a with
    | .Borrow l => if (g.loans.getD l default).reserved then [l, l + 1] else [l]
    | _ => []
  let all := numbered.map fun l => (g.loans.getD l default, l)
  collect g fun k => match known.getD k none with
    | none => []
    | some s =>
      let n := g.nodes.getD k default
      let loans := force.getD k 0
      if loans == 0 then []
      else
        let ls := all.filter fun (_, i) => loans.has i
        n.acts.flatMap (loan_faults_at ge g sol s k n ls)

/-- What a closure lends of its own goes on after the call. -/
def kept_faults (g : Graph) (sol : Solution) : List Fault :=
  g.kept.filterMap fun (l, exit, changes) =>
    let r := (g.loans.getD l default).region
    if !(sol.values.getD r 0).has exit then none
    else
      let body := (g.nodes.getD exit default).body
      let way := path_to sol.constraints (fun r => g.pinned.contains (r, body)) (g.regions + 1) [r] [(r, [])]
      match blame way with
      | some c =>
        if c.reason == .Argument || c.reason == .Assignment then
          some (err c.pos "E0521" "borrowed data escapes outside of closure")
        else some (err (returned_at way) "lifetime" (if changes then "captured variable cannot escape `FnMut` closure body"
          else "lifetime may not live long enough"))
      | none => none

/-! ## The regions of the caller -/

/-- What the signature of the body says. `regions` are the regions for those that
it binds, `outlives` what is known of them. -/
structure Promise where
  sig : Sig
  receiver : Bool := false
  regions : List Nat := []
  outlives : List (Nat × Nat) := []
  deriving Inhabited

/-- The signature says that `a` outlives `b`. -/
def Promise.knows (p : Promise) : Nat → List Nat → List Nat → Nat → Bool
  | 0, _, _, _ => true
  | _, _, [], _ => false
  | k + 1, seen, a :: rest, b =>
    a == b || a == 0 ||
      let next := (p.outlives.filter fun (x, y) => x == a && !seen.contains y).map (·.2)
      p.knows k (next ++ seen) (rest ++ next) b

/-- The body needs `a` to outlive `b`, because of the constraints on the `way`, and
the signature does not say so. -/
def broken_promise (p : Promise) (a b : Nat) (way : List Constraint) : Fault :=
  let blamed := blame way
  let pos := if blamed.any (·.reason == .Return) then returned_at way else (blamed.map (·.pos)).getD 0
  let index := fun r => p.regions.idxOf? r
  let has_name := fun r => (index r).any (· < p.sig.names.length)
  -- A lifetime that is left out, of a parameter that has nothing to do with the result.
  let anonymous := fun r => match index r with
    | none => false
    | some i => i ≥ p.sig.names.length && !(all_regions p.sig.ret).contains (.Bound i) &&
        ((p.sig.args.drop (if p.receiver then 1 else 0)).any fun t => (all_regions t).contains (.Bound i))
  if (has_name b && anonymous a) || (has_name a && anonymous b) then
    err pos "E0621" "explicit lifetime required in the type of a parameter"
  else if b == 0 && blamed.any (·.reason == .Argument) then
    err pos "E0521" "borrowed data escapes outside of function"
  else err pos "lifetime" "lifetime may not live long enough"

/-- One error for each region of the signature. -/
def promise_faults (g : Graph) (sol : Solution) (p : Promise) : List Fault :=
  p.regions.filterMap fun a =>
    let broken := (0 :: p.regions).filter fun b => a != b && (sol.values.getD a 0).has (end_bit g b) &&
      !p.knows (p.outlives.length + 2) [a] [a] b
    let way := path_to sol.constraints broken.contains (g.regions + 1) [a] [(a, [])]
    ((way.getLast?.map (·.shorter)).orElse fun _ => broken.head?).map fun b => broken_promise p a b way

end RustLight.BorrowCheck
