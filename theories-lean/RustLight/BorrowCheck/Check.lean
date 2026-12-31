import RustLight.BorrowCheck.Lower
import RustLight.BorrowCheck.Loans
import RustLight.BorrowCheck.Packed

/-!
# The borrow check

It runs after elaboration and before the run, on every function that the run may
call, once for its type arguments. rustc checks a generic function once, for all
of them; here a type parameter only keeps what its bounds say (`Con.Param`).

What the checker does not know, it accepts. This is accepted, although rustc rejects it:

* A closure that lends or keeps a parameter which is a reference: `|x: &i32| x`,
  `|x: &i32| v.push(x)` (E0521 or an error of a lifetime). The regions of the
  parameters are found like those of variables, and are not new for every call.
* A guard that assigns to what is matched (E0510).
* An assignment to a reference that a closure compares, as `p == &3` does (E0506):
  the closure is said to read it, and in rustc it borrows it.
* A `*mut T` that becomes a `*const T` without a cast forgets the regions in `T`.
* What a panic ends and drops when it leaves the function: it is not in the graph. This is seen only if the
  function does not return after a variable of it was lent to the caller, as in `*r = &x; loop {}` (E0597).

Of several errors in one function another one than in rustc may come first, for
instance if a variable is lent to the caller by more than one `return`.
-/

namespace RustLight.BorrowCheck

/-- What there is to know of a function besides its elaborated body: the generics
and the bounds that hold in it, the type of its implementation as written, with the
module it is written in, its signature. -/
structure Declared where
  gparams : List Gparam
  preds : List Wpred
  head : Option (PathId × Ty)
  sig : FnSig

def declared (prog : Program) : FnKey → Option Declared
  | .Fn p _ blocks => do
    let (_, m, f) ← function_context { prog.ge with block_functions := blocks } p
    some ⟨f.sig.gparams, f.sig.preds, (prog.ge.fn_impls.lookup p).map fun (_, t) => (m, t), f.sig⟩
  | .Method tr t n ts => do
    let (_, _, f) ← method_instance { prog.ge with late_types := true } tr t n ts
    let (m, i) ← prog.ge.impl_table.find? fun i => (match_impl prog.ge tr t i).isSome
    match i with
    | .IImpl _ gs _ head ws _ => some ⟨gs ++ f.sig.gparams, ws ++ f.sig.preds, some (m, head), f.sig⟩
    | _ => none

/-- The bounds say that the type parameter `n` is `Copy`. -/
def Declared.copies (d : Declared) (ge : Genv) (m : PathId) (n : TyvarId) : Bool :=
  let is_param := fun (t : Ty) => match t with
    | .TyVar v => v == n
    | .TyAdt p [] => p.written_path == [n]
    | _ => false
  d.gparams.any (fun g => match g with
    | .GPType v bs => v == n && copy_bound ge m bs
    | _ => false) ||
  d.preds.any fun w => match w with
    | .WType t bs => is_param t && copy_bound ge m bs
    | _ => false

/-- The graph of a function, and what its signature says. -/
def graph_of (prog : Program) (vt : Variances) (key : FnKey) (i : Instance) : Except Stop (Graph × Promise) := do
  let some d := declared prog key | .error (.Unknown "a declaration")
  let ge := i.scope
  let build : B Promise := do
    let cx : Cx := { prog, vt, env := { ge, module := i.module } }
    -- The type arguments, with regions that are not known.
    let types ← i.theta.mapM fun (n, t) => return (n, RTy.mk (.Param (d.copies ge i.module n)) [] [← erased cx t])
    let of_params := (← get).regions
    let env := { cx.env with types }
    let some sig := read_sig env d.head { d.sig with gparams := d.gparams, preds := d.preds }
      | throw (.Error 0 "E0106" "missing lifetime specifier")
    let first := (← get).regions
    let here ← sig.instantiate fresh
    let regions := (List.range sig.count).map (first + ·)
    let env := { env with lifetimes := sig.names.zip (regions.map .Free) }
    let env ← do match d.head with
      | some (m, t) =>
        pure { env with self := some (← read_ty fresh fresh (read_fuel ge t) { env with module := m } fresh t) }
      | none => pure env
    modify fun b => { b with universal := (List.range (first + sig.count)).drop 1 }
    if d.sig.is_value then build_item { cx with env } here.ret (.mk (.EBlock i.body) (some i.ret))
    else build_function { cx with env } here (i.params.map (·.1)) i.body
    let known := here.outlives ++ (here.ret :: here.args).flatMap (implied_outlives ge 6)
    return {
      sig, regions
      receiver := match d.sig.args with
        | (p, _) :: _ => is_receiver ge p
        | [] => false
      outlives := known.filterMap fun (a, b) => match a, b with
        | .Free a, .Free b => if of_params ≤ a || a == 0 then some (a, b) else none
        | _, _ => none }
  let (promise, b) ← build.run {}
  return (b.toGraph, promise)

/-- The graph of the value of a constant or a static. -/
def graph_of_item (prog : Program) (vt : Variances) (p : PathId) (e : Expr) : Except Stop Graph := do
  let (ge, m) := item_context prog.ge p
  let some t := typeof_expr e | .error (.Unknown "an expression without a type")
  let cx : Cx := { prog, vt, env := { ge, module := m } }
  let (_, b) ← (build_item cx (erased_static cx t) e).run {}
  return b.toGraph

mutual

def adts_in : RTy → List PathId
  | .mk c _ ts => (match c with
    | .Adt p => [p]
    | _ => []) ++ adts_in_list ts

def adts_in_list : List RTy → List PathId
  | [] => []
  | t :: ts => adts_in t ++ adts_in_list ts

end

/-- An error that follows from another one: a variable ends while it is borrowed, and
the borrow is an error by itself; a two-phase borrow becomes a full one, and there
is an error with that place already. -/
def Fault.follows (g : Graph) (wrong : List (Nat × Nat)) (f : Fault) : Bool :=
  let place := fun l => (g.loans.getD l default).place
  match f.cause with
  | .Ended l => wrong.any (·.1 == l) && (place l).path.isEmpty
  | .Activated l n => wrong.any fun (w, m) => m < n && (g.loans.getD w default).reserved && place w == place l
  | _ => false

/-- All the errors of a graph. -/
def graph_faults (ge : Genv) (g : Graph) (p : Promise) : List Fault :=
  let table := move_table ge g
  let known := known_states ge g table
  let sol := solve ge g known
  let types := (g.locals.toList.flatMap fun l => adts_in l.ty).eraseDups.filter (lacks_lifetime ge)
  let faults := types.map (fun _ => err 0 "E0106" "missing lifetime specifier") ++
    loan_faults ge g known sol ++ move_faults ge g table known ++ promise_faults g sol p ++ kept_faults g sol ++
    packed_faults ge g
  let wrong := faults.filterMap fun f => match f.cause with
    | .Borrowed l n => some (l, n)
    | _ => none
  faults.filter fun f => !f.follows g wrong

/-- The error that comes first in the source. -/
def first_fault : List Fault → Option Fault
  | [] => none
  | f :: fs => some (fs.foldl (fun best f => if f.pos < best.pos then f else best) f)

/-- What is written in the library is right. -/
def is_trusted (ge : Genv) (m : PathId) : Bool := ["", "std"].isPrefixOf (path_names ge.symbols m)

def faults_of {α : Type} (faults : α → List Fault) : Except Stop α → List Fault × Option String
  | .error (.Error pos code what) => ([err pos code what], none)
  | .error (.Unknown what) => ([], some what)
  | .ok a => (faults a, none)

/-- The errors of an instance; what stopped the checker, if it did. -/
def instance_faults (prog : Program) (vt : Variances) (key : FnKey) (i : Instance) : List Fault × Option String :=
  if is_trusted prog.ge i.module then ([], none)
  else faults_of (fun (g, p) => graph_faults prog.ge g p) (graph_of prog vt key i)

/-- The errors in the value of a constant or a static. -/
def item_faults (prog : Program) (vt : Variances) (p : PathId) (e : Expr) : List Fault × Option String :=
  if is_trusted prog.ge p then ([], none)
  else faults_of (graph_faults prog.ge · { sig := { ret := plain .TyUnit } }) (graph_of_item prog vt p e)

end BorrowCheck

/-- Whether the functions of a program, its constants and its statics pass the borrow
check. The function of the run comes first. -/
def borrow_check (prog : Program) : Except Refusal Unit := do
  let ge := prog.ge
  let vt := BorrowCheck.variance_table ge
  let judge := fun (name : String) (faults : List BorrowCheck.Fault) => match BorrowCheck.first_fault faults with
    | none => .ok ()
    | some f => .error { stage := .borrow, function := name, why := s!"{f.code}: {f.what}" }
  for (key, i) in prog.instances.reverse do judge (show_key ge key) (BorrowCheck.instance_faults prog vt key i).1
  for (p, e) in prog.consts ++ prog.statics.map fun (p, _, _, e) => (p, e) do
    judge (show_path ge p) (BorrowCheck.item_faults prog vt p e).1

end RustLight
