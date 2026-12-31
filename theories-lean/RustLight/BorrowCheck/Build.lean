import RustLight.BorrowCheck.Graph
import RustLight.Program.Places

/-!
# From a body to its graph

The order of evaluation and the scopes are those of `Eval/Execute.lean`. A value whose
type has regions, or whose drop does something, is kept in a temporary until it
is taken: so the regions last from where it is made to where it is used.
-/

namespace RustLight.BorrowCheck

/-- Why there is no graph: an error of the program, or something the checker does
not know; a body with that is accepted. -/
inductive Stop
  | Error (pos : Nat) (code what : String)
  | Unknown (what : String)
  deriving Repr, Inhabited

/-- A place to go to: the point, and how many scopes there are around it. -/
structure Target where
  node : Nat
  depth : Nat
  deriving Inhabited

/-- A loop, or a block with a label: where `break` and `continue` go, and the variable
for the value of `break`. A block has no `continue`. -/
structure LoopInfo where
  label : Option SymId
  leave : Target
  again : Option Target
  value : Nat
  deriving Inhabited

/-- `cur`: the point after which the next one comes; `scopes`: the variables to
end in every scope, innermost first; `inside`: the loops around it; `next_pos`: the
expressions are numbered in the order of the source. -/
structure Build extends Graph where
  cur : Nat := 0
  body : Nat := 0
  bodies : Nat := 1
  scopes : List (List Nat) := []
  inside : List LoopInfo := []
  next_pos : Nat := 1
  deriving Inhabited

abbrev B := StateT Build (Except Stop)

/-- Where an expression stands. `ret` is the variable for the result of the body,
`exit` the point where it ends. -/
structure Cx where
  prog : Program
  vt : Variances
  env : TyEnv
  vars : List (Name × Place) := []
  ret : Nat := 0
  exit : Nat := 0
  deriving Inhabited

def Cx.ge (cx : Cx) : Genv := cx.prog.ge

/-- A value: its type, what taking it does, and the expression that made it. -/
structure Val where
  ty : RTy
  take : List Act := []
  pos : Nat := 0
  deriving Repr, Inhabited

def unit : Val := { ty := plain .TyUnit }

def unknown {α} (what : String) : B α := throw (.Unknown what)

/-! ## Points -/

/-- The number of the next expression. -/
def tick : B Nat := modifyGet fun b => (b.next_pos, { b with next_pos := b.next_pos + 1 })

/-- An assignment: `right` comes first, but stands after `left`, which has the size
`n`. -/
def right_first {α β} (n : Nat) (right : B α) (left : B β) : B (α × β) := do
  let here := (← get).next_pos
  modify ({ · with next_pos := here + n })
  let v ← right
  let after := (← get).next_pos
  modify ({ · with next_pos := here })
  let p ← left
  modify ({ · with next_pos := after })
  return (v, p)

/-- A new point that nothing leads to yet. -/
def label : B Nat := modifyGet fun b => (b.nodes.size, { b with nodes := b.nodes.push { body := b.body } })

def start (n : Nat) : B Unit := modify ({ · with cur := n })

/-- A step from the current point to `n`. -/
def edge (n : Nat) : B Unit := modify fun b =>
  { b with nodes := b.nodes.modify b.cur fun x => { x with succs := n :: x.succs } }

/-- Go on at `n`; what comes next in the source is not reached from here. -/
def goto (n : Nat) : B Unit := do
  edge n
  start (← label)

def emit (pos : Nat) (acts : List Act) : B Unit := do
  let n ← label
  modify fun b => { b with nodes := b.nodes.modify n ({ · with acts, pos }) }
  edge n
  start n

/-! ## Regions -/

def fresh_var : B Nat := modifyGet fun b => (b.regions, { b with regions := b.regions + 1 })

def fresh : B Region := return .Free (← fresh_var)

/-- The type with new regions. -/
def renew : RTy → B RTy := map_regions fun
  | .Free _ => fresh
  | r => return r

def outlive (pos : Nat) (reason : Reason) (rs : List Outlives) : B Unit := modify fun b =>
  { b with constraints := rs.foldl (fun cs r => match r with
      | (.Free a, .Free c) =>
        if a == c || a == 0 then cs else cs.push { longer := a, shorter := c, reason, node := b.cur, pos }
      | _ => cs) b.constraints }

/-- A value of the first type becomes one of the second. -/
def constrain (cx : Cx) (pos : Nat) (reason : Reason) (t u : RTy) : B Unit := do
  if let some (f, wanted) := wrong_mode t u then
    throw (.Error pos f.code s!"the closure does not implement `{wanted}`, but only `{callable_trait f.mode}`")
  outlive pos reason (relate cx.vt covariant t u)

/-- An elaborated type, with new regions. -/
def erased (cx : Cx) (t : Ty) : B RTy := read_ty fresh fresh (read_fuel cx.ge t) { ge := cx.ge, elaborated := true } fresh t

/-- An elaborated type, with `'static` for all regions. -/
def erased_static (cx : Cx) (t : Ty) : RTy :=
  read_ty (m := Id) static static (read_fuel cx.ge t) { ge := cx.ge, elaborated := true } static t

/-- A type as written in the body. -/
def written (cx : Cx) (t : Ty) : B RTy := read_ty fresh fresh (read_fuel cx.env.ge t) cx.env fresh t

/-! ## Variables -/

def new_local (l : Local) : B Nat := modifyGet fun b =>
  (b.locals.size, { b with locals := b.locals.push { l with body := b.body } })

/-- A variable whose type is that of the first value it gets. -/
def new_slot (name : Option Name := none) (mutable : Bool := true) (pos : Nat := 0) : B Nat :=
  new_local { name, pos, mutable, ty := plain .TyNever }

def local_ty (x : Nat) : B RTy := return ((← get).locals.getD x default).ty

/-- A value of type `t` flows into the variable. -/
def flow_into (cx : Cx) (pos : Nat) (reason : Reason) (x : Nat) (t : RTy) : B Unit := do
  let old ← local_ty x
  if is_never old then do
    let new ← renew (if ((← get).locals.getD x default).name.isSome then of_variable t else t)
    modify fun b => { b with locals := b.locals.modify x ({ · with ty := new }) }
    constrain cx pos reason t new
  else constrain cx pos reason t old

def place_ty (cx : Cx) (p : Place) : B RTy := do
  match project_all cx.ge (← local_ty p.root) p.path with
  | some t => return t
  | none => unknown "the type of a place"

/-! ## Scopes -/

def depth : B Nat := return (← get).scopes.length

def enter : B Unit := modify fun b => { b with scopes := [] :: b.scopes }

/-- The variable ends with the scope that has `d` scopes around it, counting
itself. -/
def schedule (x : Nat) (d : Nat) : B Unit := modify fun b =>
  { b with scopes := b.scopes.modify (b.scopes.length - d) (x :: ·) }

def schedule_here (x : Nat) : B Unit := do schedule x (← depth)

/-- The end of the variables of the innermost `n` scopes, the last one first. -/
def end_scopes (cx : Cx) (pos n : Nat) : B Unit := do
  for scope in (← get).scopes.take n do
    for x in scope do
      if needs_drop cx.ge (← local_ty x) then emit pos [.Drop x]
      emit pos [.Dead x]

def leave (cx : Cx) (pos : Nat) : B Unit := do
  end_scopes cx pos 1
  modify fun b => { b with scopes := b.scopes.drop 1 }

/-- Leave the scopes inside of the target, and go there. -/
def jump (cx : Cx) (pos : Nat) (t : Target) : B Unit := do
  end_scopes cx pos ((← depth) - t.depth)
  goto t.node

/-- The run may go to `t` from here, or go on. -/
def may_jump (cx : Cx) (pos : Nat) (t : Target) (test : Bool := false) : B Unit := do
  emit pos []
  let here := (← get).cur
  let next ← if test then do
      let next ← label
      edge next
      pure next
    else pure here
  jump cx pos t
  start next

/-! ## Values -/

/-- A value of this type has to be followed until it is taken. -/
def tracked (cx : Cx) (t : RTy) : Bool := !(free_regions t).isEmpty || needs_drop cx.ge t

/-- The value that the actions make. -/
def hold (cx : Cx) (pos : Nat) (t : RTy) (acts : List Act) : B Val := do
  if tracked cx t then do
    let x ← new_local { ty := t }
    emit pos (acts ++ [.Assign ⟨x, []⟩])
    if needs_drop cx.ge t then schedule_here x
    return { ty := t, take := [.Move ⟨x, []⟩], pos }
  else do
    if !acts.isEmpty then emit pos acts
    return { ty := t, pos }

/-- Something that does not come to an end. -/
def diverge : B Val := do
  start (← label)
  return { ty := plain .TyNever }

/-- A variable that gets its value in several branches. -/
def store (cx : Cx) (pos x : Nat) (v : Val) : B Unit := do
  if !is_never v.ty then do
    flow_into cx v.pos .Branch x v.ty
    if !v.take.isEmpty || tracked cx v.ty then emit pos (v.take ++ [.Assign ⟨x, []⟩])

/-- The value of an expression with blocks. A `&mut` is borrowed again at the end of
the whole expression, and so it counts as made there. -/
def Val.of_blocks (pos : Nat) (v : Val) : Val :=
  match v.ty with
  | .mk (.Ref .Mut) _ _ => { v with pos }
  | _ => v

/-- Its value once the branches have come together. -/
def join_value (cx : Cx) (pos : Nat) (t : Ty) (x : Nat) : B Val := do
  let u ← local_ty x
  if is_never u then return { ty := plain t }
  if needs_drop cx.ge u then schedule_here x
  return Val.of_blocks pos { ty := u, take := if tracked cx u then [.Move ⟨x, []⟩] else [] }

/-- A value that is made in a scope of its own. -/
def within (cx : Cx) (pos : Nat) (a : B Val) : B Val := do
  enter
  let v ← a
  if v.take.isEmpty then do
    leave cx pos
    return v
  let x ← new_local { ty := v.ty }
  emit pos (v.take ++ [.Assign ⟨x, []⟩])
  leave cx pos
  if needs_drop cx.ge v.ty then schedule_here x
  return { v with take := [.Move ⟨x, []⟩] }

/-- The value at a place, copied or moved. -/
def transfer_of (cx : Cx) (p : Place) : B (RTy × List Act) := do
  let t ← place_ty cx p
  return (t, [if is_copy cx.ge t then .Read p else .Move p])

/-! ## Borrows -/

/-- What a borrow of a place takes from the references on the way to it, from the
last one back: their regions have to outlive that of the borrow. The flag says
that there is no shared reference among them. -/
def reborrowed : List (Proj × RTy) → List Region × Bool
  | [] => ([], true)
  | (.Deref, .mk (.Ref .Shared) rs _) :: _ => (rs, false)
  | (.Deref, .mk (.Ptr _) _ _) :: _ => ([], false)
  | (.Deref, .mk (.Ref .Mut) rs _) :: more =>
    let (ss, tracked) := reborrowed more
    (rs ++ ss, tracked)
  | _ :: more => reborrowed more

/-- A borrow of the place: the type of the reference, and the loan. -/
def borrow (cx : Cx) (pos : Nat) (kind : Mut) (p : Place) (closure : Bool := false) :
    B (RTy × Nat) := do
  let t ← place_ty cx p
  let around := heads cx.ge (← local_ty p.root) p.path
  let (rs, tracked) := reborrowed (p.path.zip around).reverse
  let r ← fresh_var
  outlive pos .Other (rs.map (·, .Free r))
  let owner := (← get).locals.getD p.root default
  let loan : Loan := {
    place := p, kind, region := r, tracked, closure, heads := around, pos
    unique := closure && kind == .Mut && !owner.mutable }
  let l := (← get).loans.size
  modify fun b => { b with loans := b.loans.push loan }
  return (ref_to (.Free r) kind t, l)

/-- The reference as a value. -/
def borrow_value (cx : Cx) (pos : Nat) (kind : Mut) (p : Place) : B Val := do
  let (t, l) ← borrow cx pos kind p
  hold cx pos t [.Borrow l]

/-- The value of a borrow that has just been made, as a two-phase borrow: it is a
reserved one until the reference is taken. -/
def reserve (v : Val) : B Val := modifyGet fun b =>
  let l := b.loans.size - 1
  let loan := b.loans.getD l default
  ({ v with take := .Activate l (l + 1) :: v.take },
    { b with loans := (b.loans.setIfInBounds l { loan with reserved := true }).push loan })

/-- The place that a function gives which gets the place `p` by reference, such as
`Index::index` and `Deref::deref`; `u` is the type of the new place. -/
def through_borrow (cx : Cx) (pos : Nat) (m : Mut) (p : Place) (u : RTy) : B Place := do
  let (r, l) ← borrow cx pos m p
  outlive pos .Other (implied_outlives cx.ge 6 r)
  let x ← new_local { ty := .mk r.con r.own_regions [u] }
  emit pos [.Borrow l, .Assign ⟨x, []⟩]
  return ⟨x, [.Deref]⟩

/-- What the pointer at a place leads to, which is used as `m` says. Only references,
raw pointers and `Box` are followed by the compiler itself. -/
def deref (cx : Cx) (pos : Nat) (m : Mut) (p : Place) : B Place := do
  let t := strip (← place_ty cx p)
  match t.con, t.parts with
  | .Rc, [u] | .Lib .Ref, [u] => through_borrow cx pos .Shared p u
  | .Lib .RefMut, [u] | .Lib .ManuallyDrop, [u] => through_borrow cx pos m p u
  | .Lib .Vec, [u] => through_borrow cx pos m p (.mk .Slice [] [u])
  | _, _ => return p.step .Deref

/-- Follow the pointers from a place until `stop` holds of the type. -/
def follow (cx : Cx) (pos : Nat) (m : Mut) (stop : RTy → Bool) : Nat → Place → B Place
  | 0, p => return p
  | k + 1, p => do
    let t := strip (← place_ty cx p)
    match t.con with
    | .Ref _ | .Box | .Rc | .Lib .Ref | .Lib .RefMut | .Lib .ManuallyDrop | .Lib .Vec =>
      if stop t then return p else follow cx pos m stop k (← deref cx pos m p)
    | _ => return p

/-- The same up to a type that is not a pointer. -/
def follow_all (cx : Cx) (pos : Nat) (m : Mut) (p : Place) : B Place := do
  follow cx pos m (fun _ => false) (rty_size (← place_ty cx p)) p

/-! ## Patterns -/

/-- A variable of a pattern: the place it is for, and the mode of its binding. -/
structure Binding where
  name : Name
  place : Place
  mode : Option Mut
  deriving Inhabited

mutual

/-- The variables of a pattern, each with whether it is `mut`. -/
def pat_vars : Pat → List (Name × Mut)
  | .PVar m x => [(x, m)]
  | .PByRef _ x => [(x, .Shared)]
  | .PAt m x p => (x, m) :: pat_vars p
  | .PRef _ p => pat_vars p
  | .PTuple ps | .PCtor _ (some ps) | .POr ps => pats_vars ps
  | .PStruct _ fs _ => field_vars fs
  | .PSlice before rest after => pats_vars before ++ (match rest with
    | some (some x, m) => [(x, m)]
    | _ => []) ++ pats_vars after
  | .PWild | .PRawIdent _ | .PLit _ | .PCtor _ none | .PAssocUnit _ _ _ | .PRange _ _ _ | .PTyped _ _ => []

def pats_vars : List Pat → List (Name × Mut)
  | [] => []
  | p :: ps => pat_vars p ++ (pats_vars ps).filter fun (x, _) => !(pat_vars p).any (·.1 == x)

def field_vars : List (SymId × Pat) → List (Name × Mut)
  | [] => []
  | (_, p) :: fs => pat_vars p ++ field_vars fs

end

/-- The variant a constructor stands for, if its type is an enum with another one,
which a match has to look for. -/
def variant_of (ge : Genv) (path : PathId) (t : RTy) : Option SymId × Bool :=
  match t.con with
  | .Adt p => if path == p then (none, false) else (some (last_name path), (adt_ctors ge p).length > 1)
  | _ => (none, false)

/-- `Pattern.match_pattern`: what a match of the place against the pattern reads,
the bindings, and whether the match may fail. -/
def pattern_plan (ge : Genv) : Nat → Option Mut → Pat → RTy → Place → List Act × List Binding × Bool
  | 0, _, _, _, _ => ([], [], true)
  | k + 1, mode, pat, t, p =>
    let sub := pattern_plan ge k mode
    let all := fun (rs : List (List Act × List Binding × Bool)) =>
      (rs.flatMap (·.1), rs.flatMap (·.2.1), rs.any (·.2.2))
    let fields := fun (path : PathRef) (ps : List (Member × Pat)) =>
      let q := path.resolved_path.getD []
      let (v, test) := variant_of ge q (strip t)
      let ts := match strip t with
        | .mk _ rs us => ctor_fields ge q rs us
      let (acts, bs, fails) := all (ps.map fun (f, x) =>
        sub x ((ts.lookup f).getD (plain .TyUnit)) (p.step (.Field v f)))
      ((if test then [Act.Look p] else []) ++ acts, bs, test || fails)
    match strip t with
    | .mk (.Ref m) _ [u] =>
      if structural_pat pat then pattern_plan ge k (adjust_binding mode m) pat u (p.step .Deref)
      else match pat with
      | .PRef _ q => sub q u (p.step .Deref)
      | .PVar _ x => ([], [⟨x, p, mode⟩], false)
      | .PByRef m x => ([], [⟨x, p, some m⟩], false)
      | .PAt _ x q => all [([], [⟨x, p, mode⟩], false), sub q t p]
      | _ => ([], [], false)
    | s => match pat with
      | .PVar _ x => ([], [⟨x, p, mode⟩], false)
      | .PByRef m x => ([], [⟨x, p, some m⟩], false)
      | .PAt _ x q => all [([], [⟨x, p, mode⟩], false), sub q t p]
      | .PLit .LUnit => ([], [], false)
      | .PLit _ | .PRange _ _ _ => ([.Read p], [], true)
      | .PTuple ps => all ((ps.zip s.parts).zipIdx.map fun ((q, u), i) => sub q u (p.step (.Field none (.TupleIdx i))))
      | .PCtor path ps => fields path ((ps.getD []).zipIdx.map fun (q, i) => (.TupleIdx i, q))
      | .PStruct path fs _ => fields path (fs.map fun (n, q) => (.NamedField n, q))
      | .PSlice before rest after =>
        let u := s.parts.headD (plain .TyUnit)
        let (a, b) := (before.length, after.length)
        -- Seen from the start in an array, whose length is known.
        let (last, others, fixed) := match s.con with
          | .Array n => (fun j => Proj.Elem (n - b + j) false 0, Proj.Part a (n - b) false, true)
          | _ => (fun j => .Elem (b - 1 - j) true (a + b), .Part a b true, false)
        let bound := match rest with
          | some (some x, _) => [([], [⟨x, p.step others, mode⟩], false)]
          | _ => []
        let (acts, bs, fails) := all (
          (before.zipIdx.map fun (q, i) => sub q u (p.step (.Elem i false (if fixed then 0 else a + b)))) ++ bound ++
          after.zipIdx.map fun (q, j) => sub q u (p.step (last j)))
        (acts, bs, fails || (!fixed && (a + b > 0 || rest.isNone)))
      | .PWild | .PRawIdent _ | .PRef _ _ | .PAssocUnit _ _ _ | .POr _ | .PTyped _ _ => ([], [], false)

/-- New variables for a pattern, which end with the scope `d`. -/
def declare (pos d : Nat) (xs : List (Name × Mut)) : B (List (Name × Nat)) :=
  xs.mapM fun (x, m) => do
    let i ← new_slot (some x) (m == .Mut) pos
    schedule i d
    return (x, i)

def Cx.bind (cx : Cx) (vars : List (Name × Nat)) : Cx :=
  { cx with vars := vars.map (fun (x, i) => (x, ⟨i, []⟩)) ++ cx.vars }

/-- The variables of a pattern get their values. -/
def commit (cx : Cx) (pos : Nat) (vars : List (Name × Nat)) (bs : List Binding) : B Unit := do
  for b in bs do
    if let some x := vars.lookup b.name then
      let (t, acts) ← match b.mode with
        | none => transfer_of cx b.place
        | some m => do
          modify fun b => { b with locals := b.locals.modify x ({ · with by_ref := true }) }
          let (t, l) ← borrow cx pos m b.place
          pure (t, [.Borrow l])
      flow_into cx pos .Assignment x t
      emit pos (acts ++ [.Assign ⟨x, []⟩])

/-- What a guard sees of the variables of the pattern: they are behind a shared
reference. Those that are bound by value are still in their place. -/
def guard_refs (cx : Cx) (pos : Nat) (vars : List (Name × Nat)) (bs : List Binding) : B (List (Name × Place)) :=
  bs.filterMapM fun b => do
    let place := if b.mode.isNone then some b.place else (vars.lookup b.name).map (⟨·, []⟩)
    let some p := place | return none
    let (t, l) ← borrow cx pos .Shared p
    let x ← new_local { ty := t }
    emit pos [.Borrow l, .Assign ⟨x, []⟩]
    return some (b.name, ⟨x, [.Deref]⟩)

/-! ## Calls -/

/-- The signature of the function `p`. -/
def function_sig (cx : Cx) (p : PathId) (us : List RTy) : B Sig := do
  let some (scope, m, f) := function_context cx.env.ge p | unknown "a function"
  let env : TyEnv := { ge := scope, module := m, types := (formal_ids f.sig.gparams).zip us }
  let some s := read_sig env ((cx.ge.fn_impls.lookup p).map fun (_, t) => (m, t)) f.sig
    | unknown "a signature without a lifetime"
  return s

/-- A callable is the argument for a parameter whose bound says `want`: with what the
bound gives to it, it returns what the bound has as its result. -/
def constrain_callable (cx : Cx) (pos : Nat) (t want : RTy) : B Unit := do
  match strip t, want with
  | .mk (.Fn c) _ parts, .mk (.Fn d) _ (ret :: args) => do
    if !mode_serves c.mode d.mode then
      throw (.Error pos c.code s!"the closure does not implement `{callable_trait d.mode}`, but only `{callable_trait c.mode}`")
    let s ← (callable_sig c parts).instantiate fresh
    outlive pos .Argument s.outlives
    for (a, b) in args.zip s.args do constrain cx pos .Argument a b
    constrain cx pos .Argument s.ret ret
  | _, _ => return

/-- The signature of a method of a trait for the type `self`. -/
def method_sig (cx : Cx) (tr : TraitId) (self : Ty) (n : SymId) (ts : List Ty) : B Sig := do
  let some sig := trait_signature cx.ge tr n | unknown "a method"
  let us ← ts.mapM (erased cx)
  let env : TyEnv := {
    ge := cx.ge, module := tr.dropLast, types := (formal_ids sig.gparams).zip us, self := some (← erased cx self) }
  let some s := read_sig env none sig | unknown "a signature without a lifetime"
  return s

/-- The signature of a function of the library, whose first argument has the type
`self`: a method of raw pointers is there for `*const T` and for `*mut T`. Some
functions give a reference that lasts as long as the caller likes. -/
def library_sig (cx : Cx) (f : Builtin) (ts : List Ty) (self : Option Ty) : B Sig := do
  let fits := fun (g : LibFn) => g.call == .Call f && match g.args.head?, self with
    | some (.TyPtr m _), some (.TyPtr m' _) => m == m'
    | _, _ => true
  let some g := Library.functions.find? fits | unknown "a function of the library"
  let us ← ts.mapM (erased cx)
  let env : TyEnv := { ge := cx.ge, types := us.zipIdx.map fun (u, i) => (i, u) }
  let free := [Builtin.NonNullAsRef, .NonNullAsMut, .BoxLeak, .SliceFromRaw, .SliceFromRawMut].contains f
  let sig : FnSig := {
    name := 0, gparams := [], preds := [], args := g.args.map (Pat.PWild, ·), ret := if free then none else some g.ret }
  let some s := read_sig env none sig | unknown "a signature without a lifetime"
  if !free then return s
  let ret ← read_ty fresh fresh (read_fuel cx.ge g.ret) env fresh g.ret
  return { s with ret, outlives := implied_outlives cx.ge 1 ret }

/-- The call of a function, once the arguments are there. `before` comes with the
callable. A function that never returns can only panic, which ends all variables. -/
def call (cx : Cx) (pos : Nat) (sig : Sig) (before : List Act) (vs : List Val) : B Val := do
  let s ← sig.instantiate fresh
  -- The types of the arguments and of the result exist: in `&'s mut W<'a>`, `'a` outlives `'s`.
  outlive pos .Other (s.outlives ++ (s.ret :: s.args).flatMap (implied_outlives cx.ge 6))
  for (v, t) in vs.zip s.args do constrain cx pos .Argument v.ty t
  let acts := before ++ vs.flatMap (·.take)
  if is_never s.ret then do
    emit pos acts
    end_scopes cx pos (← depth)
    diverge
  else hold cx pos s.ret acts

/-- A value of a struct or an enum, from the fields in some order. -/
def construct_value (cx : Cx) (pos : Nat) (path : PathId) (t : Ty) (fs : List (Member × Val)) : B Val := do
  let u ← erased cx t
  let types := ctor_fields cx.ge path u.own_regions u.parts
  for (f, v) in fs do
    if let some w := types.lookup f then constrain cx pos .Other v.ty w
  hold cx pos u (fs.flatMap (·.2.take))

/-- The fields of a constructor, in the order of their declaration. -/
def ctor_members (ge : Genv) (path : PathId) : List Member :=
  match ge.ctor_table.lookup path with
  | none | some (_, .FUnit) => []
  | some (_, .FTuple us) => (List.range us.length).map .TupleIdx
  | some (_, .FNamed us) => us.map fun (_, n, _) => .NamedField n

/-! ## Closures -/

/-- The use of a place of an outer variable that an action makes. -/
def outer_uses (b : Build) (body first : Nat) : List (Place × CaptureUse) :=
  (b.nodes.toList.filter (·.body == body)).flatMap fun n =>
    (n.acts.flatMap fun a => match a with
      | .Read p | .Look p | .Mention p true => [(p, CaptureUse.Read)]
      | .Move p => [(p, .Take)]
      | .Borrow l =>
        let loan := b.loans.getD l default
        [(loan.place, if loan.kind == .Shared then .Read else .Write)]
      | .Assign p | .Replace p => [(p, .Write)]
      | _ => []).filter fun (p, _) => p.root < first

/-- The part of a path up to a step that a closure does not capture. The flag says
that this is the step through a raw pointer, which is only read. `taken`: the closure
moves the place away; only then it captures a field of a packed struct. `copied`: what is
captured has a type that is `Copy`; else it is no part of a value with a drop of its own. -/
def capture_path (ge : Genv) (by_value taken copied : Bool) : List Proj → List RTy → List Proj × Bool
  | x :: xs, t :: ts =>
    let raw := match x, t.con with
      | .Deref, .Ptr _ => true
      | _, _ => false
    let stop := raw || match x, t.con with
      | .Field (some _) _, _ => true
      | .Deref, _ => by_value
      | .Field _ _, .Adt p =>
        is_union ge p || by_value && !copied && has_drop_impl ge p || !taken && (repr_of ge p).packed.isSome
      | _, _ => x.of_array
    if stop then ([], raw)
    else
      let (path, raw) := capture_path ge by_value taken copied xs ts
      (x :: path, raw)
  | _, _ => ([], false)

/-- A place is captured once, with the strongest use of it or of a part of it. -/
def add_capture (cs : List (Place × CaptureUse)) (p : Place) (u : CaptureUse) : List (Place × CaptureUse) :=
  if cs.any fun (q, _) => q.contains p then
    cs.map fun (q, v) => if q.contains p then (q, strongest [u, v]) else (q, v)
  else
    let (parts, others) := cs.partition fun (q, _) => p.contains q
    others ++ [(p, strongest (u :: parts.map (·.2)))]

/-- The regions that have to outlive `r`, and `r`. -/
def sources (cs : List Constraint) : Nat → List Nat → List Nat
  | 0, found => found
  | k + 1, found =>
    let more := (cs.filter fun c => found.contains c.shorter && !found.contains c.longer).map (·.longer)
    if more.isEmpty then found else sources cs k (more.eraseDups ++ found)

/-- The type of a closure. The regions of its parameters are bound, so that every
call has its own; so is a region of the result that depends on an argument. -/
def closure_type (cs : List Constraint) (f : Callable) (params : List RTy) (ret : RTy) (captured : List RTy) : RTy :=
  let own := (params.flatMap free_regions).eraseDups
  let results := if own.isEmpty then [] else (free_regions ret).eraseDups.filterMap fun r =>
    match (sources cs cs.length [r]).filter own.contains with
    | [] => none
    | from_args => some (r, from_args)
  let bound := own ++ results.map (·.1)
  let name := fun r => match r with
    | .Free i => match bound.idxOf? i with
      | some k => .Bound k
      | none => r
    | _ => r
  let rename : RTy → RTy := map_bound (m := Id) name
  let outlives := results.flatMap fun (r, from_args) =>
    (.Free r, name (.Free r)) :: from_args.map fun i => (name (.Free i), name (.Free r))
  .mk (.Fn { f with outlives }) [] ((ret :: params).map (fun t => rename t) ++ captured)

end RustLight.BorrowCheck
