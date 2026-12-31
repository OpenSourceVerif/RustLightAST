import RustLight.Borrow.Graph
import RustLight.Semantics.Execute

/-!
# From a body to its graph

The order of evaluation and the scopes are those of `Execute.lean`. A value whose
type has regions, or whose drop does something, is kept in a temporary until it
is taken: so the regions last from where it is made to where it is used.
-/

namespace RustLight.Borrow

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
  | .PWild | .PRawIdent _ | .PLit _ | .PCtor _ none | .PAssocUnit _ _ _ | .PRange _ _ _ => []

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
      | .PWild | .PRawIdent _ | .PRef _ _ | .PAssocUnit _ _ _ | .POr _ => ([], [], false)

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
callable. -/
def call (cx : Cx) (pos : Nat) (sig : Sig) (before : List Act) (vs : List Val) : B Val := do
  let s ← sig.instantiate fresh
  -- The types of the arguments and of the result exist: in `&'s mut W<'a>`, `'a` outlives `'s`.
  outlive pos .Other (s.outlives ++ (s.ret :: s.args).flatMap (implied_outlives cx.ge 6))
  for (v, t) in vs.zip s.args do constrain cx pos .Argument v.ty t
  let acts := before ++ vs.flatMap (·.take)
  if is_never s.ret then do
    emit pos acts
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

/-! ## Expressions -/

/-- A constant without a cell in it and without anything to drop, by its value: an
enum may have variants with less than its type. For the constant of a trait and what a
function returns, only the type counts. -/
def plain_value (prog : Program) : Nat → Expr → Bool
  | 0, _ => false
  | k + 1, e =>
    let ge := prog.ge
    let t := (typeof_expr e).getD .TyUnit
    let plain := plain_value prog k
    let no_drop := match t with
      | .TyAdt p _ => !has_drop_impl ge (p.resolved_path.getD [])
      | _ => true
    let constant := fun (p : PathId) ts => match prog.consts.lookup p, prog.instances.lookup (function_key ge p ts) with
      | some x, _ => plain x
      | none, some i => i.is_value && i.body.tail.any plain
      | none, none => false
    let plain_type := !has_cell ge (type_fuel ge t) t && !type_needs_drop ge (has_drop_impl ge ·.path) (type_fuel ge t) t
    plain_type || no_drop && match e.kind with
      | .ECtor _ _ es | .ETuple es | .EArray es => es.all plain
      | .EStruct _ _ fs => fs.all fun (_, x) => plain x
      | .EPath p ts => p.resolved_path.any fun q => (ge.ctor_table.lookup q).isSome || constant q ts
      | .EVar (.Global _ p) => (ge.ctor_table.lookup p).isSome || constant p []
      | .ECall (.mk (.EPath p ts) _) [] [] => p.resolved_path.any (constant · ts)
      | .EBlock (.mk [] (some x)) | .EConst (.mk [] (some x)) => plain x
      | _ => false

/-- The type of a borrow of a slice. -/
def is_slice_ref : Option Ty → Bool
  | some (.TyRef _ _ (.TySlice _)) => true
  | _ => false

/-- What is extended in the operand `e` of a projection: only the operand of a borrow. -/
def extended (ext : Option Nat) (e : Expr) : Option Nat :=
  match e.kind with
  | .EBorrow _ _ => ext
  | _ => none

/-- What a value that is called by value is, without the boxes around it. -/
def callable_in_box : RTy → RTy
  | .mk .Box _ [t] | .mk (.Param _) _ [t] => callable_in_box t
  | t => t

/-- The number of pointers to follow from type `t` to `goal`. -/
def derefs_to (goal : Ty) : Ty → Nat
  | .TyRef l m u => if canon_ty (.TyRef l m u) == goal then 0 else derefs_to goal u + 1
  | .TyBox u => if canon_ty (.TyBox u) == goal then 0 else derefs_to goal u + 1
  | .TyRc u => if canon_ty (.TyRc u) == goal then 0 else derefs_to goal u + 1
  | _ => 0

mutual

/-- `Execute.eval_expr`: the value of an expression. What it borrows ends with the
scope `ext`, if that is given, and else with the innermost scope. -/
def lower_expr (fuel : Nat) (cx : Cx) (ext : Option Nat) (e : Expr) : B Val :=
  match fuel with
  | 0 => unknown "fuel"
  | k + 1 => do
    let pos ← tick
    let some t := typeof_expr e | unknown "an expression without a type"
    let value := lower_expr k cx none
    let path := fun (p : PathId) (ts : List Ty) => show B Val from do
      if (function_context cx.env.ge p).isSome then return { ty := (← function_sig cx p (← ts.mapM (erased cx))).callable }
      else if has_key cx.ge.const_table p then return { ty := erased_static cx t }
      else match cx.ge.ctor_table.lookup p with
        | some (_, .FTuple _) => return { ty := ← erased cx t }
        | _ => construct_value cx pos p t []
    let conditional := fun (alt : Option Expr) (yes : Nat → B Val) => show B Val from do
      let x ← new_slot
      let no ← label
      let join ← label
      let v ← yes no
      store cx pos x v
      goto join
      start no
      if let some a := alt then store cx pos x (← within cx pos (lower_expr k cx ext a))
      goto join
      start join
      join_value cx pos t x
    if is_place cx.prog e.kind then do
      let p ← lower_place k cx .Shared none none e
      let (u, acts) ← transfer_of cx p
      hold cx pos u acts
    else match e.kind with
    | .ELit (.LStr _) | .ELit (.LByteStr _) => return { ty := erased_static cx t }
    | .ELit _ | .EUnOp .OpNeg (.mk (.ELit _) _) => return { ty := plain t }
    | .EVar (.Global _ p) => path p []
    | .EPath p ts => match p.resolved_path with
      | some q => path q ts
      | none => unknown "a path"
    | .EUnOp _ a => do
      let v ← value a
      hold cx pos (plain t) v.take
    | .EBinOp .OpAnd _ _ | .EBinOp .OpOr _ _ => conditional none fun no => do
        lower_cond k cx e ⟨no, ← depth⟩
        return { ty := plain t }
    | .EBinOp _ a b => do
      let v ← value a
      let w ← value b
      hold cx pos (plain t) (v.take ++ w.take)
    | .ECast a _ => do
      let v ← lower_expr k cx ext a
      let u ← match v.ty with
        -- A reference as a callable: a callable that has captured the reference.
        | .mk (.Ref m) _ [.mk (.Fn f) rs parts] =>
          if t matches .TyDynFn _ _ then do
            if !mode_serves f.mode (some m) then
              throw (.Error pos (if f.dynamic then "E0277" else "E0525") s!"a reference to the closure does not implement `Fn` or `FnMut`")
            pure (.mk (.Fn { f with mode := some m, copy := m == .Shared, dynamic := false, code := "E0277" }) rs (parts ++ [v.ty]))
          else erased cx t
        | .mk (.Fn f) _ parts =>
          if t matches .TyFn _ _ _ && !f.pointer && parts.length > f.arity + 1 then
            throw (.Error pos "E0308" "mismatched types: function pointer expected, found a closure with captures")
          erased cx t
        | _ => erased cx t
      -- A cast between raw pointers says nothing about the regions.
      if !(v.ty.con matches .Ptr _ && u.con matches .Ptr _) then constrain cx pos .Other v.ty u
      hold cx pos u v.take
    | .EIdentity _ _ a => value a
    | .EBorrow m a => do
      if !is_place cx.prog a.kind && promoted cx.prog m a && plain_value cx.prog (expr_size a + 64) a then
        return { ty := ← if m == .Shared then pure (erased_static cx t) else erased cx t }
      let p ← lower_place k cx m ext ext a
      if is_slice_ref (some t) then do
        let p ← follow_all cx pos m p
        let v ← borrow_value cx pos m p
        return { v with ty := match v.ty with
          | .mk c rs [.mk _ _ us] => .mk c rs [.mk .Slice [] us]
          | t => t }
      else borrow_value cx pos m p
    | .ETuple [] => return unit
    | .ETuple es => do
      let vs ← lower_exprs k cx ext es false
      hold cx pos (.mk .Tuple [] (vs.map (·.ty))) (vs.flatMap (·.take))
    | .EArray es => do
      let vs ← lower_exprs k cx ext es false
      let u ← match vs with
        | [] => (·.parts.headD (plain .TyUnit)) <$> erased cx t
        | v :: _ => renew v.ty
      for v in vs do constrain cx pos .Other v.ty u
      hold cx pos (.mk (.Array es.length) [] [u]) (vs.flatMap (·.take))
    | .ERepeat a n => do
      let v ← value a
      hold cx pos (.mk (.Array n) [] [v.ty]) v.take
    | .ECtor p _ es => match p.resolved_path with
      | none => unknown "a constructor"
      | some q => do
        construct_value cx pos q t ((ctor_members cx.ge q).zip (← lower_exprs k cx ext es false))
    | .EStruct p _ fs => match p.resolved_path with
      | none => unknown "a struct"
      | some q => do
        let vs ← lower_exprs k cx ext (fs.map (·.2)) false
        construct_value cx pos q t ((fs.map fun (n, _) => Member.NamedField n).zip vs)
    | .EBoxNew _ a => do
      let v ← value a
      hold cx pos (.mk .Box [] [v.ty]) v.take
    | .ERcNew _ a => do
      let v ← value a
      hold cx pos (.mk .Rc [] [v.ty]) v.take
    | .EMethod a _ _ _ _ => do
      let some u := typeof_expr a | unknown "an expression without a type"
      let n := derefs_to (canon_ty t) u
      let p ← n.repeat (fun act => do deref cx pos .Shared (← act)) (lower_place k cx .Shared none none a)
      let (r, l) ← borrow cx pos .Shared p
      hold cx pos (r.parts.headD (plain t)) [.Borrow l]
    | .EClosure mv args rt body => lower_closure k cx pos mv args rt body
    | .ETraitCall tr a n ts es => do
      let s ← method_sig cx tr a n ts
      let vs ← lower_exprs k cx none es true
      call cx pos s [] vs
    | .ECall f _ es => lower_call k cx ext pos t f es
    | .EBuiltin f ts es => do
      let s ← library_sig cx f ts (es.head?.bind typeof_expr)
      let vs ← lower_exprs k cx none es true
      -- `Vec::from` takes an array, a slice or a `Vec`, all with the same elements.
      if let (.VecFrom, [v]) := (f, vs) then
        let elements := match (strip v.ty).con with
          | .Ref _ | .Box => (strip v.ty).parts.headD v.ty
          | _ => v.ty
        for (u, w) in (strip elements).parts.zip s.ret.parts do constrain cx pos .Argument u w
      call cx pos s [] vs
    | .EPanic _ => diverge
    | .EBlock b | .EUnsafe b | .EConst b => return (← lower_block k cx ext b).of_blocks pos
    | .ELabeled l a => match a.kind with
      | .ELoop b => lower_loop k cx pos t (some l) none b
      | .EWhile c b => lower_loop k cx pos t (some l) (some c) b
      | _ => do
        let x ← new_slot
        let done ← label
        let inside := (← get).inside
        modify fun b => { b with inside := ⟨some l, ⟨done, b.scopes.length⟩, none, x⟩ :: inside }
        store cx pos x (← lower_expr k cx ext a)
        modify fun b => { b with inside }
        goto done
        start done
        join_value cx pos t x
    | .EReturn a => do
      let v ← match a with
        | none => pure unit
        | some a => value a
      constrain cx v.pos .Return v.ty (← local_ty cx.ret)
      emit pos (v.take ++ [.Assign ⟨cx.ret, []⟩])
      jump cx pos ⟨cx.exit, 0⟩
      diverge
    | .EBreak l a => do
      let some i := (← get).inside.find? fun i => if l.isNone then i.again.isSome else i.label == l
        | unknown "a jump"
      if let some a := a then store cx pos i.value (← value a)
      jump cx pos i.leave
      diverge
    | .EOffsetOf _ _ => return { ty := plain t }
    | .EContinue l => do
      let some again := (← get).inside.findSome? fun i => if l.isNone || i.label == l then i.again else none
        | unknown "a jump"
      jump cx pos again
      diverge
    | .EIf c b alt => conditional alt fun no => do
        let d ← depth
        enter
        lower_cond k cx c ⟨no, d⟩
        leave cx pos
        lower_block k cx ext b
    | .EIfLet p a b alt => conditional alt fun no => do
        let d ← depth
        within cx pos do
          let cx ← lower_chain k cx pos [(some p, a)] ⟨no, d⟩
          lower_block k cx ext b
    | .EIfLetChain cs b alt => conditional alt fun no => do
        let d ← depth
        within cx pos do
          let cx ← lower_chain k cx pos cs ⟨no, d⟩
          lower_block k cx ext b
    | .EMatch a arms => do
      let at_place := (← get).next_pos
      let p ← lower_place k cx (scrutinee_mut (arms.map fun | .mk p _ _ => p)) none none a
      emit at_place [.Mention p]
      let x ← new_slot
      let join ← label
      lower_arms k cx ext at_place p arms x join
      start join
      join_value cx pos t x
    | .ELoop b => lower_loop k cx pos t none none b
    | .EWhile c b => lower_loop k cx pos t none (some c) b
    | .EAddrOf m a => do
      let p ← lower_place k cx m ext ext a
      let (r, l) ← borrow cx pos m p
      modify fun b => { b with loans := b.loans.modify l ({ · with tracked := false, raw := true }) }
      emit pos [.Borrow l]
      let slice := match t with
        | .TyPtr _ (.TySlice _) => true
        | _ => false
      return { ty := .mk (.Ptr m) [] (r.parts.map fun u => if slice then .mk .Slice [] (strip u).parts else u) }
    | .EAssign a rhs => do
      let (v, p) ← right_first (expr_size a) (value rhs) (lower_place k cx .Mut none none a)
      let u ← place_ty cx p
      constrain cx pos .Assignment v.ty u
      if needs_drop cx.ge u then emit pos [.Replace p]
      emit pos (v.take ++ [.Assign p])
      return unit
    | .EAssignOp _ a rhs => do
      let (v, p) ← right_first (expr_size a) (value rhs) (lower_place k cx .Mut none none a)
      emit pos (v.take ++ [.Read p])
      emit pos [.Assign p]
      return unit
    -- A range is an index; the others do not come out of the elaboration.
    | .ERange _ _ _ | .EAssocPath _ _ _ | .EVar _ | .EField _ _ | .EIndex _ _ | .ERepeatOf _ _ | .EFor _ _ _ | .ETry _
    | .ETraitPath _ _ _ _ =>
      unknown "an expression"
termination_by structural fuel

/-- Expressions from left to right. `reserved`: they are the arguments of a call, where
a `&mut` is a two-phase borrow. If it is written in the source, there is another one
in it, which is not. -/
def lower_exprs (fuel : Nat) (cx : Cx) (ext : Option Nat) (es : List Expr) (reserved : Bool) : B (List Val) :=
  match fuel with
  | 0 => unknown "fuel"
  | k + 1 => match es with
    | [] => return []
    | e :: es => do
      let v ← lower_expr k cx ext e
      let v ← match reserved, e.kind with
        | true, .EBorrow .Mut _ => reserve v
        | _, _ => pure v
      return v :: (← lower_exprs k cx ext es reserved)
termination_by structural fuel

/-- `Execute.eval_place`: the place an expression stands for, which is used as `m`
says. A value gets a temporary, which ends with the scope `ext`; what the value
borrows ends with the scope `sub`. -/
def lower_place (fuel : Nat) (cx : Cx) (m : Mut) (ext sub : Option Nat) (e : Expr) : B Place :=
  match fuel with
  | 0 => unknown "fuel"
  | k + 1 => do
    if !is_place cx.prog e.kind then do
      let v ← lower_expr k cx sub e
      -- The variable may last less long than a `'static` in the value.
      let x ← new_slot
      let pos := (← get).next_pos - 1
      flow_into cx pos .Other x v.ty
      emit pos (v.take ++ [.Assign ⟨x, []⟩])
      schedule x (ext.getD (← depth))
      return ⟨x, []⟩
    let pos ← tick
    if let some p := static_path cx.prog e.kind then
      let some (mode, t, _) := cx.prog.statics.lookup p | unknown "a static"
      let u := erased_static cx t
      let x ← new_local { ty := if mode == .Mut then .mk (.Ptr .Mut) [] [u] else ref_to static .Shared u }
      emit pos [.Assign ⟨x, []⟩]
      return ⟨x, [.Deref]⟩
    let base := fun a => lower_place k cx m ext (extended ext a) a
    match e.kind with
    | .EVar x => match cx.vars.lookup x with
      | some p => return p
      | none => unknown "a variable"
    | .EField a f => do
      let p ← follow_all cx pos m (← base a)
      return p.step (.Field none f)
    | .EUnOp _ a => do deref cx pos m (← base a)
    | .EIndex a i => do
      let p ← follow_all cx pos m (← base a)
      match i.kind with
      | .ERange lo hi _ => do
        let u := (strip (← place_ty cx p)).parts.headD (plain .TyUnit)
        let q ← through_borrow cx pos m p (.mk .Slice [] [u])
        for v in ← lower_exprs k cx none (lo.toList ++ hi.toList) false do
          if !v.take.isEmpty then emit pos v.take
        return q
      | _ => do
        if ((typeof_expr i).bind (range_type cx.ge)).isSome then
          let u := (strip (← place_ty cx p)).parts.headD (plain .TyUnit)
          let q ← through_borrow cx pos m p (.mk .Slice [] [u])
          let v ← lower_expr k cx none i
          if !v.take.isEmpty then emit pos v.take
          return q
        let v ← lower_expr k cx none i
        emit pos (v.take ++ [.Check p])
        return p.step .Index
    | _ => unknown "a place"
termination_by structural fuel

/-- A condition: go on if it holds, and else to `no`. -/
def lower_cond (fuel : Nat) (cx : Cx) (e : Expr) (no : Target) : B Unit :=
  match fuel with
  | 0 => unknown "fuel"
  | k + 1 => match e.kind with
    | .EBinOp .OpAnd a b => do
      let _ ← tick
      lower_cond k cx a no
      lower_cond k cx b no
    | .EBinOp .OpOr a b => do
      let _ ← tick
      let other ← label
      let yes ← label
      lower_cond k cx a ⟨other, ← depth⟩
      goto yes
      start other
      lower_cond k cx b no
      goto yes
      start yes
    | .EUnOp .OpNot a => do
      let pos ← tick
      let yes ← label
      lower_cond k cx a ⟨yes, ← depth⟩
      jump cx pos no
      start yes
    | _ => do
      let pos := (← get).next_pos
      let v ← within cx pos (lower_expr k cx none e)
      if !is_never v.ty then may_jump cx pos no
termination_by structural fuel

/-- `Execute.eval_chain`: the conditions of a let chain. The variables end with the
innermost scope. -/
def lower_chain (fuel : Nat) (cx : Cx) (pos : Nat) (cs : List (Option Pat × Expr)) (no : Target) : B Cx :=
  match fuel with
  | 0 => unknown "fuel"
  | k + 1 => match cs with
    | [] => return cx
    | (none, c) :: cs => do
      lower_cond k cx c no
      lower_chain k cx pos cs no
    | (some p, a) :: cs => do
      let at_pat ← tick
      let pos := (← get).next_pos
      let place ← lower_place k cx (scrutinee_mut [p]) none none a
      emit pos [.Mention place true]
      let vars ← declare at_pat (← depth) (pat_vars p)
      let yes ← label
      let _ ← lower_alternatives k cx pos at_pat vars place (pat_alternatives p) none yes no
      start yes
      lower_chain k (cx.bind vars) pos cs no
termination_by structural fuel

/-- Match the place against the patterns: the variables get their values from the
first one that fits and whose guard holds, and the run goes on at `yes`. What the
patterns before have looked at (`known`) is not looked at again. The result is all
that is known in the end. The place stands at `pos` in the source, and the patterns
at `at_pat`. -/
def lower_alternatives (fuel : Nat) (cx : Cx) (pos at_pat : Nat) (vars : List (Name × Nat)) (place : Place) (ps : List Pat)
    (guard : Option Expr) (yes : Nat) (no : Target) (known : List Act := []) : B (List Act) :=
  match fuel with
  | 0 => unknown "fuel"
  | k + 1 => match ps with
    | [] => return known
    | p :: ps => do
      let t ← place_ty cx place
      let (acts, bs, fails) := pattern_plan cx.ge (pat_size p + rty_size t + 1) none p t place
      let other ← if ps.isEmpty then pure no else pure ⟨← label, ← depth⟩
      let acts := acts.filter (!known.contains ·)
      if !acts.isEmpty then emit pos acts
      if fails then may_jump cx pos other true
      match guard with
      | none => commit cx at_pat vars bs
      | some g => do
        enter
        commit cx at_pat vars (bs.filter (·.mode.isSome))
        let refs ← guard_refs cx at_pat vars bs
        lower_cond k { cx.bind vars with vars := refs ++ (cx.bind vars).vars } g other
        -- The references last as long as the guard.
        emit pos (refs.map fun (_, p) => .Look { p with path := [] })
        leave cx pos
        commit cx at_pat vars (bs.filter (·.mode.isNone))
      goto yes
      if !ps.isEmpty then start other.node
      lower_alternatives k cx pos at_pat vars place ps guard yes no (known ++ acts)
termination_by structural fuel

/-- `Execute.eval_arms`. The value of the arm goes to the variable `x`. Where no arm
fits, the whole place has to have a value: rustc does not know that all variants
and numbers are there, but it knows it of `bool`. -/
def lower_arms (fuel : Nat) (cx : Cx) (ext : Option Nat) (pos : Nat) (place : Place) (arms : List Arm) (x join : Nat)
    (known : List Act := []) : B Unit :=
  match fuel with
  | 0 => unknown "fuel"
  | k + 1 => match arms with
    | [] => return ()
    | .mk p g body :: arms => do
      let next ← label
      let yes ← label
      let d ← depth
      enter
      let at_pat ← tick
      let vars ← declare at_pat (d + 1) (pat_vars p)
      let known ← lower_alternatives k cx pos at_pat vars place (pat_alternatives p) g yes ⟨next, d⟩ known
      start yes
      store cx pos x (← lower_expr k (cx.bind vars) ext body)
      leave cx pos
      goto join
      start next
      if arms.isEmpty then
        if let some q := (pat_alternatives p).getLast? then
          let t ← place_ty cx place
          let (acts, _, _) := pattern_plan cx.ge (pat_size q + rty_size t + 1) none q t place
          let tests ← acts.anyM fun a => match a with
            | .Look _ => return true
            | .Read p => return (← place_ty cx p).con != .Plain .TyBool
            | _ => return false
          if tests then emit pos [.Check place]
      lower_arms k cx ext pos place arms x join known
termination_by structural fuel

/-- A loop, with its label and the condition of a `while`. -/
def lower_loop (fuel : Nat) (cx : Cx) (pos : Nat) (t : Ty) (here : Option SymId) (cond : Option Expr) (b : Blk) :
    B Val :=
  match fuel with
  | 0 => unknown "fuel"
  | k + 1 => do
    let d ← depth
    let head ← label
    let done ← label
    let x ← new_slot
    let inside := (← get).inside
    modify fun b => { b with
      inside := ⟨here, ⟨done, d⟩, some ⟨head, d⟩, x⟩ :: inside
      loops := (head, b.cur) :: b.loops }
    goto head
    start head
    if let some c := cond then
      enter
      lower_cond k cx c ⟨done, d⟩
      leave cx pos
    let _ ← lower_block k cx none b
    goto head
    modify fun b => { b with inside }
    start done
    join_value cx pos t x
termination_by structural fuel

/-- `Execute.eval_block`. -/
def lower_block (fuel : Nat) (cx : Cx) (ext : Option Nat) (b : Blk) : B Val :=
  match fuel with
  | 0 => unknown "fuel"
  | k + 1 => do
    let pos := (← get).next_pos
    let (ge, module) := enter_block cx.env.ge cx.env.module b
    let env := { cx.env with ge, module }
    within cx pos (lower_stmts k { cx with env } ext b.stmts b.tail)
termination_by structural fuel

def lower_stmts (fuel : Nat) (cx : Cx) (ext : Option Nat) (ss : List Stmt) (tail : Option Expr) : B Val :=
  match fuel with
  | 0 => unknown "fuel"
  | k + 1 => do
    let pos := (← get).next_pos
    match ss with
    | [] => match tail with
      | none => return unit
      | some e => lower_expr k cx ext e
    | s :: ss => match s with
      | .SExpr e _ => do
        enter
        let v ← lower_expr k cx none e
        leave cx pos
        if is_never v.ty then do
          let _ ← lower_stmts k cx ext ss tail
          return v
        else lower_stmts k cx ext ss tail
      | .SReturn _ | .SBreak | .SContinue => do
        let v ← lower_expr k cx none (.mk (match s with
          | .SReturn e => .EReturn e
          | .SBreak => .EBreak none none
          | _ => .EContinue none) (some .TyNever))
        let _ ← lower_stmts k cx ext ss tail
        return v
      | .SLocalFn _ | .SLocalItem _ => lower_stmts k cx ext ss tail
      | .SLetElse _ _ _ _ => unknown "a statement"
      | .SLet p ann none => do
        let vars ← (pat_vars p).mapM fun (x, m) => do
          let t ← match p, ann, type_of_use x ss tail with
            | .PVar _ _, some t, _ => written cx t
            | _, _, some t => erased cx t
            | _, _, none => pure (plain .TyUnit)
          let i ← new_local { name := x, pos, mutable := m == .Mut, ty := t }
          schedule_here i
          return (x, i)
        lower_stmts k (cx.bind vars) ext ss tail
      | .SLet p ann (some e) => do
        let pos ← tick
        let d ← depth
        enter
        let vars ← match p with
          | .PWild => do
            if is_place cx.prog e.kind then emit pos [.Mention (← lower_place k cx .Shared none none e)]
            else let _ ← lower_expr k cx (some d) e
            pure []
          | .PVar m x => do
            let v ← lower_expr k cx (some d) e
            let i ← match ann with
              | none => new_slot (some x) (m == .Mut) pos
              | some t => do new_local { name := x, pos, mutable := m == .Mut, ty := ← written cx t }
            flow_into cx pos .Assignment i v.ty
            schedule i d
            emit pos (v.take ++ [.Assign ⟨i, []⟩])
            pure [(x, i)]
          | _ => do
            let ext := if (ref_bindings p).isEmpty then none else some d
            let place ← if is_place cx.prog e.kind then lower_place k cx (scrutinee_mut [p]) ext ext e else do
              let v ← lower_expr k cx (some d) e
              let i ← new_slot
              if let some t := ann then
                let u ← written cx t
                modify fun b => { b with locals := b.locals.modify i ({ · with ty := u }) }
              flow_into cx pos .Assignment i v.ty
              schedule i (ext.getD (← depth))
              emit pos (v.take ++ [.Assign ⟨i, []⟩])
              pure ⟨i, []⟩
            emit pos [.Mention place]
            let vars ← declare pos d (pat_vars p)
            let yes ← label
            let _ ← lower_alternatives k cx pos pos vars place (pat_alternatives p) none yes ⟨yes, ← depth⟩
            start yes
            pure vars
        leave cx pos
        lower_stmts k (cx.bind vars) ext ss tail
termination_by structural fuel

/-- `Execute.eval_call`. -/
def lower_call (fuel : Nat) (cx : Cx) (ext : Option Nat) (pos : Nat) (t : Ty) (f : Expr) (es : List Expr) : B Val :=
  match fuel with
  | 0 => unknown "fuel"
  | k + 1 => do
    let through := do
      let at_place := fun (m : Mut) => do follow_all cx pos m (← lower_place k cx m none none f)
      let before ← get
      let p ← at_place .Shared
      let .mk (.Fn c) rs parts := strip (← place_ty cx p) | unknown "a callable"
      -- Only the type of the closure tells how its place is used.
      if c.mode == some .Mut then set before
      let p ← if c.mode == some .Mut then at_place .Mut else pure p
      let self ← match c.mode with
        | some m =>
          if c.copy && rs.isEmpty && parts.length == c.arity + 1 then hold cx pos unit.ty [.Read p]
          else borrow_value cx pos m p
        | none => do
          let (u, acts) ← transfer_of cx p
          hold cx pos u acts
      let vs ← lower_exprs k cx none es true
      call cx pos (callable_sig c parts) self.take vs
    -- `call_once` gets the callable, and what is left of it ends with the call.
    let once := fun (a : Expr) => do
      let v ← lower_expr k cx none a
      let .mk (.Fn c) _ parts := callable_in_box v.ty | unknown "a callable"
      call cx pos (callable_sig c parts) v.take (← lower_exprs k cx none es true)
    let through := match f.kind with
      | .EIdentity [] [_] a => once a
      | _ => through
    let path := match f.kind with
      | .EPath p ts => p.resolved_path.map (·, ts)
      | .EVar (.Global _ p) => some (p, [])
      | _ => none
    match path with
    | some (p, ts) =>
      if (function_context cx.env.ge p).isSome then do
        let us ← ts.mapM (erased cx)
        let s ← function_sig cx p us
        let vs ← lower_exprs k cx none es true
        let regions ← (List.replicate s.count ()).mapM fun _ => fresh
        if let some (ge, module, f) := function_context cx.env.ge p then
          let env : TyEnv := {
            ge, module, types := (formal_ids f.sig.gparams).zip us, lifetimes := s.names.zip regions }
          for (i, want) in callable_bounds env f.sig do
            if let some v := vs[i]? then constrain_callable cx pos v.ty want
        call cx pos (s.at regions) [] vs
      else if has_key cx.ge.ctor_table p then do
        construct_value cx pos p t ((ctor_members cx.ge p).zip (← lower_exprs k cx ext es false))
      else through
    | none => through
termination_by structural fuel

/-- A closure: its body, as a part of its own in the graph, and then what it
captures. What the body does with the variables around it tells the captures. -/
def lower_closure (fuel : Nat) (cx : Cx) (pos : Nat) (moved : Bool) (args : List (Pat × Option Ty)) (rt : Option Ty)
    (body : Expr) : B Val :=
  match fuel with
  | 0 => unknown "fuel"
  | k + 1 => do
    let outer ← get
    let me := outer.bodies
    modify fun b => { b with body := me, bodies := me + 1, scopes := [[]], inside := [] }
    let entry ← label
    let exit ← label
    let ret ← new_local { ty := ← erased cx (rt.getD .TyUnit) }
    let params ← args.mapM fun (p, t) => return (p, ← erased cx (t.getD .TyUnit))
    start entry
    let mut given := []
    let mut vars := []
    for (p, t) in params do
      let (i, vs) ← match p with
        | .PVar m x => do
          let i ← new_local { name := x, pos, mutable := m == .Mut, ty := t }
          pure (i, [(x, i)])
        | _ => do
          let i ← new_local { ty := t }
          let vs ← declare pos 1 (pat_vars p)
          let yes ← label
          let _ ← lower_alternatives k cx pos pos vs ⟨i, []⟩ (pat_alternatives p) none yes ⟨yes, 1⟩
          start yes
          pure (i, vs)
      schedule i 1
      given := i :: given
      vars := vs ++ vars
    let v ← lower_expr k { cx.bind vars with ret, exit } none body
    if !is_never v.ty then do
      constrain cx v.pos .Return v.ty (← local_ty ret)
      emit pos (v.take ++ [.Assign ⟨ret, []⟩])
    jump cx pos ⟨exit, 0⟩
    start exit
    if tracked cx (← local_ty ret) then emit pos [.Read ⟨ret, []⟩]
    -- What the body uses of the variables around it.
    let b ← get
    let first := outer.locals.size
    let uses := outer_uses b me first
    let captures := uses.foldl (fun cs (p, u) =>
      let around := heads cx.ge (b.locals.getD p.root default).ty p.path
      let captured := fun copied => capture_path cx.ge (moved || u == .Take) (u == .Take) copied p.path around
      let copied := (project_all cx.ge (b.locals.getD p.root default).ty (captured true).1).any (is_copy cx.ge)
      let (path, raw) := captured copied
      add_capture cs ⟨p.root, path⟩ (if moved then .Take else if raw then .Read else u)) []
    -- What it matches on has to have a value here, also if it is not captured.
    let matched := ((b.nodes.toList.filter (·.body == me)).flatMap fun n => n.acts.filterMap fun a => match a with
      | .Mention p _ | .Check p =>
        if p.root < first then
          some (Act.Check ⟨p.root, (capture_path cx.ge false false false p.path (heads cx.ge (b.locals.getD p.root default).ty p.path)).1⟩)
        else none
      | _ => none).eraseDups
    let roots := ((b.nodes.toList.filter (·.body == me)).flatMap fun n => n.acts.flatMap fun a => match a with
      | .Read p | .Look p | .Move p | .Check p | .Mention p _ | .Assign p | .Replace p => [p.root]
      | .Borrow l => [(b.loans.getD l default).place.root]
      | _ => []).eraseDups.filter (· < first)
    set { b with
      nodes := b.nodes.modify entry ({ · with acts := (given ++ roots).map .Given })
      entries := entry :: b.entries
      cur := outer.cur, body := outer.body, scopes := outer.scopes, inside := outer.inside }
    -- The captures are taken.
    let mut acts := matched
    let mut parts := []
    let mut lent := []
    for (p, u) in captures do
      if u == .Take then do
        let (t, a) ← transfer_of cx p
        acts := acts ++ a
        parts := parts ++ [t]
      else do
        let (t, l) ← borrow cx pos (if u == .Write then .Mut else .Shared) p true
        acts := acts ++ [.Borrow l]
        parts := parts ++ [t]
        lent := (p, t.own_regions) :: lent
    -- A write through a raw pointer needs no mutable closure.
    let mode := closure_mode (uses.map fun (p, u) =>
      if u == .Write && (capture_path cx.ge false false false p.path (heads cx.ge (b.locals.getD p.root default).ty p.path)).2
      then .Read else u)
    -- A borrow in the body of what is captured by reference is a reborrow. If the
    -- closure can be called again, what it borrows of its own ends with the call.
    for n in b.nodes.toList.zipIdx do
      if n.1.body == me then
        for a in n.1.acts do
          if let .Borrow l := a then
            let loan := b.loans.getD l default
            -- The place is behind the shared reference that is captured, or that an `Fn` gets to itself.
            if captures.any fun (p, u) => (u == .Read || mode == some .Shared) && p.contains loan.place then
              modify fun b => { b with loans := b.loans.modify l ({ · with tracked := false }) }
            if loan.tracked && mode.isSome && captures.any fun (p, u) => u != .Read && p.contains loan.place then
              modify fun b => { b with kept := (l, exit, mode == some .Mut) :: b.kept }
            for (p, rs) in lent do
              if p.contains loan.place && (reborrowed (((loan.place.path.zip loan.heads).drop p.path.length).reverse)).2 then
                modify fun b => { b with constraints := b.constraints ++ ((rs.map fun r => ({
                  longer := match r with
                    | .Free i => i
                    | .Bound _ => 0
                  shorter := loan.region, reason := .Other, node := n.2, pos := n.1.pos } : Constraint)).toArray) }
    let ret_ty ← local_ty ret
    let around ← roots.flatMapM fun x => return free_regions (← local_ty x)
    let inside := params.flatMap (free_regions ·.2) ++ free_regions ret_ty
    modify fun b => { b with
      pinned := ((around ++ (all_regions_list parts).filterMap fun r => match r with
        | .Free i => some i
        | _ => none) ++ inside).eraseDups.map (·, me) ++ b.pinned }
    -- What rustc says if this closure is wanted as one that is called in another way.
    let changes := (b.nodes.toList.filter (·.body == me)).flatMap fun n => n.acts.filterMap fun a => match a with
      | .Assign p | .Replace p => if p.root < first then some "E0594" else none
      | .Borrow l => if (b.loans.getD l default).kind == .Mut && (b.loans.getD l default).place.root < first then some "E0596" else none
      | _ => none
    let made := match body.kind with
      | .ECall (.mk (.EVar (.Gen _)) _) _ _ | .ECall (.mk (.EIdentity _ _ (.mk (.EVar (.Gen _)) _)) _) _ _ => true
      | _ => false
    let info : Callable := {
      code := if made then "E0277" else if mode.isNone then "E0507" else changes.headD "E0525"
      arity := args.length
      mode
      copy := captures.zip parts |>.all fun ((_, _), t) => is_copy cx.ge t }
    hold cx pos (closure_type (← get).constraints.toList info (params.map (·.2)) ret_ty parts) acts
termination_by structural fuel

end

/-- The graph of the body of a function: its parameters have their values, and the
regions of the caller last everywhere. -/
def build_function (cx : Cx) (sig : Sig) (params : List Pat) (body : Blk) : B Unit := do
  let entry ← label
  let exit ← label
  let ret ← new_local { ty := sig.ret }
  start entry
  enter
  let mut given := []
  let mut vars := []
  for (p, t) in params.zip sig.args do
    match p with
    | .PVar m x => do
      let i ← new_local { name := x, mutable := m == .Mut, ty := t }
      schedule i 1
      given := i :: given
      vars := (x, i) :: vars
    | _ => do
      let i ← new_local { ty := t }
      schedule i 1
      given := i :: given
      let vs ← declare 0 1 (pat_vars p)
      let yes ← label
      let _ ← lower_alternatives (blk_size body + 1) cx 0 0 vs ⟨i, []⟩ (pat_alternatives p) none yes ⟨yes, 1⟩
      start yes
      vars := vs ++ vars
  let v ← lower_block (4 * blk_size body + 8) { cx.bind vars with ret, exit } none body
  if !is_never v.ty then
    constrain cx v.pos .Return v.ty sig.ret
    emit (← get).next_pos (v.take ++ [.Assign ⟨ret, []⟩])
  jump cx (← get).next_pos ⟨exit, 0⟩
  start exit
  if tracked cx sig.ret then emit (← get).next_pos [.Read ⟨ret, []⟩]
  modify fun b => { b with
    nodes := b.nodes.modify entry ({ · with acts := given.map .Given })
    entries := entry :: b.entries }

/-- The graph of the value of a constant or a static of type `t`. What a `let` would keep
lives forever here. -/
def build_item (cx : Cx) (t : RTy) (e : Expr) : B Unit := do
  let entry ← label
  let ret ← new_local { ty := t }
  start entry
  enter
  enter
  let v ← lower_expr (4 * expr_size e + 8) { cx with ret } (some 1) e
  constrain cx v.pos .Return v.ty (← local_ty ret)
  emit (← get).next_pos (v.take ++ [.Assign ⟨ret, []⟩])
  leave cx (← get).next_pos
  modify fun b => { b with entries := entry :: b.entries }

end RustLight.Borrow
