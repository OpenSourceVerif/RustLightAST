import RustLight.Elab.Blocks
import RustLight.Elab.Coerce

/-!
# What a closure captures

A closure captures places, not whole variables: a variable, a field, or what a reference or a
`Box` leads to. What the body does with a place says how it is captured: by value, by `&mut` or by
`&` (`capture_uses`, `capture_mode` in `RL_Closure.thy`). The rules are those of rustc
(`rustc_hir_typeck::upvar`), so a closure that uses `s.x` through a reference `s` borrows what
`s` leads to, and not `s`.

In Isabelle a place ends before the first dereference. Also different here: the use of a
scrutinee depends on what its patterns bind, and a write through a captured `&mut` counts as a
write. Isabelle takes the first for a move and the second for a read.
-/

namespace RustLight

/-! ## Places of the environment -/

/-- A step on the way from a variable to a place. -/
inductive CaptureStep
  | Field (f : Member)
  | Deref
  deriving Repr, BEq, Inhabited

abbrev CapturePath := Name × List CaptureStep

def is_local : Name → Bool
  | .Local _ _ | .Gen _ => true
  | _ => false

/-- The type has fields that can be captured one by one: a union is captured whole. -/
def has_fields (ge : Genv) : Ty → Bool
  | .TyTuple _ => true
  | .TyAdt p _ => !p.resolved_path.any (is_union ge)
  | _ => false

/-- The variable, and the steps from there, each with the type of the place where it starts, if the
expression is a place that can be captured (`RL_Closure.projection_of`). -/
def projection (ge : Genv) : Expr → Option (Name × List (CaptureStep × Ty))
  | .mk (.EVar x) _ => if is_local x then some (x, []) else none
  | .mk (.EField e f) _ => do
    let t ← typeof_expr e
    if has_fields ge t then (projection ge e).map fun (x, way) => (x, way ++ [(.Field f, t)]) else none
  | .mk (.EUnOp .OpDeref e) _ => do
    let t ← typeof_expr e
    if t matches .TyRef _ _ _ | .TyBox _ then (projection ge e).map fun (x, way) => (x, way ++ [(.Deref, t)]) else none
  | _ => none

/-! ## Uses -/

inductive CaptureUse
  | Read
  | Write
  | Take
  deriving Repr, BEq, DecidableEq

/-- The use of a pointer whose referent is used as `u`. -/
def through : Ty → CaptureUse → CaptureUse
  | .TyRef _ .Shared _, _ | .TyRc _, _ | .TyPtr _ _, _ | .TyLib .Ref _, _ => .Read
  | .TyRef _ .Mut _, .Take => .Write
  | _, u => u

/-- The same for all the pointers before a field or an element. -/
def through_all : Ty → CaptureUse → CaptureUse
  | .TyRef l m t, u => through (.TyRef l m t) (through_all t u)
  | .TyRc _, _ | .TyLib .Ref _, _ => .Read
  | .TyBox t, u | .TyLib .RefMut t, u | .TyLib .ManuallyDrop t, u => through_all t u
  | _, u => u

/-- What matching a value of type `t` against `p` does to the value. -/
def pattern_use (ge : Genv) : Nat → Option Mut → Pat → Ty → List CaptureUse
  | 0, _, _, _ => []
  | k + 1, mode, p, t =>
    let sub := pattern_use ge k mode
    let many := fun (ps : List Pat) (ts : List Ty) => (ps.zip ts).flatMap fun (q, u) => sub q u
    let bind_as := fun (u : Ty) => match mode with
      | some .Mut => CaptureUse.Write
      | some .Shared => .Read
      | none => if builtin_copy ge u then .Read else .Take
    let bind := bind_as t
    if structural_pat p && is_ref t then match t with
      | .TyRef _ m u => pattern_use ge k (adjust_binding mode m) p u
      | _ => []
    else match p with
    | .PVar _ _ => [bind]
    | .PByRef m _ => [if m == .Mut then .Write else .Read]
    | .PAt _ _ q => bind :: sub q t
    | .PRef _ q => match t with
      | .TyRef _ _ u => sub q u
      | _ => []
    | .PTuple ps => match t with
      | .TyTuple ts => many ps ts
      | _ => []
    | .PCtor path (some ps) => match path.resolved_path.bind (ctor_for ge · t) with
      | some (_, ts, _) => many ps ts
      | none => []
    | .PStruct path fs _ => match path.resolved_path.bind (ctor_for ge · t) with
      | some (.FNamed gs, ts, _) =>
        let types := (gs.map fun (g : Vis × SymId × Ty) => g.2.1).zip ts
        fs.flatMap fun (n, q) => match types.lookup n with
          | some u => sub q u
          | none => []
      | _ => []
    | .PSlice before rest after => match t with
      | .TyArray u _ | .TySlice u =>
        (match rest with
          | some (some _, _) => [bind_as u]
          | _ => []) ++ (before ++ after).flatMap (sub · u)
      | _ => []
    | .POr ps => ps.flatMap (sub · t)
    | .PTyped _ q => sub q t
    | _ => []

def strongest (us : List CaptureUse) : CaptureUse :=
  if us.contains .Take then .Take else if us.contains .Write then .Write else .Read

def scrutinee_use (ge : Genv) (ps : List Pat) (e : Expr) : CaptureUse :=
  match typeof_expr e with
  | some t => strongest (ps.flatMap fun p => pattern_use ge (pat_size p + ty_size t + 1) none p t)
  | none => .Take

/-! ## Places as they are captured

The body is written in another way before its places are looked at: with every dereference, and
without the parts of a variable that a pattern does not look at. -/

/-- The parts of a struct or a tuple of type `t` that the pattern is made of, each with its type. -/
def pattern_parts (ge : Genv) : Pat → Ty → Option (List (Member × Ty × Pat))
  | .PTuple ps, .TyTuple ts => some ((ts.zip ps).zipIdx.map fun ((t, p), i) => (.TupleIdx i, t, p))
  | .PCtor path (some ps), .TyAdt q us => do
    let p ← path.resolved_path
    if some p != q.resolved_path then none
    let (_, ts, _) ← ctor_for ge p (.TyAdt q us)
    return (ts.zip ps).zipIdx.map fun ((t, p), i) => (.TupleIdx i, t, p)
  | .PStruct path fs _, .TyAdt q us => do
    let p ← path.resolved_path
    if some p != q.resolved_path then none
    let (.FNamed gs, ts, _) ← ctor_for ge p (.TyAdt q us) | none
    let types := (gs.map fun (g : Vis × SymId × Ty) => g.2.1).zip ts
    fs.mapM fun (n, p) => do return (.NamedField n, ← types.lookup n, p)
  | _, _ => none

/-- `let p = e;` for the place `e` as one `let` for each variable. `mode`: the pattern is behind a
reference. -/
def split_let (ge : Genv) : Nat → Option Mut → Pat → Expr → Option (List Stmt)
  | 0, _, _, _ => none
  | k + 1, mode, p, e =>
    let whole := match mode, p with
      | none, _ => some [.SLet p none (some e)]
      | some m, .PVar _ x => some [.SLet (.PByRef m x) none (some e)]
      | _, _ => none
    match p, (typeof_expr e).getD .TyUnit with
    | .PWild, _ => some []
    | .PRef _ q, .TyRef _ _ u => if mode.isNone then split_let ge k none q (deref_expr e u) else none
    | p, .TyRef _ m u => if structural_pat p then split_let ge k (adjust_binding mode m) p (deref_expr e u) else whole
    | p, t => match pattern_parts ge p t with
      | some parts => (parts.mapM fun (f, u, q) => split_let ge k mode q (.mk (.EField e f) (some u))).map List.flatten
      | none => whole

/-- The pattern looks at what a reference leads to, and not at the reference. -/
def goes_through : Pat → Bool
  | .PWild | .PRef _ _ => true
  | .POr ps => ps.attach.all fun ⟨p, _⟩ => goes_through p
  | p => structural_pat p

/-- The scrutinee `e` as a new reference to what it leads to, if it is a reference of which the
patterns look at the target. -/
def open_reference (ge : Genv) (ps : List Pat) (e : Expr) : Expr :=
  match typeof_expr e with
  | some (.TyRef _ _ u) =>
    if u != .TyStr && (projection ge e).isSome && ps.all goes_through && !ps.all (· == .PWild) then
      let m := if scrutinee_use ge ps e == .Write then Mut.Mut else .Shared
      .mk (.EBorrow m (deref_expr e u)) (some (.TyRef none m u))
    else e
  | _ => e

/-- A match on one part of the place `e`, if the patterns look at no other one. -/
def narrow_match (ge : Genv) : Nat → List Pat → Expr → List Pat × Expr
  | 0, ps, e => (ps, e)
  | k + 1, ps, e =>
    match ps.mapM fun p => if p == .PWild then some [] else (pattern_parts ge p ((typeof_expr e).getD .TyUnit)).map
        (·.filter (·.2.2 != .PWild)) with
    | none => (ps, open_reference ge ps e)
    | some parts => match (parts.flatten.map fun (f, t, _) => (f, t)).foldl (fun fs f => if fs.contains f then fs else f :: fs) [] with
      | [] => (ps.map fun _ => .PWild, .mk (.ETuple []) (some .TyUnit))
      | [(f, t)] => narrow_match ge k (parts.map fun qs => (qs.head?.map (·.2.2)).getD .PWild) (.mk (.EField e f) (some t))
      | _ => (ps, e)

/-- `e` with the dereferences that the compiler goes by itself for a field or an element. -/
def with_derefs (ge : Genv) (e : Expr) : Expr :=
  let rec go : Ty → Expr → Expr
    | .TyRef _ _ t, e | .TyBox t, e | .TyRc t, e => go t (deref_expr e t)
    | _, e => e
  if (projection ge e).isSome then go ((typeof_expr e).getD .TyUnit) e else e

def split_stmt (ge : Genv) : Stmt → List Stmt
  | .SLet p t (some e) =>
    let kept := [.SLet p t (some (open_reference ge [p] e))]
    if (projection ge e).isSome then (split_let ge (pat_size p + ty_size ((typeof_expr e).getD .TyUnit) + 1) none p e).getD kept else kept
  | .SLetElse p t e b => [.SLetElse p t (open_reference ge [p] e) b]
  | s => [s]

def split_blk (ge : Genv) : Blk → Blk
  | .mk ss tail => .mk (ss.flatMap (split_stmt ge)) tail

/-- The body of a closure with its places as they are captured. -/
def open_places (ge : Genv) : Expr → Expr :=
  map_expr fun e =>
    let kind := match e.kind with
      | .EField a f => .EField (with_derefs ge a) f
      | .EIndex a i => .EIndex (with_derefs ge a) i
      | .EMatch a arms =>
        if (projection ge a).isSome then
          let ps := arms.map fun | .mk p _ _ => p
          let (ps, a) := narrow_match ge ((ps.map pat_size).foldl (· + ·) 1) ps a
          .EMatch a ((ps.zip arms).map fun | (p, .mk _ g e) => .mk p g e)
        else .EMatch a arms
      -- An `if let` captures all of the place that it looks at.
      | k => with_own_blocks (split_blk ge) k
    .mk kind (typeof_expr e)

/-! ## What the body does with the places -/

mutual

/-- How a block uses the expressions right in it, in the order of `fold_blk`: after a
`let` as its pattern says, and else (`none`) for their values. -/
def block_uses (ge : Genv) : Blk → List (Option CaptureUse)
  | .mk ss tail => stmts_uses ge ss ++ tail.toList.map fun _ => none
termination_by structural b => b

def stmt_uses (ge : Genv) : Stmt → List (Option CaptureUse)
  | .SLet p _ (some e) => [some (scrutinee_use ge [p] e)]
  | .SLetElse p _ e b => some (scrutinee_use ge [p] e) :: block_uses ge b
  | .SLocalFn f => fn_uses ge f
  | .SReturn e => e.toList.map fun _ => none
  | .SExpr _ _ => [none]
  | .SLet _ _ none | .SBreak | .SContinue | .SLocalItem _ => []
termination_by structural s => s

def stmts_uses (ge : Genv) : List Stmt → List (Option CaptureUse)
  | [] => []
  | s :: ss => stmt_uses ge s ++ stmts_uses ge ss
termination_by structural ss => ss

def fn_uses (ge : Genv) : FnDecl → List (Option CaptureUse)
  | .mk _ _ _ b => block_uses ge b
termination_by structural f => f

end

/-- A place that the body uses. -/
structure PlaceUse where
  root : Name
  /-- The steps, each with the type of the place where it starts. -/
  way : List (CaptureStep × Ty)
  ty : Ty
  use : CaptureUse

def PlaceUse.path (p : PlaceUse) : CapturePath := (p.root, p.way.map (·.1))

/-- The place after the first `n` steps. -/
def PlaceUse.take (p : PlaceUse) (n : Nat) : PlaceUse :=
  match p.way[n]? with
  | some (_, t) => { p with way := p.way.take n, ty := t }
  | none => p

/-- What a closure captures for a use of a place. By value, nothing behind a reference or a `Box`,
and no part of a value with an implementation of `Drop`; for a reference, no field of a packed struct. What a
`&` leads to can only be read, so the way to a part of that ends there. `moved`: it is a `move` closure. -/
def PlaceUse.captured (ge : Genv) (moved : Bool) (p : PlaceUse) : PlaceUse :=
  let by_value := moved || p.use == .Take
  let p := if by_value then ((p.way.findIdx? (·.1 == .Deref)).map p.take).getD p else p
  let copied := builtin_copy ge p.ty
  let ends := p.way.findIdx? fun (step, t) => match step, t with
    | .Field _, .TyAdt q _ => q.resolved_path.any fun q =>
      by_value && !copied && written_impl ge ["ops", "Drop"] q || p.use != .Take && (repr_of ge q).packed.isSome
    | _, _ => false
  let p := (ends.map p.take).getD p
  match (p.way.zipIdx.filter (·.1.1 == .Deref)).getLast? with
  | some ((_, .TyRef _ .Shared _), i) => p.take (i + 1)
  | _ => p

/-- The uses of places in the body. The result for an expression depends on how its place is used;
`none`: it is evaluated, which moves a value that is not `Copy`. -/
def capture_uses (ge : Genv) (body : Expr) : List PlaceUse :=
  fold_expr (α := Option CaptureUse → List PlaceUse) (fun e children mode =>
    let t := (typeof_expr e).getD .TyUnit
    let copied := fun t => if builtin_copy ge t then CaptureUse.Read else .Take
    let use := mode.getD (copied t)
    let first := fun u => (children.head?.map (· (some u))).getD []
    let rest := (children.drop 1).flatMap (· none)
    let type_of := fun e => (typeof_expr e).getD .TyUnit
    -- The children from the number `i` on: a block, and what comes after it.
    let block := fun (b : Blk) (i : Nat) =>
      let uses := block_uses ge b
      (children.drop i).zipIdx.flatMap fun (child, j) => child (uses[j]?.join)
    match projection ge e with
    | some (root, way) => [{ root, way, ty := t, use }]
    | none => match e.kind with
    | .EUnOp .OpDeref a => first (through (type_of a) use)
    | .EField a _ => first (through_all (type_of a) use)
    | .EIndex a _ => first (through_all (type_of a) use) ++ rest
    | .EBorrow m _ | .EAddrOf m _ => first (if m == .Shared then .Read else .Write)
    | .EMethod _ _ _ _ _ | .ECall _ _ _ => first .Read ++ rest
    | .EBuiltin _ _ _ => children.flatMap (· none)
    | .EAssign _ _ | .EAssignOp _ _ _ => first .Write ++ rest
    | .EMatch a arms => first (scrutinee_use ge (arms.map fun | .mk p _ _ => p) a) ++ rest
    | .EIfLet p a b _ => first (scrutinee_use ge [p] a) ++ block b 1
    | .EIfLetChain cs b _ =>
      ((cs.zip children).flatMap fun ((p, a), child) => child (p.map fun q => scrutinee_use ge [q] a)) ++ block b cs.length
    | .EBlock b | .ELoop b | .EUnsafe b | .EConst b => block b 0
    | .EIf _ b _ | .EWhile _ b | .EFor _ _ b => (children.take 1).flatMap (· none) ++ block b 1
    | .EClosure true _ _ _ => (children.flatMap (· none)).map fun p =>
      let p := p.captured ge true
      { p with use := copied p.ty }
    | _ => children.flatMap (· none)) body none

/-- `RL_Closure.capture_mode`: `none` is by value. -/
def capture_mode (moved : Bool) (uses : List CaptureUse) : Option Mut :=
  match strongest uses with
  | .Take => none
  | .Write => if moved then none else some .Mut
  | .Read => if moved then none else some .Shared

/-- The number of the field in its struct or tuple. -/
def field_number (ge : Genv) : Member → Ty → Nat
  | .NamedField n, .TyAdt p _ => match p.resolved_path.bind (ge.ctor_table.lookup ·) with
    | some (_, .FNamed fs) => fs.findIdx (·.2.1 == n)
    | _ => 0
  | .TupleIdx i, _ => i
  | _, _ => 0

/-- The first place comes before the second one if both are captured from the same variable: they are in the
order of the fields. -/
def captured_before (ge : Genv) : List (CaptureStep × Ty) → List (CaptureStep × Ty) → Bool
  | (.Field f, t) :: xs, (.Field g, _) :: ys => if f == g then captured_before ge xs ys else field_number ge f t ≤ field_number ge g t
  | _ :: xs, _ :: ys => captured_before ge xs ys
  | _, _ => true

/-- The first number for the variables of the captures: above those in use, since
a closure may be in the body of another one. -/
def first_capture (free : List Name) : Nat :=
  free.foldl (fun n x => match x with
    | .Gen i => max n (i + 1)
    | _ => n) 0

/-- `RL_Closure.rename_capture`: the captured places become variables. -/
def rename_captures (ge : Genv) (names : List (CapturePath × Name)) (body : Expr) : Expr :=
  map_expr (fun e => match (projection ge e).bind fun (x, way) => names.lookup (x, way.map (·.1)) with
    | some x => .mk (.EVar x) (typeof_expr e)
    | none => e) body

/-- A closure without its captures: the captured places, each with its type, how it is
captured, and what the body does with it; and the body with the variables from `first_capture` on
for them. The places are in the order in which their variables are used first (`RL_Closure.capture_paths`);
one is left out if the whole of it is captured with another one. -/
def closure_captures (ge : Genv) (moved : Bool) (free : List Name) (body : Expr) :
    List (Nat × CapturePath × Ty × Option Mut × List CaptureUse) × Expr :=
  let body := open_places ge body
  let uses := ((capture_uses ge body).filter (free.contains ·.root)).map (·.captured ge moved)
  let covers := fun (p q : PlaceUse) => p.root == q.root && p.path.2.isPrefixOf q.path.2
  let places := uses.foldl (fun ps p => if ps.any (covers · p) then ps else ps.filter (!covers p ·) ++ [p]) []
  let roots := (uses.map (·.root)).eraseDups
  let places := roots.flatMap fun x => (places.filter (·.root == x)).mergeSort fun p q => captured_before ge p.way q.way
  let captures := places.zipIdx.map fun (p, i) =>
    let own := (uses.filter (covers p)).map (·.use)
    (first_capture free + i, p.path, p.ty, capture_mode moved own, own)
  (captures, rename_captures ge (captures.map fun (i, path, _) => (path, .Gen i)) body)

/-- How the body gets the closure: `&`, `&mut`, or the closure itself (`Fn`,
`FnMut`, `FnOnce`). `none` is by value. -/
def closure_mode (uses : List CaptureUse) : Option Mut :=
  match strongest uses with
  | .Take => none
  | .Write => some .Mut
  | .Read => some .Shared

/-! ## The code of a closure -/

/-- A closure without the values of its captures: their places, each with its type and how it is captured, and
the code. -/
def closure_code (ge : Genv) (module : PathId) (theta : TyContext) (self : Option Ty) (moved : Bool)
    (args : List (Pat × Option Ty)) (rt : Option Ty) (body : Expr) :
    Option (List (CapturePath × Ty × Option Mut) × ClosureCode) := do
  let (captures, inner) := closure_captures ge moved (fv_ekind (.EClosure moved args rt body)).eraseDups body
  let params ← args.mapM fun (p, t) => return (p, ← t)
  let types := captures.map fun (_, _, t, mode, _) => match mode with
    | some m => .TyRef none m t
    | none => t
  -- A place that is captured by reference is only taken through the reference.
  let uses := captures.flatMap fun (_, _, _, mode, uses) => if mode.isSome then uses.filter (· == .Write) else uses
  some (captures.map fun (_, key, t, mode, _) => (key, t, mode), {
    module, theta, self, blocks := ge.block_functions
    borrowed := (captures.filter fun (_, _, _, mode, _) => mode.isSome).map (·.1), mode := closure_mode uses
    copy := types.all (builtin_copy ge), clone := types.all (cloneable ge)
    names := captures.map (·.1), types, params, body := inner })

/-- The function `p` with the type arguments `ts`, as it is named in `ge`. -/
def function_key (ge : Genv) (p : PathId) (ts : List Ty) : FnKey :=
  if is_block_path ge p then .Fn [p.headD 0, 0, last_name p] (canon_tys ts) (ge.block_functions.drop (p.getD 1 0))
  else .Fn p (canon_tys ts) []

def Stmt.exprs : Stmt → List Expr
  | .SLet _ _ e | .SReturn e => e.toList
  | .SExpr e _ => [e]
  | .SLetElse _ _ e b => [e, .mk (.EBlock b) none]
  | .SBreak | .SContinue | .SLocalFn _ | .SLocalItem _ => []

/-- The immediate subexpressions, each with the block it is in, if that is a part
of the expression. The functions declared in a block are not parts of it. -/
def children (e : Expr) : List (Option Blk × Expr) :=
  let out := fun (es : List Expr) => es.map (none, ·)
  let inside := fun (b : Blk) => (b.stmts.flatMap Stmt.exprs ++ b.tail.toList).map (some b, ·)
  match e.kind with
  | .ELit _ | .EVar _ | .EPath _ _ | .EAssocPath _ _ _ | .ETraitPath _ _ _ _ | .EPanic _ | .EContinue _
  | .EOffsetOf _ _ => []
  | .ETuple es | .EArray es | .ECtor _ _ es | .ETraitCall _ _ _ _ es | .EBuiltin _ _ es => out es
  | .EStruct _ _ fs => out (fs.map (·.2))
  | .EField e _ | .EUnOp _ e | .ECast e _ | .EBorrow _ e | .EIdentity _ _ e | .EBoxNew _ e | .ERcNew _ e
  | .EClosure _ _ _ e | .EAddrOf _ e | .ERepeat e _ | .ERepeatOf e _ | .ELabeled _ e | .ETry e => out [e]
  | .EBreak _ e | .EReturn e => out e.toList
  | .ERange lo hi _ => out (lo.toList ++ hi.toList)
  | .EIndex a b | .EBinOp _ a b | .EAssign a b | .EAssignOp _ a b => out [a, b]
  | .ECall e _ args | .EMethod e _ _ args _ => out (e :: args)
  | .EBlock b | .ELoop b | .EUnsafe b | .EConst b => inside b
  | .EIf c b alt | .EIfLet _ c b alt => out [c] ++ inside b ++ out alt.toList
  | .EIfLetChain cs b alt => out (cs.map (·.2)) ++ inside b ++ out alt.toList
  | .EMatch e arms => out (e :: arms.flatMap fun | .mk _ g e => g.toList ++ [e])
  | .EWhile c b | .EFor _ c b => out [c] ++ inside b

/-- The functions and closures that are values in an expression that stands in `ge`, by the types in
their `TyCode`. -/
def codes_in (theta : TyContext) (self : Option Ty) : Nat → Genv → PathId → Expr → List (Ty × CallableCode)
  | 0, _, _, _ => []
  | k + 1, ge, m, e =>
    let below := (children e).flatMap fun (b, x) =>
      let (ge, m) := match b with
        | some b => enter_block ge m b
        | none => (ge, m)
      codes_in theta self k ge m x
    let code := match typeof_expr e with
      | some (.TyDynFn (.TyCode u :: _) _) => some (canon_ty u)
      | _ => none
    match e.kind, code with
    | .EClosure moved args rt body, some u => match closure_code ge m theta self moved args rt body with
      | some (_, c) => (u, .Closure c) :: codes_in theta self k ge m c.body
      | none => below
    | .EPath p ts, some u => match p.resolved_path with
      | some q => [(u, .Function (function_key ge q ts))]
      | none => []
    | _, _ => below

/-- The environment with more of them. -/
def Genv.with_codes (ge : Genv) (codes : List (Ty × CallableCode)) : Genv :=
  { ge with codes := codes.foldl (fun known (u, c) => match known.lookup u, c with
      | none, c => (u, c) :: known
      | some (.Function key), .Function other =>
        if is_block_path ge (match key with | .Fn p _ _ => p | _ => []) && key != other then (u, .Several) :: known else known
      | some _, _ => known) ge.codes }

end RustLight
