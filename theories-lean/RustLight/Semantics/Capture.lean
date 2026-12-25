import RustLight.Elab.Instances

/-!
# What a closure captures

A closure captures places, not whole variables: a variable, or a field of it
that is reached without a dereference (`capture_paths` in `RL_Execute.thy`).
What the body does with a place says how it is captured: by value, by `&mut`
or by `&` (`capture_uses`, `capture_mode`).

Here the use of a scrutinee depends on what its patterns bind, and a write
through a captured `&mut` counts as a write. Isabelle takes the first for a
move and the second for a read.
-/

namespace RustLight

/-! ## Places of the environment -/

abbrev CapturePath := Name × List Member

def is_local : Name → Bool
  | .Local _ _ | .Gen _ => true
  | _ => false

/-- The type has fields of its own. -/
def has_fields : Option Ty → Bool
  | some (.TyTuple _) | some (.TyAdt _ _) => true
  | _ => false

/-- `RL_Execute.projection_of`: the variable and the fields, if the expression
is such a place. -/
def projection (e : Expr) : Option CapturePath :=
  fold_expr (fun e children => match e.kind with
    | .EVar x => if is_local x then some (x, []) else none
    | .EField base f =>
      if has_fields (typeof_expr base) then (children.head?.bind id).map fun (x, fs) => (x, fs ++ [f]) else none
    | _ => none) e

/-- `RL_Execute.capture_paths`: the places of the variables `free` that the
body uses, in the order of their first use. A place is left out if the whole of
it is captured with another one. -/
def capture_paths (free : List Name) (body : Expr) : List (CapturePath × Ty) :=
  let demands : List (CapturePath × Ty) := fold_expr (fun e children =>
    match projection e, typeof_expr e with
    | some key, some t => [(key, t)]
    | _, _ => children.flatten) body
  let paths := ((demands.filter fun (key, _) => free.contains key.1).foldl
    (fun ps (key, t) => if ps.any (·.1 == key) then ps else (key, t) :: ps) []).reverse
  paths.filter fun ((x, fs), _) => !paths.any fun ((y, gs), _) =>
    x == y && gs.length < fs.length && fs.take gs.length == gs

/-- The first number for the variables of the captures: above those in use, since
a closure may be in the body of another one. -/
def first_capture (free : List Name) : Nat :=
  free.foldl (fun n x => match x with
    | .Gen i => max n (i + 1)
    | _ => n) 0

/-- `RL_Execute.rename_capture`: the captured places become variables. -/
def rename_captures (names : List (CapturePath × Name)) (body : Expr) : Expr :=
  map_expr (fun e => match (projection e).bind (List.lookup · names) with
    | some x => .mk (.EVar x) (typeof_expr e)
    | none => e) body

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
    let bind := match mode with
      | some .Mut => CaptureUse.Write
      | some .Shared => .Read
      | none => if builtin_copy ge t then .Read else .Take
    if structural_pat p && is_ref t then match t with
      | .TyRef _ m u => pattern_use ge k (adjust_binding mode m) p u
      | _ => []
    else match p with
    | .PVar _ _ => [bind]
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
    | .POr ps => ps.flatMap (sub · t)
    | _ => []

def strongest (us : List CaptureUse) : CaptureUse :=
  if us.contains .Take then .Take else if us.contains .Write then .Write else .Read

def scrutinee_use (ge : Genv) (ps : List Pat) (e : Expr) : CaptureUse :=
  match typeof_expr e with
  | some t => strongest (ps.flatMap fun p => pattern_use ge (pat_size p + ty_size t + 1) none p t)
  | none => .Take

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
  | .SExpr _ _ | .SLocalStatic _ _ _ _ | .SLocalConst _ _ _ => [none]
  | .SLet _ _ none | .SBreak | .SContinue => []
termination_by structural s => s

def stmts_uses (ge : Genv) : List Stmt → List (Option CaptureUse)
  | [] => []
  | s :: ss => stmt_uses ge s ++ stmts_uses ge ss
termination_by structural ss => ss

def fn_uses (ge : Genv) : FnDecl → List (Option CaptureUse)
  | .mk _ _ _ b => block_uses ge b
termination_by structural f => f

end

/-- The uses of the variables in the body, each with the type of the variable.
The result for an expression depends on how its place is used; `none`: it is
evaluated, which moves a value that is not `Copy`. -/
def capture_uses (ge : Genv) (body : Expr) : List (Name × Ty × CaptureUse) :=
  fold_expr (α := Option CaptureUse → List (Name × Ty × CaptureUse)) (fun e children mode =>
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
    match e.kind with
    | .EVar x => [(x, t, use)]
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
    | .EBlock b | .ELoop b | .EUnsafe b => block b 0
    | .EIf _ b _ | .EWhile _ b | .EFor _ _ b => (children.take 1).flatMap (· none) ++ block b 1
    | .EClosure true _ _ _ => (children.flatMap (· none)).map fun (x, t, _) => (x, t, copied t)
    | _ => children.flatMap (· none)) body none

/-- `RL_Execute.capture_mode`: `none` is by value. -/
def capture_mode (moved : Bool) (uses : List CaptureUse) : Option Mut :=
  match strongest uses with
  | .Take => none
  | .Write => if moved then none else some .Mut
  | .Read => if moved then none else some .Shared

/-- How the body gets the closure: `&`, `&mut`, or the closure itself (`Fn`,
`FnMut`, `FnOnce`). `none` is by value. -/
def closure_mode (uses : List CaptureUse) : Option Mut :=
  match strongest uses with
  | .Take => none
  | .Write => some .Mut
  | .Read => some .Shared

end RustLight
