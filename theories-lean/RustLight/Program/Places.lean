import RustLight.Program.Collect

/-!
# Places, constants and alternatives

What the borrow checker and the evaluator have to agree on, and what can be told without running
anything: which expressions are places, which borrows are of a constant, and the order in
which the alternatives of a pattern are tried.
-/

namespace RustLight

/-! ## Places -/

/-- The static that a path stands for. -/
def static_path (prog : Program) : EKind → Option PathId
  | .EPath p _ => p.resolved_path.filter (has_key prog.statics)
  | .EVar (.Global _ p) => if has_key prog.statics p then some p else none
  | _ => none

/-- The expression is a place, if its parts are. -/
def is_place (prog : Program) : EKind → Bool
  | .EVar (.Global i p) => (static_path prog (.EVar (.Global i p))).isSome
  | .EPath p ts => (static_path prog (.EPath p ts)).isSome
  | .EVar _ | .EField _ _ | .EIndex _ _ | .EUnOp .OpDeref _ => true
  | _ => false

/-- The shared borrow of the expression is a reference to a constant, which has a
cell of its own (rvalue static promotion in rustc). -/
def promotable (prog : Program) (e : Expr) : Bool :=
  fold_expr (fun e children => children.all id && match e.kind with
    | .EPath _ _ => (static_path prog e.kind).isNone
    | .ELit _ | .ETuple _ | .EArray _ | .ERepeat _ _ | .ECtor _ _ _ | .EStruct _ _ _ | .EBorrow .Shared _ => true
    | .EUnOp op _ => op != .OpDeref
    | .EBinOp op _ _ => op != .OpDiv && op != .OpRem
    | .EClosure _ _ _ _ => (free_vars e).isEmpty
    -- Not the address of a pointer as a number.
    | .ECast a t => !(t matches .TyInt _) || (typeof_expr a).any fun u => !(u matches .TyPtr _ _ | .TyFn _ _ _ | .TyDynFn _ _)
    | k => constant_call prog.ge k) e

/-- The same for a borrow of either kind: the only `&mut` of a constant is `&mut []`. -/
def promoted (prog : Program) (m : Mut) (e : Expr) : Bool :=
  if m == .Shared then promotable prog e else e.kind matches .EArray []

/-- The place is behind a reference or a raw pointer. -/
def behind_pointer (e : Expr) : Bool :=
  let pointer := fun (e : Expr) => typeof_expr e matches some (.TyRef _ _ _) | some (.TyPtr _ _)
  fold_expr (fun e children => match e.kind with
    | .EUnOp _ a | .EField a _ | .EIndex a _ => pointer a || children.headD false
    | _ => false) e

/-! ## Alternatives -/

mutual

/-- The alternatives of a pattern, without the `|` in it. -/
def pat_alternatives : Pat → List Pat
  | .POr ps => pats_or ps
  | .PAt m x p => (pat_alternatives p).map (.PAt m x)
  | .PRef m p => (pat_alternatives p).map (.PRef m)
  | .PTuple ps => (pats_alternatives ps).map .PTuple
  | .PCtor path (some ps) => (pats_alternatives ps).map (.PCtor path ∘ some)
  | .PStruct path fs rest => (field_alternatives fs).map (.PStruct path · rest)
  | .PSlice before rest after =>
    (pats_alternatives before).flatMap fun x => (pats_alternatives after).map fun y => .PSlice x rest y
  | p => [p]

def pats_or : List Pat → List Pat
  | [] => []
  | p :: ps => pat_alternatives p ++ pats_or ps

/-- One alternative for each of the patterns, in every way; the choice for the
last one changes fastest. -/
def pats_alternatives : List Pat → List (List Pat)
  | [] => [[]]
  | p :: ps => (pat_alternatives p).flatMap fun q => (pats_alternatives ps).map (q :: ·)

def field_alternatives : List (SymId × Pat) → List (List (SymId × Pat))
  | [] => [[]]
  | (n, p) :: fs => (pat_alternatives p).flatMap fun q => (field_alternatives fs).map ((n, q) :: ·)

end

/-- The patterns to try for the arms of a match. An arm with a guard counts once
for each alternative of its pattern, since the guard runs again for the next
one that matches. -/
def arm_cases (arms : List Arm) : List (Pat × Option Expr × Expr) :=
  arms.flatMap fun | .mk p g e => (if g.isSome then pat_alternatives p else [p]).map (·, g, e)

end RustLight
