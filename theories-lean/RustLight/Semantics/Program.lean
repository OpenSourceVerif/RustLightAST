import RustLight.Elab.CheckInstance
import RustLight.Semantics.Values

/-!
# Programs

What the evaluator runs: the elaborated bodies of all the functions that a run
may call, each for its type arguments. They are found from one function on; a
function that is not used is not looked at. rustc collects the same instances
before it makes code.

Isabelle elaborates the body of a function at every call
(`RL_Execute.prepare_call`).
-/

namespace RustSource

/-- The passes a program goes through before it runs. -/
inductive Stage
  | parse | resolve | type | instance | borrow
  deriving Repr, BEq, DecidableEq, Inhabited

def Stage.name : Stage → String
  | .parse => "parse"
  | .resolve => "resolve"
  | .type => "type"
  | .instance => "instance"
  | .borrow => "borrow"

/-- Why a program is not run: the pass that refuses it, the function it is in,
and the reason. -/
structure Refusal where
  stage : Stage
  function : String := ""
  why : String
  deriving Repr, BEq, Inhabited

/-- A function for given type arguments: where its body stands, its parameters
and its body. -/
structure Instance where
  scope : Genv
  module : PathId
  theta : TyContext
  self : Option Ty
  params : List (Pat × Ty)
  ret : Ty
  body : Blk
  deriving Inhabited

/-- `consts` and `statics`: the constants and the statics, elaborated. `types`: the
structs and enums that values are made of; `drops`, `clones`: their written
implementations of `Drop` and `Clone`. -/
structure Program where
  ge : Genv
  instances : List (FnKey × Instance) := []
  consts : List (PathId × Expr) := []
  statics : List (PathId × Mut × Ty × Expr) := []
  types : List AdtId := []
  drops : List (AdtId × FnKey) := []
  clones : List (AdtId × FnKey) := []
  deriving Inhabited

/-! ## Names -/

/-- The function `p` with the type arguments `ts`, as it is named in `ge`. -/
def function_key (ge : Genv) (p : PathId) (ts : List Ty) : FnKey :=
  if is_block_path ge p then .Fn [p.headD 0, 0, last_name p] (canon_tys ts) (ge.block_functions.drop (p.getD 1 0))
  else .Fn p (canon_tys ts) []

/-- The module that a constant or a static is in; it may be in a function. -/
def item_module (ge : Genv) (p : PathId) : PathId := (ge.fn_modules.lookup p).getD p.dropLast

/-- A struct or an enum. -/
def adt_of : Ty → Option AdtId
  | .TyAdt p ts => p.resolved_path.map (⟨·, canon_tys ts⟩)
  | _ => none

def method_key (tr : TraitId) (t : Ty) (n : SymId) (ts : List Ty) : FnKey :=
  .Method tr (canon_ty t) n (canon_tys ts)

def show_instance (ge : Genv) (p : PathId) (ts : List Ty) : String :=
  show_path ge p ++ if ts.isEmpty then "" else "::<" ++ ", ".intercalate (ts.map show_ty) ++ ">"

def show_key (ge : Genv) : FnKey → String
  | .Fn p ts _ => show_instance ge (if is_block_path ge p then [last_name p] else p) ts
  | .Method tr t n ts => s!"<{show_ty t} as {show_path ge tr}>::{show_instance ge [n] ts}"

/-! ## Uses -/

def Stmt.exprs : Stmt → List Expr
  | .SLet _ _ e | .SReturn e => e.toList
  | .SExpr e _ => [e]
  | .SLetElse _ _ e b => [e, .mk (.EBlock b) none]
  | .SBreak | .SContinue | .SLocalFn _ | .SLocalStatic _ _ _ _ | .SLocalConst _ _ _ => []

/-- The immediate subexpressions, each with the block it is in, if that is a part
of the expression. The functions declared in a block are not parts of it. -/
def children (e : Expr) : List (Option Blk × Expr) :=
  let out := fun (es : List Expr) => es.map (none, ·)
  let inside := fun (b : Blk) => (b.stmts.flatMap Stmt.exprs ++ b.tail.toList).map (some b, ·)
  match e.kind with
  | .ELit _ | .EVar _ | .EPath _ _ | .EAssocPath _ _ _ | .EPanic _ | .EContinue _ => []
  | .ETuple es | .EArray es | .ECtor _ _ es | .ETraitCall _ _ _ _ es | .EBuiltin _ _ es => out es
  | .EStruct _ _ fs => out (fs.map (·.2))
  | .EField e _ | .EUnOp _ e | .ECast e _ | .EBorrow _ e | .EIdentity _ _ e | .EBoxNew _ e | .ERcNew _ e
  | .EClosure _ _ _ e | .EAddrOf _ e | .ERepeat e _ | .ERepeatOf e _ | .ELabeled _ e => out [e]
  | .EBreak _ e | .EReturn e => out e.toList
  | .ERange lo hi _ => out (lo.toList ++ hi.toList)
  | .EIndex a b | .EBinOp _ a b | .EAssign a b | .EAssignOp _ a b => out [a, b]
  | .ECall e _ args | .EMethod e _ _ args _ => out (e :: args)
  | .EBlock b | .ELoop b | .EUnsafe b => inside b
  | .EIf c b alt | .EIfLet _ c b alt => out [c] ++ inside b ++ out alt.toList
  | .EIfLetChain cs b alt => out (cs.map (·.2)) ++ inside b ++ out alt.toList
  | .EMatch e arms => out (e :: arms.flatMap fun | .mk _ g e => g.toList ++ [e])
  | .EWhile c b | .EFor _ c b => out [c] ++ inside b

/-- What a body needs. -/
inductive Use
  | Function (key : FnKey)
  | Const (p : PathId)
  | Static (p : PathId)
  | Type (c : AdtId) (t : Ty)
  deriving BEq

/-- The uses in an expression that stands in `ge`. -/
def uses_in : Nat → Genv → PathId → Expr → List Use
  | 0, _, _, _ => []
  | k + 1, ge, m, e =>
    let path := fun p ts =>
      if (function_context ge p).isSome then [Use.Function (function_key ge p ts)]
      else if has_key ge.const_table p then [.Const p]
      else if has_key ge.static_table p then [.Static p] else []
    let here := match e.kind with
      | .EPath p ts => (p.resolved_path.map (path · ts)).getD []
      | .EVar (.Global _ p) => path p []
      | .ETraitCall tr t n ts _ => [.Function (method_key tr t n ts)]
      | _ => []
    let made := match (typeof_expr e).bind fun t => (adt_of t).map (·, t) with
      | some (c, t) => [.Type c t]
      | none => []
    here ++ made ++ (children e).flatMap fun (b, x) =>
      uses_in k (match b with
        | some b => enter_block ge m b
        | none => ge) m x

/-! ## Collecting -/

abbrev Collect := Except Refusal

/-- An error of an earlier pass, with the function it is in. -/
def lift_elab {α} (stage : Stage) (function : String) : Elab α → Collect α
  | .ok a => .ok a
  | .error why => .error { stage, function, why }

/-- An error of `check_instance`, which resolves names and then infers types. -/
def lift_check {α} (function : String) (ge : Genv) (m : PathId) (f : FnDecl) (r : Elab α) : Collect α :=
  lift_elab (match (resolve_function { ge with late_types := true } m f).run 0 with
    | .ok _ => .type
    | .error _ => .resolve) function r

/-- The body of a function. -/
def make_instance (ge : Genv) (key : FnKey) : Collect Instance := do
  let name := show_key ge key
  let missing := fun {α} why => (.error { stage := .instance, function := name, why } : Collect α)
  match key with
  | .Fn p ts blocks => do
    let ge := { ge with block_functions := blocks }
    let some (scope, m, f) := function_context ge p | missing "a function that is not there"
    let (_, _, theta, b) ← lift_check name scope m f (prepare_instance ge p ts)
    return ⟨scope, m, theta, none, b.params, b.ret, b.body⟩
  | .Method tr t n ts => do
    let some (m, theta, f) := method_instance ge tr t n ts | missing "no implementation of the trait"
    let scope := { ge with block_functions := [] }
    let b ← lift_check name scope m f (check_instance scope m theta (some t) f)
    return ⟨scope, m, theta, some t, b.params, b.ret, b.body⟩

/-- Make what is missing, one after the other. The fuel is for instances without
end (`f::<T>` that uses `f::<Box<T>>`). -/
def collect : Nat → Program → List Use → Collect Program
  | _, prog, [] => .ok prog
  | 0, _, _ => .error { stage := .instance, why := "too many instances" }
  | k + 1, prog, use :: rest =>
    let ge := prog.ge
    match use with
    | .Function key =>
      if (prog.instances.lookup key).isSome then collect k prog rest
      else do
        let i ← make_instance ge key
        let body := Expr.mk (.EBlock i.body) (some i.ret)
        collect k { prog with instances := (key, i) :: prog.instances }
          (uses_in (expr_size body + 1) i.scope i.module body ++ rest)
    | .Const p =>
      if (prog.consts.lookup p).isSome then collect k prog rest
      else match ge.const_table.lookup p with
        | none => .error { stage := .instance, why := s!"cannot find `{show_path ge p}`" }
        | some (raw, e) => do
          let (_, x) ← lift_elab .type (show_path ge p) (const_expr ge (item_module ge p) raw e)
          collect k { prog with consts := (p, x) :: prog.consts } (uses_in (expr_size x + 1) ge (item_module ge p) x ++ rest)
    | .Static p =>
      if (prog.statics.lookup p).isSome then collect k prog rest
      else do
        let (m, t, x) ← lift_elab .type (show_path ge p) (static_expr ge p)
        collect k { prog with statics := (p, m, t, x) :: prog.statics }
          (uses_in (expr_size x + 1) ge (item_module ge p) x ++ rest)
    | .Type c t =>
      if prog.types.contains c then collect k prog rest
      else
        let key := fun (impl : Option (TraitId × SymId)) => impl.toList.map fun (tr, n) => method_key tr t n []
        let drops := key (drop_impl ge t)
        let clones := key (clone_impl ge t)
        collect k { prog with
            types := c :: prog.types
            drops := drops.map (c, ·) ++ prog.drops
            clones := clones.map (c, ·) ++ prog.clones }
          ((drops ++ clones).map Use.Function ++ rest)

/-- The program that runs the function `p`, which has no parameters. -/
def build_program (ge : Genv) (p : PathId) : Collect Program :=
  collect 100000 { ge := { ge with block_functions := [] } } [.Function (.Fn p [] [])]

end RustSource
