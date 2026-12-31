import RustLight.Elab.CheckInstance
import RustLight.Semantics.Layout
import RustLight.Semantics.Capture
import Std.Data.HashSet

/-!
# Programs

What the evaluator runs: the elaborated bodies of all the functions that a run
may call, each for its type arguments. They are found from one function on; a
function that is not used is not looked at. rustc collects the same instances
before it makes code.

Isabelle elaborates the body of a function at every call
(`RL_Execute.prepare_call`).
-/

namespace RustLight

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
and its body. `is_value`: it is an associated constant. -/
structure Instance where
  scope : Genv
  module : PathId
  theta : TyContext
  self : Option Ty
  params : List (Pat × Ty)
  ret : Ty
  body : Blk
  abi : Abi := .Rust
  is_value : Bool := false
  deriving Inhabited

/-- `functions`: the functions that are not in blocks. `consts` and `statics`: the
constants and the statics, elaborated. `types`: the structs and enums that values are
made of; `drops`, `clones`: their written implementations of `Drop` and `Clone`. -/
structure Program where
  ge : Genv
  functions : Std.HashSet PathId := {}
  instances : List (FnKey × Instance) := []
  consts : List (PathId × Expr) := []
  statics : List (PathId × Mut × Ty × Expr) := []
  types : List AdtId := []
  drops : List (AdtId × FnKey) := []
  clones : List (AdtId × FnKey) := []
  deriving Inhabited

/-! ## Names -/

/-- The path is that of a function. -/
def Program.is_function (prog : Program) (ge : Genv) (p : PathId) : Bool :=
  if is_block_path ge p then (function_context ge p).isSome else prog.functions.contains p

def method_key (tr : TraitId) (t : Ty) (n : SymId) (ts : List Ty) : FnKey :=
  .Method tr (canon_ty t) n (canon_tys ts)

def show_instance (ge : Genv) (p : PathId) (ts : List Ty) : String :=
  show_path ge p ++ if ts.isEmpty then "" else "::<" ++ ", ".intercalate (ts.map show_ty) ++ ">"

def show_key (ge : Genv) : FnKey → String
  | .Fn p ts _ => show_instance ge (if is_block_path ge p then [last_name p] else p) ts
  | .Method tr t n ts => s!"<{show_ty t} as {show_path ge tr}>::{show_instance ge [n] ts}"

/-! ## Uses -/

mutual

/-- The structs, enums and unions in a type, also behind pointers. What they are made of is not
looked at. -/
def adts_in : Ty → List (AdtId × Ty)
  | .TyAdt p us => (adt_of (.TyAdt p us)).toList.map (·, .TyAdt p us)
  | .TyTuple ts => adts_in_all ts
  | .TyRef _ _ t | .TyPtr _ t | .TyBox t | .TyRc t | .TyArray t _ | .TySlice t | .TyLib _ t => adts_in t
  | _ => []

def adts_in_all : List Ty → List (AdtId × Ty)
  | [] => []
  | t :: ts => adts_in t ++ adts_in_all ts

end

/-- The types of the parts of a value of type `t`. -/
def part_types (ge : Genv) (t : Ty) : List Ty :=
  match shape_of ge (type_fuel ge t) t with
  | some (_, .Items u _) => [u]
  | some (_, .Parts ps _) => ps.map (·.ty)
  | some (_, .Variants _ vs) => vs.flatMap fun (_, _, ps, _) => ps.map (·.ty)
  | _ => []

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
    -- A value may also come from bytes, so what counts are the types.
    let types := (typeof_expr e).toList ++ match e.kind with
      | .EBuiltin _ ts _ => ts
      | _ => []
    here ++ (adts_in_all types).map (fun (c, t) => .Type c t) ++ (children e).flatMap fun (b, x) =>
      let (ge, m) := match b with
        | some b => enter_block ge m b
        | none => (ge, m)
      uses_in k ge m x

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
    return ⟨scope, m, theta, none, b.params, b.ret, b.body, f.sig.abi, f.sig.is_value⟩
  | .Method tr t n ts => do
    let some (m, theta, f) := method_instance { ge with late_types := true } tr t n ts | missing "no implementation of the trait"
    let scope := { ge with block_functions := [] }
    let b ← lift_check name scope m f (check_instance scope m theta (some t) f)
    return ⟨scope, m, theta, some t, b.params, b.ret, b.body, f.sig.abi, f.sig.is_value⟩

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
        let codes := codes_in i.theta i.self (expr_size body + 1) i.scope i.module body
        collect k { prog with ge := ge.with_codes codes, instances := (key, i) :: prog.instances }
          (uses_in (expr_size body + 1) i.scope i.module body ++ rest)
    | .Const p =>
      if (prog.consts.lookup p).isSome then collect k prog rest
      else match ge.const_table.lookup p with
        | none => .error { stage := .instance, why := s!"cannot find `{show_path ge p}`" }
        | some (raw, e) => do
          let (_, x) ← lift_elab .type (show_path ge p) (const_expr ge (p.dropLast) raw e)
          let codes := codes_in [] none (expr_size x + 1) ge (p.dropLast) x
          collect k { prog with ge := ge.with_codes codes, consts := (p, x) :: prog.consts } (uses_in (expr_size x + 1) ge (p.dropLast) x ++ rest)
    | .Static p =>
      if (prog.statics.lookup p).isSome then collect k prog rest
      else do
        let (m, t, x) ← lift_elab .type (show_path ge p) (static_expr ge p)
        let codes := codes_in [] none (expr_size x + 1) ge (p.dropLast) x
        collect k { prog with ge := ge.with_codes codes, statics := (p, m, t, x) :: prog.statics }
          (uses_in (expr_size x + 1) ge (p.dropLast) x ++ rest)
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
          ((drops ++ clones).map Use.Function ++ (adts_in_all (part_types ge t)).map (fun (c, t) => .Type c t) ++ rest)

/-- The program that runs the function `p`, which has no parameters. -/
def build_program (ge : Genv) (p : PathId) : Collect Program := do
  let prog ← collect 100000 { ge := { ge with block_functions := [] }, functions := .ofList (ge.fn_table.map (·.1)) }
    [.Function (.Fn p [] [])]
  -- A function may get closures that are found after it.
  return { prog with instances := prog.instances.map fun (key, i) =>
    (key, { i with scope := { i.scope with codes := prog.ge.codes } }) }

end RustLight
