import RustLight.Elab.Typing

/-!
# Generic functions and trait implementations

`theories/elab/RL_Instances.thy`. A generic declaration stays as it is; each
use has type arguments. A trait goal `(trait, type)` is solved by the only
implementation that matches.
-/

namespace RustLight

/-- The type arguments of a use: those written, or fresh variables. -/
def instantiate_i (gs : List Gparam) (ts : List Ty) : Infer TyContext := do
  let us ← if ts.isEmpty then (formal_ids gs).mapM fun _ => fresh_ivar .IKGeneral else pure ts
  lift_i (type_args gs us) "wrong number of type arguments"

def signature_at (ge : Genv) (m : PathId) (theta : TyContext) (self : Option Ty) (sig : FnSig) : Option Ty := do
  let norm := type_at ge m theta self
  let ts ← sig.args.mapM fun (_, t) => norm t
  let t ← norm (sig.ret.getD .TyUnit)
  some (.TyDynFn ts t)

abbrev TraitGoal := TraitId × Ty

/-- An implementation that matches a goal: its module, its type arguments, its
generics and predicates, its methods. -/
structure ImplInstance where
  module : PathId
  theta : TyContext
  gparams : List Gparam
  preds : List Wpred
  fns : List FnDecl

def match_impl (ge : Genv) (tr : TraitId) (t : Ty) : PathId × Item → Option ImplInstance
  | (m, .IImpl _ gs (some name) head ws fs) =>
    if lookup_item ge ge.trait_table m name != some tr then none
    else match (do
        let theta ← instantiate_i gs []
        let pat ← lift_i (type_at ge m theta none head) "unsupported type of an implementation"
        unify_ty pat t
        return theta : Infer TyContext).run {} with
      | .ok (env, s) =>
        let theta := env.map fun (v, u) => (v, resolve_ivar s u)
        if theta.all fun (_, u) => ground_type u then some ⟨m, theta, gs, ws, fs⟩ else none
      | .error _ => none
  | _ => none

def select_impl (ge : Genv) (tr : TraitId) (t : Ty) : Option ImplInstance :=
  match ge.impl_table.filterMap (match_impl ge tr t) with
  | [x] => some x
  | _ => none

def sized_type : Ty → Bool
  | .TyDynFn _ _ | .TySlice _ | .TyStr => false
  | _ => true

/-- Lean only: a bound like `Fn(A) -> B`, as the name of its trait and `dyn Fn(A) -> B`.
Every closure and every function has such a type here. -/
def callable_bound (ge : Genv) : Bound → Option (String × Ty)
  | .BTrait [n] [.TyDynFn ts t] => some (symbol_name ge.symbols n, .TyDynFn ts t)
  | _ => none

/-- What a bound asks of `t`. A bound on a trait of the crate is a goal; `Clone`,
`Copy` and `Sized` are decided here. Lifetimes are left to rustc. Lean only: a
trait may be one of the library, and `Send` and `Sync` always hold. -/
def bound_goals (ge : Genv) (m : PathId) (t : Ty) : Bound → Option (List TraitGoal)
  | .BLifetime _ => some []
  | .BTrait p args =>
    if !args.isEmpty then none
    else match lookup_path_hits ge ge.trait_table m p with
      | [tr] => some [(tr, t)]
      | [] =>
        if (match path_names ge.symbols p with
            | ["Clone"] => cloneable ge t
            | ["Sized"] => sized_type t
            | ["Copy"] => builtin_copy ge t
            | _ => false) then some []
        else match std_item ge m p with
          | some ["clone", "Clone"] => if cloneable ge t then some [] else none
          | some ["marker", "Copy"] => if builtin_copy ge t then some [] else none
          | some ["marker", "Sized"] => if sized_type t then some [] else none
          | some ["marker", "Send"] | some ["marker", "Sync"] => some []
          | _ => (lookup_item ge ge.trait_table m p).map fun tr => [(tr, t)]
      | _ => none

def requirements (ge : Genv) (m : PathId) (theta : TyContext) (self : Option Ty) (gs : List Gparam)
    (ws : List Wpred) : Option (List TraitGoal) := do
  let bounds := fun t (bs : List Bound) => (bs.mapM fun b => match callable_bound ge b with
    | some (_, u) => if type_at ge m theta self u == some t then some [] else none
    | none => bound_goals ge m t b).map List.flatten
  let sized := fun t => sized_type t || (ge.late_types && match t with
    | .TyDynFn _ _ => true
    | _ => false)
  let xs ← gs.mapM fun g => match g with
    | .GPLifetime _ => some []
    | .GPType n bs => do
      let t ← theta.lookup n
      if ground_type t && sized t then bounds t bs else none
  let ys ← ws.mapM fun w => match w with
    | .WLifetime _ _ => some []
    | .WType u bs => do bounds (← type_at ge m theta self u) bs
  some (xs ++ ys).flatten

/-- The goals behind a goal: the bounds of the implementation that matches,
and the predicates and supertraits of the trait. -/
def subgoals_for (ge : Genv) (goal : TraitGoal) : Option (List TraitGoal) := do
  let (tr, t) := goal
  let i ← select_impl ge tr t
  match ← ge.trait_table.lookup tr with
  | .ITrait _ _ _ [] supers predicates methods defaults => do
    let ns := methods.map (·.name)
    let ms := i.fns.map function_name
    let ds := defaults.map function_name
    if distinct ns && distinct ms && ms.all ns.contains && ns.all (fun n => ms.contains n || ds.contains n) then do
      let xs ← requirements ge i.module i.theta (some t) i.gparams i.preds
      let ys ← requirements ge tr.dropLast [] (some t) [] predicates
      let zs ← supers.mapM (bound_goals ge tr.dropLast t)
      some (xs ++ ys ++ zs.flatten).eraseDups
    else none
  | _ => none

/-- Depth-first: a goal is solved after those behind it; a cycle has no
solution. -/
def solve_traits : Nat → Genv → List TraitGoal → List TraitGoal → List TraitGoal → Option (List TraitGoal)
  | _, _, _, done, [] => some done
  | 0, _, _, _, _ :: _ => none
  | k + 1, ge, path, done, x :: xs =>
    if done.contains x || ge.assumed.contains x then solve_traits k ge path done xs
    else if path.contains x then none
    else do
      let ys ← subgoals_for ge x
      let checked ← solve_traits k ge (x :: path) done ys
      solve_traits k ge path (x :: checked) xs

def admissible (ge : Genv) : Option (List TraitGoal) → Bool
  | none => false
  | some [] => true
  | some xs => (solve_traits (xs.length + (1 + ge.impl_table.length) * (1 + ge.trait_table.length) +
      (xs.map fun (_, t) => ty_size t).sum + 1) ge [] [] xs).isSome

def allowed_signature (ge : Genv) (m : PathId) (theta : TyContext) (self : Option Ty) (sig : FnSig) : Bool :=
  admissible ge (requirements ge m theta self sig.gparams sig.preds)

/-- Lean only: what the bounds of a function say. -/
def bounds_assumed (ge : Genv) (m : PathId) (theta : TyContext) (self : Option Ty) (gs : List Gparam)
    (ws : List Wpred) : List TraitGoal :=
  let traits := fun (t : Ty) (bs : List Bound) => bs.filterMap fun b => match b with
    | .BTrait p [] => (lookup_item ge ge.trait_table m p).map (·, t)
    | _ => none
  gs.flatMap (fun g => match g with
    | .GPType n bs => ((theta.lookup n).map (traits · bs)).getD []
    | .GPLifetime _ => []) ++
  ws.flatMap fun w => match w with
    | .WType u bs => ((type_at ge m theta self u).map (traits · bs)).getD []
    | .WLifetime _ _ => []

/-- Lean only: the types with a bound like `Fn(A) -> B`. -/
def callables_assumed (ge : Genv) (m : PathId) (theta : TyContext) (self : Option Ty) (gs : List Gparam)
    (ws : List Wpred) : List (Ty × String × Ty) :=
  let of := fun (t : Ty) (bs : List Bound) => bs.filterMap fun b => do
    let (name, u) ← callable_bound ge b
    return (t, name, ← type_at ge m theta self u)
  gs.flatMap (fun g => match g with
    | .GPType n bs => ((theta.lookup n).map (of · bs)).getD []
    | .GPLifetime _ => []) ++
  ws.flatMap fun w => match w with
    | .WType u bs => ((type_at ge m theta self u).map (of · bs)).getD []
    | .WLifetime _ _ => []

/-- With the supertraits, and the predicates of the traits. -/
def with_supertraits (ge : Genv) : Nat → List TraitGoal → List TraitGoal
  | 0, goals => goals
  | k + 1, goals =>
    let more := goals.flatMap fun (tr, t) => match ge.trait_table.lookup tr with
      | some (.ITrait _ _ _ _ supers ws _ _) => bounds_assumed ge tr.dropLast [] (some t) [] (.WType .TySelf supers :: ws)
      | _ => []
    let new := (more.filter (!goals.contains ·)).eraseDups
    if new.isEmpty then goals else with_supertraits ge k (goals ++ new)

def trait_signature (ge : Genv) (tr : TraitId) (n : SymId) : Option FnSig := do
  match ← ge.trait_table.lookup tr with
  | .ITrait _ _ _ [] _ _ methods _ => methods.find? (·.name == n)
  | _ => none

def trait_default (ge : Genv) (tr : TraitId) (n : SymId) : Option FnDecl := do
  match ← ge.trait_table.lookup tr with
  | .ITrait _ _ _ _ _ _ _ defaults => defaults.find? (function_name · == n)
  | _ => none

/-- The method `n` of the trait `tr` for the type `t`: the module, the types of
the type parameters, the function. Lean only: it may be the one that the trait gives,
which stands in the module of the trait. -/
def method_instance (ge : Genv) (tr : TraitId) (t : Ty) (n : SymId) (ts : List Ty) :
    Option (PathId × TyContext × FnDecl) := do
  let decl ← trait_signature ge tr n
  let i ← select_impl ge tr t
  let d ← type_args decl.gparams ts
  match i.fns.find? (function_name · == n) with
  | none => do
    let f ← trait_default ge tr n
    if admissible ge (some [(tr, t)]) && allowed_signature ge tr.dropLast d (some t) decl
    then some (tr.dropLast, d, f) else none
  | some f => do
  let sig := f.sig
  let env ← type_args sig.gparams ts
  let theta := env ++ i.theta
  let a ← signature_at ge tr.dropLast d (some t) decl
  let b ← signature_at ge i.module theta (some t) sig
  if a == b && admissible ge (some [(tr, t)]) && allowed_signature ge tr.dropLast d (some t) decl
      && allowed_signature ge i.module theta (some t) sig
  then some (i.module, theta, f) else none

end RustLight
