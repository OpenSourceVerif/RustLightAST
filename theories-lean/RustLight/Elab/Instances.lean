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

def sized_type (t : Ty) : Bool := !unsized_type t && !(t matches .TyConst _)

/-- The type can be an argument for a type parameter that needs a size: every closure is a
`dyn Fn` here. -/
def sized_argument (ge : Genv) (t : Ty) : Bool := sized_type t || (ge.late_types && match t with
  | .TyDynFn (.TyCalls _ :: _) _ => false
  | .TyDynFn _ _ => true
  | _ => false)

/-- The type parameter `v` has the bound `?Sized`. -/
def maybe_unsized (gs : List Gparam) (ws : List Wpred) (v : TyvarId) : Bool :=
  gs.any (fun g => match g with
    | .GPType n bs => n == v && bs.contains .BMaybeSized
    | _ => false) ||
  ws.any fun w => match w with
    | .WType (.TyAdt ⟨[n], _⟩ []) bs => n == v && bs.contains .BMaybeSized
    | _ => false

mutual

/-- The arguments of the types in `t` have sizes where they need them. -/
def sized_parts (ge : Genv) : Ty → Bool
  | .TyAdt p ts =>
    (match p.resolved_path.bind (List.lookup · ge.adt_table) with
      | some (.IStruct _ _ _ gs ws _) | some (.IUnion _ _ _ gs ws _) | some (.IEnum _ _ _ gs ws _) =>
        ((formal_ids gs).zip ts).all fun (v, t) => t matches .TyConst _ || maybe_unsized gs ws v || sized_argument ge t
      | _ => true) && all_sized_parts ge ts
  | .TyTuple ts => ts.all (sized_argument ge) && all_sized_parts ge ts
  | .TyArray t _ | .TySlice t | .TyLib .Vec t | .TyLib .MaybeUninit t => sized_argument ge t && sized_parts ge t
  | .TyRef _ _ t | .TyPtr _ t | .TyBox t | .TyRc t | .TyPhantom t | .TyLib _ t => sized_parts ge t
  | _ => true

def all_sized_parts (ge : Genv) : List Ty → Bool
  | [] => true
  | t :: ts => sized_parts ge t && all_sized_parts ge ts

end

/-- Lean only: the type is `Unpin`. What is behind a pointer does not matter. The fuel is for
the types in types. -/
def unpin (ge : Genv) : Nat → Ty → Bool
  | 0, _ => true
  | k + 1, t => match t with
    | .TyTuple ts => ts.all (unpin ge k)
    | .TyArray u _ | .TySlice u | .TyPhantom u => unpin ge k u
    | .TyLib l u => l matches .NonNull | .Weak | .Ref | .RefMut | .Layout || unpin ge k u
    | .TyAdt ⟨_, some q⟩ ts =>
      let fields := fun gs (types : List Ty) => types.all fun u =>
        (type_at ge q.dropLast ((formal_ids gs).zip ts) none u).all (unpin ge k)
      std_path ge ["marker", "PhantomPinned"] != some q && (written_impl ge ["marker", "Unpin"] q ||
        match ge.adt_table.lookup q with
        | some (.IStruct _ _ _ gs _ fs) | some (.IUnion _ _ _ gs _ fs) => fields gs (field_types fs)
        | some (.IEnum _ _ _ gs _ vs) => fields gs (vs.flatMap fun v => field_types v.2)
        | _ => assumes ge ["marker", "Unpin"] t)
    | _ => true

def is_unpin (ge : Genv) (t : Ty) : Bool := unpin ge (ge.adt_table.length + ty_size t) t

/-- Lean only: a bound like `Fn(A) -> B`, as the name of its trait and `dyn Fn(A) -> B`.
Every closure and every function has such a type here. -/
def callable_bound (ge : Genv) : Bound → Option (String × Ty)
  | .BTrait [n] [.TyDynFn ts t] => some (symbol_name ge.symbols n, .TyDynFn ts t)
  | _ => none

/-- A pointer to a slice or an array, or the slice, the array or the `Vec` itself: whether it
is a reference, and the type of the elements. -/
def sequence_type : Ty → Option (Bool × Ty)
  | .TySlice t | .TyArray t _ | .TyLib .Vec t => some (false, t)
  | .TyRef _ _ (.TySlice t) | .TyRef _ _ (.TyArray t _) => some (true, t)
  | _ => none

/-- `==` compares the elements of the sequences `t` and `u`: their types. A `Vec` is on one side, or
an array and a slice; one of them may be behind a reference. -/
def compared_sequences (t u : Ty) : Option (Ty × Ty) := do
  let (r, a) ← sequence_type t
  let (s, b) ← sequence_type u
  let vec := fun t => t matches Ty.TyLib .Vec _
  let array := fun t => t matches Ty.TyArray _ _
  let ref_array := fun t => t matches Ty.TyRef _ _ (.TyArray _ _)
  let fits := if r && s then false
    else if vec t || vec u then !(array t || ref_array t || (ref_array u && u matches .TyRef _ .Mut _))
    else match t, u with
      | .TyArray _ m, .TyArray _ n => m == n
      | _, _ => (!r && !s) || ((array t && !ref_array u) || (array u && !ref_array t))
  if fits then some (a, b) else none

/-- One is a `String`, and the other one, too, or a `str` or a `&str`. -/
def compared_strings (string : Ty → Bool) (t u : Ty) : Bool :=
  let text := fun t => string t || t matches .TyStr | .TyRef _ .Shared .TyStr
  if string t then text u else if string u then text t else t == .TyStr && u == .TyStr

def is_string (ge : Genv) : Ty → Bool
  | .TyAdt ⟨_, some p⟩ [] => std_path ge ["string", "String"] == some p
  | _ => false

/-- What `t: PartialEq<u>` asks of other types; `none` if it is false. A type that is not known
asks nothing. -/
def equality_goals (ge : Genv) (tr : TraitId) : Nat → Ty → Ty → Option (List TraitGoal)
  | 0, _, _ => some []
  | k + 1, t, u =>
    if compared_strings (is_string ge) t u then some []
    else match compared_sequences t u with
    | some (a, b) => equality_goals ge tr k a b
    | none => match t, u with
      | .TyVar _, _ | _, .TyVar _ | .TyNever, _ | _, .TyNever => some []
      | .TyRef _ _ a, .TyRef _ _ b | .TyBox a, .TyBox b | .TyRc a, .TyRc b | .TyLib .Cell a, .TyLib .Cell b
      | .TyLib .RefCell a, .TyLib .RefCell b | .TyLib .ManuallyDrop a, .TyLib .ManuallyDrop b => equality_goals ge tr k a b
      | .TyTuple ts, .TyTuple us =>
        if ts.length != us.length then none
        else ((ts.zip us).mapM fun (a, b) => equality_goals ge tr k a b).map List.flatten
      | .TyAdt p ts, .TyAdt q us =>
        if p.resolved_path != q.resolved_path || (ground_types ts && ground_types us && ts != us) then none else some [(tr, t)]
      | .TyInt i, .TyInt j => if i == j then some [] else none
      | .TyBool, .TyBool | .TyChar, .TyChar | .TyUnit, .TyUnit | .TyPtr _ _, .TyPtr _ _ | .TyFn _ _ _, .TyFn _ _ _
      | .TyPhantom _, .TyPhantom _ | .TyLib .NonNull _, .TyLib .NonNull _ | .TyLib .Layout _, .TyLib .Layout _ => some []
      | _, _ => none

/-- What a bound asks of `t`. A bound on a trait of the crate is a goal; `Clone`,
`Copy` and `Sized` are decided here. Lifetimes are left to rustc. Lean only: a
trait may be one of the library, and `Send` and `Sync` always hold. -/
def bound_goals (ge : Genv) (m : PathId) (t : Ty) : Bound → Option (List TraitGoal)
  | .BLifetime _ | .BMaybeSized => some []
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
          | some ["cmp", "PartialEq"] | some ["cmp", "Eq"] => do
            let tr ← lookup_item ge ge.trait_table m p
            if t matches .TyAdt _ _ then some [(tr, t)] else equality_goals ge tr (ty_size t + 1) t t
          | some ["marker", "Unpin"] => if is_unpin ge t then some [] else none
          -- The target of the pointer `t` is `Unpin`.
          | some ["marker", "UnpinTarget"] => if (deref_type t).all (is_unpin ge) then some [] else none
          | _ => (lookup_item ge ge.trait_table m p).map fun tr => [(tr, t)]
      | _ => none

/-- The calling convention of a function or a function pointer. -/
def callable_abi (ge : Genv) : Ty → Abi
  | .TyFn k _ _ => k.abi
  | .TyDynFn (.TyCode (.TyAdt ⟨_, some p⟩ _) :: _) _ => match function_context ge p with
    | some (_, _, f) => f.sig.abi
    | none => match ge.trait_table.lookup p.dropLast with
      | some (.ITrait _ _ _ _ _ _ sigs _) => ((sigs.find? (some ·.name == p.getLast?)).map (·.abi)).getD .Rust
      | _ => .Rust
  | _ => .Rust

/-- The type is the callable type `u`, or a function pointer with its signature. -/
def meets_callable (ge : Genv) (t u : Ty) : Bool := t == u || callable_abi ge t == .Rust && match t, u with
  | .TyFn ⟨false, _⟩ ts r, .TyDynFn us v | .TyDynFn (.TyCode _ :: ts) r, .TyDynFn us v => ts == us && r == v
  | _, _ => false

def requirements (ge : Genv) (m : PathId) (theta : TyContext) (self : Option Ty) (gs : List Gparam)
    (ws : List Wpred) : Option (List TraitGoal) := do
  let bounds := fun t (bs : List Bound) => (bs.mapM fun b => match callable_bound ge b with
    | some (_, u) => if (type_at ge m theta self u).any (meets_callable ge t) then some [] else none
    | none => bound_goals ge m t b).map List.flatten
  let xs ← gs.mapM fun g => match g with
    | .GPLifetime _ => some []
    | .GPConst n => match theta.lookup n with
      | some (.TyConst _) => some []
      | _ => none
    | .GPType n bs => do
      let t ← theta.lookup n
      if ground_type t && (sized_argument ge t || maybe_unsized gs ws n && !(t matches .TyConst _)) then bounds t bs else none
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
    | .GPLifetime _ | .GPConst _ => []) ++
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
    | .GPLifetime _ | .GPConst _ => []) ++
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

/-- The expression is the value of an associated constant. -/
def constant_call (ge : Genv) : EKind → Bool
  | .ECall (.mk (.EPath p _) _) [] [] => (p.resolved_path.bind (function_context ge)).any fun (_, _, f) => f.sig.is_value
  | .ETraitCall tr _ n _ [] => (trait_signature ge tr n).any (·.is_value)
  | _ => false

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
