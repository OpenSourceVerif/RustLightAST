import RustLight.Elab.Coerce

/-!
# Methods

Isabelle does not have this file. A method call becomes an ordinary call, whose
first argument is the receiver with its dereferences and its borrow written out.
The search is that of rustc: the receiver `x`, then `*x`, `**x`, .., at last an array
as a slice; each by value, then as `&`, then as `&mut`; the functions of the type
itself before those of traits.

A type parameter has the methods of its bounds alone (`opaque_type`).
-/

namespace RustSource
open RustLight (IntTy)

/-! ## What is called -/

/-- The call. `receiver` is the first argument of a method. -/
def call_i (ge : Genv) (env : LocalTypes) (visit : Expr → Option Ty → Infer Expr) (target : Target)
    (receiver : Option Expr) (args : List Expr) (want : Option Ty) : Infer Expr := do
  guard_i (!target.needs_unsafe || (env.lookup UNSAFE_MARK).isSome) "E0133: call to unsafe function needs an `unsafe` block"
  let first := receiver.toList
  let xs ← arguments_i ge env visit args (target.args.drop first.length) target.ret want
  let node := target.make (first ++ xs)
  if let .EBuiltin .CellGet [t] _ := node then defer_i (.ObCopy t "E0599")
  return .mk node (some target.ret)

def has_receiver (ge : Genv) (sig : FnSig) : Bool :=
  match sig.args.head? with
  | some (.PRawIdent n, _) | some (.PVar _ (.Raw n), _) => symbol_name ge.symbols n == "self"
  | _ => false

mutual

def subst_ty (theta : TyContext) : Ty → Ty
  | .TyVar v => (theta.lookup v).getD (.TyVar v)
  | .TyRef l m t => .TyRef l m (subst_ty theta t)
  | .TyPtr m t => .TyPtr m (subst_ty theta t)
  | .TyLib k t => .TyLib k (subst_ty theta t)
  | .TyBox t => .TyBox (subst_ty theta t)
  | .TyRc t => .TyRc (subst_ty theta t)
  | .TySlice t => .TySlice (subst_ty theta t)
  | .TyTuple ts => .TyTuple (substs_ty theta ts)
  | .TyDynFn ts t => .TyDynFn (substs_ty theta ts) (subst_ty theta t)
  | t => t

def substs_ty (theta : TyContext) : List Ty → List Ty
  | [] => []
  | t :: ts => subst_ty theta t :: substs_ty theta ts

end

/-- A function of `Elab/Library.lean`. -/
def library_target (g : LibFn) (own : List Ty) (owner : Option Ty := none) : Infer Target := do
  let name := "::".intercalate g.path
  -- `p.cast::<U>()` names the second parameter only.
  let missing := if own.isEmpty then g.arity else if g.call == .Cast then g.arity - own.length else 0
  guard_i (missing + own.length == g.arity)
    s!"E0107: `{name}` takes {g.arity} type arguments but {own.length} were supplied"
  let ts := (← (List.range missing).mapM fun _ => fresh_ivar .IKGeneral) ++ own
  let theta := (List.range ts.length).zip ts
  if let some u := owner then
    if let some t := library_type g.path.dropLast (ts.take 1) then
      guard_i (← try_unify t u) s!"E0599: no function `{name}` for {show_ty u}"
  let ret := subst_ty theta g.ret
  let make := fun xs => match g.call, xs with
    | .Cast, [x] => EKind.ECast x ret
    | .Call f, _ => .EBuiltin f ts xs
    | _, _ => .EPanic none
  match g.call with
  | .Cast | .Call _ => return { make, args := g.args.map (subst_ty theta), ret }
  | _ => throw s!"`{name}` is not supported here"

def drop_trait (ge : Genv) : Option TraitId := std_path ge ["ops", "Drop"]
def clone_trait (ge : Genv) : Option TraitId := std_path ge ["clone", "Clone"]

/-- The method `n` of the trait `tr` for the type `u`. -/
def trait_target (ge : Genv) (tr : TraitId) (u : Ty) (n : SymId) (own : List Ty) : Infer Target := do
  guard_i (some tr != drop_trait ge) "E0040: explicit use of destructor method"
  let sig ← lift_i (trait_signature ge tr n)
    s!"E0576: cannot find method `{symbol_name ge.symbols n}` in trait `{show_path ge tr}`"
  let ds ← instantiate_i sig.gparams own
  let scope := { ge with block_functions := [], function_items := [] }
  match ← signature_i scope tr.dropLast ds (some u) sig with
  | .TyDynFn args ret => return { make := .ETraitCall tr u n (ds.map (·.2)), args, ret }
  | _ => throw "not a method"

/-! ## Implementations -/

/-- There is an implementation of the trait for the type, as far as it is known. If
there is only one, it decides the rest of the type. -/
def has_impl (ge : Genv) (tr : TraitId) (u : Ty) : Infer Bool := do
  let u ← current_ty u
  if ge.assumed.contains (tr, u) then return true
  if ground_type u then return ge.impl_table.any fun i => (match_impl ge tr u i).isSome
  let s ← get
  if let .TyVar v := u then
    if kind_of s v != some .IKInt then return false
  let fits ← ge.impl_table.filterMapM fun (m, i) => match i with
    | .IImpl _ gs (some name) head _ _ =>
      if lookup_item ge ge.trait_table m name != some tr then return none
      else do
        let theta ← instantiate_i gs []
        let ok ← match type_at ge m theta none head with
          | none => pure false
          | some t => try_unify t u
        let s' ← get
        set s
        return if ok then some s' else none
    | _ => return none
  match fits with
  | [] => return false
  | [s'] => do
    set s'
    return true
  | _ => return true

/-- The traits with a method of this name. -/
def traits_with (ge : Genv) (n : SymId) (receiver : Bool) : List TraitId :=
  ge.trait_table.filterMap fun (tr, i) => match i with
    | .ITrait _ _ _ _ _ _ sigs _ =>
      if sigs.any fun sig => sig.name == n && (!receiver || has_receiver ge sig) then some tr else none
    | _ => none

/-! ## The search -/

/-- The types that `Self` may be, for a receiver of type `r`: `self`, `&self`,
`self: Box<Self>`, .. -/
def self_types : Ty → List Ty
  | .TyRef l m t => [.TyRef l m t, t]
  | .TyBox t => [.TyBox t, t]
  | .TyRc t => [.TyRc t, t]
  | t => [t]

/-- The first of the functions whose first parameter has the type `r`. -/
def first_fitting (r : Ty) : List (Infer Target) → Infer (Option Target)
  | [] => return none
  | g :: gs => do
    let s ← get
    let t ← g
    let ok ← match t.args with
      | a :: _ => try_unify a r
      | [] => pure false
    if ok then return some t
    set s
    first_fitting r gs

/-- The method for a receiver of exactly the type `r`, and the trait it is of. -/
def method_for (ge : Genv) (n : SymId) (own : List Ty) (r : Ty) : Infer (Option (Target × Option (TraitId × Ty))) := do
  let name := symbol_name ge.symbols n
  let inherent := (self_types r).flatMap fun u =>
    let crate := (type_owner ge u).toList.filterMap fun q => match ge.fn_table.lookup (q ++ [n]) with
      | some f => if has_receiver ge f.sig then some (function_target ge [n] (q ++ [n]) own) else none
      | none => none
    let library := ((owner_names u).bind fun q => library_function (q ++ [name])).toList.filterMap fun g =>
      if g.method then some (library_target g own) else none
    crate ++ library
  if let some t := ← first_fitting r inherent then return some (t, none)
  let mut found := []
  for u in self_types r do
    for tr in traits_with ge n true do
      let s ← get
      if ← has_impl ge tr u then
        let sig ← lift_i (trait_signature ge tr n) "a trait with type parameters is not supported"
        let first := sig.args.head?.bind fun (_, t) => type_at ge tr.dropLast [] (some u) t
        if ← (match first with
            | some t => try_unify t r
            | none => pure false) then found := found ++ [(tr, u)]
        else set s
      else set s
  match found with
  | [] => return none
  | [(tr, u)] => return some (← trait_target ge tr u n own, some (tr, u))
  | _ => throw s!"E0034: multiple applicable methods `{name}`"

/-- What is done to the receiver after its dereferences. -/
inductive Adjust
  | Value
  | Borrow (m : Mut)
  | Slice (m : Mut)

def adjusted (ge : Genv) (env : LocalTypes) (e : Expr) (t : Ty) : Adjust → Infer Expr
  | .Value => match t with
    | .TyRef _ m u => if place_expr ge e then borrow_i ge env m (deref_expr e u) u else return e
    | _ => return e
  | .Borrow m => borrow_i ge env m e t
  | .Slice m => do
    let slice := match t with
      | .TyArray u _ => Ty.TySlice u
      | t => t
    return .mk (← borrow_i ge env m e t).kind (some (.TyRef none m slice))

/-- The receivers to try, in the order of rustc: the expression with its type, what is
done to it, and the type of the receiver. -/
def receivers (steps : List (Expr × Ty)) : List (Expr × Ty × Adjust × Ty) :=
  steps.flatMap (fun (e, t) =>
    [(e, t, .Value, t), (e, t, .Borrow .Shared, .TyRef none .Shared t), (e, t, .Borrow .Mut, .TyRef none .Mut t)]) ++
  match steps.getLast? with
  | some (e, .TyArray u n) =>
    [(e, .TyArray u n, .Slice .Shared, .TyRef none .Shared (.TySlice u)),
     (e, .TyArray u n, .Slice .Mut, .TyRef none .Mut (.TySlice u))]
  | _ => []

def first_method (ge : Genv) (n : SymId) (own : List Ty) : List (Expr × Ty × Adjust × Ty) →
    Infer (Option ((Expr × Ty × Adjust) × Target × Option (TraitId × Ty)))
  | [] => return none
  | (e, t, adjust, r) :: rest => do
    match ← method_for ge n own r with
    | some found => return some ((e, t, adjust), found)
    | none => first_method ge n own rest

/-- `x.into_iter()`, where the type of `x` is one that implements `IntoIterator`: a
reference to a vector, an array or a slice; a vector; an array, which becomes a vector;
an iterator of the library, or a `&mut` to one. `none` for another type. -/
def into_iter_i (ge : Genv) (env : LocalTypes) (x : Expr) : Infer (Option Expr) := do
  let call := fun names (t : Ty) (x : Expr) => (do
    let p ← lift_i (std_path ge names) "cannot find `into_iter`"
    let target ← function_target ge p p [t]
    return some (.mk (target.make [x]) (some target.ret)) : Infer (Option Expr))
  let iterator := fun (t : Ty) => match t with
    | .TyAdt ⟨_, some q⟩ _ => [["slice", "Iter"], ["slice", "IterMut"], ["vec", "IntoIter"]].any (std_path ge · == some q)
    | _ => false
  match ← expr_type x with
  | .TyLib .Vec t => call ["vec", "Vec", "into_iter"] t x
  | .TyArray t _ => call ["vec", "Vec", "into_iter"] t (.mk (.EBuiltin .VecFrom [t] [x]) (some (.TyLib .Vec t)))
  | .TyRef _ m u => match ← current_ty u with
    | .TyLib .Vec t | .TyArray t _ | .TySlice t => do
      call ["slice", if m == .Mut then "iter_mut" else "iter"] t (← coerce_i ge env x (.TyRef none m (.TySlice t)))
    | u => return if m == .Mut && iterator u then some x else none
  | t => return if iterator t then some x else none

/-- `x.n::<own>(args)` -/
def method_i (ge : Genv) (env : LocalTypes) (visit : Expr → Option Ty → Infer Expr) (x : Expr)
    (n : SymId) (own : List Ty) (args : List Expr) (want : Option Ty) : Infer Expr := do
  let t ← expr_type x
  let name := symbol_name ge.symbols n
  let steps ← deref_steps ge x t
  if name == "into_iter" && own.isEmpty && args.isEmpty then
    for (e, u) in steps do
      if let some y := ← into_iter_i ge env e then return y
      -- A type of the crate has a method of its own.
      if let .TyAdt _ _ := u then break
  match ← first_method ge n own (receivers steps) with
  | none => match (steps.getLastD (x, t)).2 with
    | .TyVar _ => throw s!"E0282: type annotations needed to call `{name}`"
    | _ => throw s!"E0599: no method `{name}` found for {show_ty t}"
  | some ((e, u, adjust), target, _) => do
    let receiver ← adjusted ge env e u adjust
    call_i ge env visit target (some receiver) args want

/-- `x.clone()`. It stays an `EMethod`, unless the type has an implementation that is
written, or is a type parameter, of which that is not known. The type of the result
decides how far the receiver is dereferenced. -/
def clone_i (ge : Genv) (env : LocalTypes) (x : Expr) : Infer Expr := do
  let t ← expr_type x
  let steps ← deref_steps ge x t
  let s ← get
  let rec find : List (Expr × Ty) → Option (Expr × Ty)
    | [] => none
    | (e, u) :: rest =>
      let next := find rest
      match u with
      | .TyRef _ .Shared v => if cloneable ge (clone_probe s v) then next else some (e, u)
      | .TyRef _ .Mut _ => next
      | _ => if cloneable ge (clone_probe s u) then some (e, u) else next
  let builtin := fun (u : Ty) => Expr.mk (.EMethod x SYM_CLONE [] [] (some [SYM_CLONE])) (some u)
  if steps.any fun (_, u) => clone_pending (clone_probe s u) then do
    let u ← fresh_ivar .IKGeneral
    solve_or_defer ge (.ObClone t u)
    return builtin u
  match find steps with
  | none => throw s!"E0599: no method `clone` found for {show_ty t}"
  | some (e, u) => match u, clone_trait ge with
    | .TyAdt ⟨_, some q⟩ _, some tr =>
      if written_impl ge ["clone", "Clone"] q || !has_key ge.adt_table q then do
        let target ← trait_target ge tr u SYM_CLONE []
        return .mk (target.make [← borrow_i ge env .Shared e u]) (some u)
      else return builtin u
    | _, _ => return builtin u

/-! ## Paths through a type -/

def begins_with (ge : Genv) (p : PathId) (name : String) : Bool := p.map (symbol_name ge.symbols) == [name]

/-- The type before the last `::` of a path, where its arguments may be left out. -/
def path_type_i (ge : Genv) (m : PathId) (theta : TyContext) (self : Option Ty) (p : PathId) (ts : List Ty) : Infer Ty := do
  if begins_with ge p "Self" then lift_i (type_at ge m theta self .TySelf) "E0433: `Self` is not a type here"
  else match type_arity ge m theta p with
    | some k => norm_i ge m theta self (.TyAdt (source_path p) (if ts.isEmpty then List.replicate k .TyInfer else ts))
    | none => match (p.head?.map (symbol_name ge.symbols)).bind fun s => int_types.lookup s with
      | some i => if p.length == 1 then return .TyInt i else throw s!"E0433: cannot find `{show_path ge p}`"
      | none => throw s!"E0433: cannot find `{show_path ge p}`"

/-- `p::<ts>::n::<own>` -/
def assoc_target (ge : Genv) (m : PathId) (theta : TyContext) (self : Option Ty) (p : PathId) (ts : List Ty) (n : SymId)
    (own : List Ty) : Infer Target := do
  let u ← path_type_i ge m theta self p ts
  let name := symbol_name ge.symbols n
  let inherent := (type_owner ge u).bind fun q => if has_key ge.fn_table (q ++ [n]) then some (q ++ [n]) else none
  let library := (owner_names u).bind fun q => library_function (q ++ [name])
  match inherent, library with
  | some q, _ => function_target ge [n] q own (some u)
  | none, some g => library_target g own (some u)
  | none, none => match ← (traits_with ge n false).filterM (has_impl ge · u) with
    | [tr] => trait_target ge tr u n own
    | [] => throw s!"E0599: no function `{name}` found for {show_ty u}"
    | _ => throw s!"E0034: multiple applicable functions `{name}`"

end RustSource
