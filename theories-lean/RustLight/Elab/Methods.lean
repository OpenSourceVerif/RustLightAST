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

namespace RustLight

/-! ## What is called -/

/-- The call. `receiver` is the first argument of a method. -/
def call_i (ge : Genv) (env : LocalTypes) (visit : Expr → Option Ty → Infer Expr) (target : Target)
    (receiver : Option Expr) (args : List Expr) (want : Option Ty) : Infer Expr := do
  guard_i (!target.kind.unsf || (env.lookup UNSAFE_MARK).isSome) "E0133: call to unsafe function needs an `unsafe` block"
  let first := receiver.toList
  let xs ← arguments_i ge env visit args (target.args.drop first.length) target.ret want
  target.settle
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
  | .TyFn u ts t => .TyFn u (substs_ty theta ts) (subst_ty theta t)
  | .TyCode t => .TyCode (subst_ty theta t)
  | t => t

def substs_ty (theta : TyContext) : List Ty → List Ty
  | [] => []
  | t :: ts => subst_ty theta t :: substs_ty theta ts

end

/-- A function of `Library/Signatures.lean`. -/
def library_target (g : LibFn) (own : List Ty) (owner : Option Ty := none) : Infer Target := do
  let name := "::".intercalate g.path
  -- `p.cast::<U>()` names the second parameter only.
  let missing := if own.isEmpty then g.arity else if g.call == .Cast then g.arity - own.length else 0
  guard_i (missing + own.length == g.arity)
    s!"E0107: `{name}` takes {g.arity} type arguments but {own.length} were supplied"
  let ts := (← (List.range missing).mapM fun _ => fresh_ivar .IKGeneral) ++ own
  let theta := (List.range ts.length).zip ts
  if let some u := owner then
    let own := if g.path.head? == some "int" then ts.head? else library_type g.path.dropLast (ts.take 1)
    if let some t := own then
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
  guard_i (some tr != std_path ge ["iter", "Iterator"]) "a function of `Iterator` by its path is not supported"
  let sig ← lift_i (trait_signature ge tr n)
    s!"E0576: cannot find method `{symbol_name ge.symbols n}` in trait `{show_path ge tr}`"
  let arity := written_arity ge sig.gparams
  guard_i (own.isEmpty || own.length == arity)
    s!"E0107: `{symbol_name ge.symbols n}` takes {arity} type arguments but {own.length} were supplied"
  let ds ← instantiate_i sig.gparams (← if own.isEmpty then pure own else with_impls ge sig.gparams own)
  let scope := { ge with block_functions := [] }
  let bind := fun late => bind_callables ge scope tr.dropLast ds sig.gparams sig.preds late (some u)
  match ← signature_i scope tr.dropLast ds (some u) sig with
  | .TyDynFn args ret => do
    bind false
    return { make := .ETraitCall tr u n (ds.map (·.2)), args, ret, is_value := sig.is_value, settle := bind true }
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
`self: Box<Self>`, `self: Pin<&mut Self>`, .. -/
def self_types (ge : Genv) : Ty → List Ty
  | .TyRef l m t => .TyRef l m t :: self_types ge t
  | .TyBox t => [.TyBox t, t]
  | .TyRc t => [.TyRc t, t]
  | .TyAdt p [t] => .TyAdt p [t] :: if p.resolved_path.isSome && p.resolved_path == std_path ge ["pin", "Pin"]
    then t :: (deref_type t).toList else []
  | t => [t]

/-- The other functions of the library that stand for the function `p`, for other types. -/
def other_versions (ge : Genv) (p : PathId) : List PathId :=
  if (below_std ge.symbols p).isNone then [] else ["__2", "__3", "__4"].filterMap fun s => do
    let q := p.dropLast ++ [← symbol ge.symbols (symbol_name ge.symbols (p.getLastD 0) ++ s)]
    if has_key ge.fn_table q then some q else none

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

/-- The type has an `impl Iterator`. For a range that depends on the type of its ends. -/
def has_iterator (ge : Genv) : Ty → Bool
  | .TyAdt ⟨_, some q⟩ ts =>
    (symbol ge.symbols "next").any (fun n => ge.iterators.contains (q ++ [n])) &&
      (![["ops", "Range"], ["ops", "RangeInclusive"], ["ops", "RangeFrom"]].any (std_path ge · == some q) || ts.all fun t =>
        pending_ty t || (std_path ge ["iter", "Step"]).any fun tr => (select_impl ge tr t).isSome)
  | _ => false

/-- The type is an iterator, or it is a `&mut` or a `Box` of one. -/
def is_iterator (ge : Genv) : Ty → Bool
  | .TyRef _ .Mut u | .TyBox u => is_iterator ge u
  | t => has_iterator ge t

/-- The functions that `Iterator` gives to its types, for a receiver `self` and for
`&mut self`. -/
def iterator_functions : List String × List String :=
  (["chain", "cloned", "cmp", "collect", "copied", "count", "cycle", "enumerate", "eq", "filter", "filter_map",
    "flat_map", "flatten", "fold", "for_each", "fuse", "ge", "gt", "inspect", "is_sorted", "is_sorted_by",
    "is_sorted_by_key", "last", "le", "lt", "map", "map_while", "max", "max_by", "max_by_key", "min", "min_by",
    "min_by_key", "ne", "partial_cmp", "partition", "peekable", "product", "reduce", "rev", "scan", "skip",
    "skip_while", "step_by", "sum", "take", "take_while", "unzip", "zip"],
   ["all", "any", "by_ref", "find", "find_map", "nth", "position", "rposition", "try_fold", "try_for_each"])

/-- A receiver of type `r` has the method from `Iterator` itself. -/
def of_iterator (ge : Genv) (name : String) (r : Ty) : Bool :=
  (is_iterator ge r && iterator_functions.1.contains name) || match r with
  | .TyRef _ .Mut u => is_iterator ge u && iterator_functions.2.contains name
  -- For a `&mut` or a `Box` of an iterator it is that of the iterator.
  | .TyRef _ .Shared u => has_iterator ge u && name == "size_hint"
  | _ => false

/-- The type of the items of an iterator of type `t`, or of a `&mut` of one. -/
def item_type (ge : Genv) (t : Ty) : Infer Ty := do
  let t := match t with
    | .TyRef _ .Mut u => u
    | _ => t
  let n ← lift_i (symbol ge.symbols "next") "cannot find `next`"
  let q ← lift_i (type_owner ge t) "not an iterator"
  let target ← function_target ge [n] (q ++ [n]) []
  let _ ← try_unify (target.args.headD t) (.TyRef none .Mut t)
  match ← current_ty target.ret with
  | .TyAdt _ [u] => return u
  | _ => throw "not an iterator"

/-- The function that `Iterator` gives to `&mut u`, for an iterator `u`: that of `iter::ByMut`,
which the receiver becomes. -/
def of_reference (ge : Genv) (n : SymId) (own : List Ty) (u : Ty) : Infer (Option Target) := do
  let p ← lift_i (std_path ge ["iter", "by_mut"]) "cannot find `by_mut`"
  let wrap ← function_target ge p p [u, ← item_type ge u]
  let q ← lift_i (type_owner ge wrap.ret) "not an iterator"
  let versions := if has_key ge.fn_table (q ++ [n]) then (q ++ [n]) :: other_versions ge (q ++ [n]) else []
  let target ← first_fitting wrap.ret (versions.map (function_target ge [n] · own))
  return target.map fun t =>
    let make := fun
      | x :: xs => t.make (.mk (wrap.make [x]) (some wrap.ret) :: xs)
      | [] => t.make []
    { t with make, args := wrap.args ++ t.args.drop 1 }

/-- The method for a receiver of exactly the type `r`, and the trait it is of. -/
def method_for (ge : Genv) (n : SymId) (own : List Ty) (r : Ty) : Infer (Option (Target × Option (TraitId × Ty))) := do
  let name := symbol_name ge.symbols n
  let functions := fun (u : Ty) (of_trait : Bool) => (type_owner ge u).toList.flatMap fun q =>
    match ge.fn_table.lookup (q ++ [n]) with
    | some f => if has_receiver ge f.sig && ge.iterators.contains (q ++ [n]) == of_trait then
        ((q ++ [n]) :: other_versions ge (q ++ [n])).map (function_target ge [n] · own none r) else []
    | none => []
  let inherent := (self_types ge r).flatMap fun u =>
    let library := (owner_function u name).toList.filterMap fun g =>
      if g.method then some (library_target g own) else none
    functions u false ++ library
  if let some t := ← first_fitting r inherent then return some (t, none)
  let of_iterator_impl ← first_fitting r ((self_types ge r).flatMap fun u => if has_iterator ge u then functions u true else [])
  if let .TyRef _ .Mut u := r then
    if has_iterator ge u && iterator_functions.1.contains name then
      if let some t := ← of_reference ge n own u then return some (t, none)
  guard_i (of_iterator_impl.isSome || !of_iterator ge name r) s!"the method `{name}` of `Iterator` is not supported"
  let mut found := []
  for u in self_types ge r do
    for tr in traits_with ge n true do
      let s ← get
      -- `clone_from` is there for every type with a `Clone`, also if the compiler gives it.
      let known : Bool := match u with
        | .TyVar v => kind_of s v == some .IKInt
        | _ => true
      let cloned := some tr == clone_trait ge && name == "clone_from" && known &&
        (cloneable ge (clone_probe s u) || !ground_type (clone_probe s u))
      if cloned || (← has_impl ge tr u) then
        let sig ← lift_i (trait_signature ge tr n) "a trait with type parameters is not supported"
        let first := sig.args.head?.bind fun (_, t) => type_at ge tr.dropLast [] (some u) t
        if ← (match first with
            | some t => try_unify t r
            | none => pure false) then found := found ++ [(tr, u)]
        else set s
      else set s
  match of_iterator_impl, found with
  | none, [] => return none
  | some t, [] => return some (t, none)
  | none, [(tr, u)] => return some (← trait_target ge tr u n own, some (tr, u))
  | _, _ => throw s!"E0034: multiple applicable methods `{name}`"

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
an iterator. `none` for another type. -/
def into_iter_i (ge : Genv) (env : LocalTypes) (x : Expr) : Infer (Option Expr) := do
  let call := fun names (t : Ty) (x : Expr) => (do
    let p ← lift_i (std_path ge names) "cannot find `into_iter`"
    let target ← function_target ge p p [t]
    return some (.mk (target.make [x]) (some target.ret)) : Infer (Option Expr))
  match ← expr_type x with
  | .TyLib .Vec t => call ["vec", "Vec", "into_iter"] t x
  | .TyArray t _ => call ["vec", "Vec", "into_iter"] t (.mk (.EBuiltin .VecFrom [t] [x]) (some (.TyLib .Vec t)))
  | .TyRef _ m u => match ← current_ty u with
    | .TyLib .Vec t | .TyArray t _ | .TySlice t => do
      call ["slice", if m == .Mut then "iter_mut" else "iter"] t (← coerce_i ge env x (.TyRef none m (.TySlice t)))
    | u => return if is_iterator ge (.TyRef none m u) then some x else none
  | t => return if is_iterator ge t then some x else none

/-! ## Ranges -/

/-- The struct in `std::ops` that a range is, with its fields. -/
def range_struct (lo hi : Option Expr) (k : RangeK) : String × List (String × Expr) :=
  let start := (lo.map (("start", ·))).toList
  match lo.isSome, hi, k with
  | true, none, _ => ("RangeFrom", start)
  | false, none, _ => ("RangeFull", [])
  | true, some b, .HalfOpen => ("Range", start ++ [("end", b)])
  | true, some b, .Closed => ("RangeInclusive", start ++ [("end", b), ("exhausted", .mk (.ELit (.LBool false)) none)])
  | false, some b, .HalfOpen => ("RangeTo", [("end", b)])
  | false, some b, .Closed => ("RangeToInclusive", [("end", b)])

/-- The type of a value that is a range: which one, and whether it has a start and an end. -/
def range_type (ge : Genv) : Ty → Option (RangeK × Bool × Bool)
  | .TyAdt ⟨_, some q⟩ _ => ([("Range", .HalfOpen, true, true), ("RangeInclusive", .Closed, true, true),
      ("RangeFrom", .HalfOpen, true, false), ("RangeTo", .HalfOpen, false, true),
      ("RangeToInclusive", .Closed, false, true), ("RangeFull", .HalfOpen, false, false)].find? fun (name, _) =>
    std_path ge ["ops", name] == some q).map (·.2)
  | _ => none

/-- The range is one of `usize`, or else there is this error. -/
def range_of_usize (t : Ty) (why : String) : Infer Unit := do
  if let .TyAdt _ [u] := t then guard_i (← try_unify u (.TyInt .Usize)) why

/-- `get` and the like have another function for a range, which is the first argument. -/
def range_version (ge : Genv) (visit : Expr → Option Ty → Infer Expr) (name : String) (owner : Ty)
    (args : List Expr) (target : Target) : Infer Target := do
  let owner := match owner with
    | .TyRef _ _ t => t
    | t => t
  match owner, args with
  | .TySlice _, e :: _ | .TyArray _ _, e :: _ | .TyLib .Vec _, e :: _ => do
    let names := if owner matches .TyLib .Vec _ then ["drain", "extract_if", "extend_from_within"] else ["get", "get_mut", "get_unchecked", "get_unchecked_mut", "copy_within"]
    if !names.contains name then return target
    -- The argument is typed only for its type here, and again for the call.
    let s ← get
    let t ← expr_type (← visit e none)
    if (range_type ge t).isNone then do
      set s
      return target
    range_of_usize t s!"E0277: a slice cannot be indexed by {show_ty t}"
    set s
    let target ← if ["copy_within", "drain", "extract_if", "extend_from_within"].contains name then pure target else do
      let p ← lift_i (std_path ge ["slice", name ++ "_range"]) "cannot find the function for a range"
      let g ← function_target ge p p []
      if let (some a, some b) := (g.args.head?, target.args.head?) then let _ ← try_unify a b
      pure g
    let want := match t with
      | .TyAdt p [_] => Ty.TyAdt p [.TyInt .Usize]
      | t => t
    if let some a := target.args[1]? then let _ ← try_unify a want
    return target
  | _, _ => return target

/-- `v.extend(x)` for a vector of `t`s, after `x` is typed: the items of `x` are `t`s, or
references to them if the function for these is the one to call. -/
def extend_items (ge : Genv) (env : LocalTypes) (t : Ty) (call : Expr) : Infer Expr := do
  let .mk (.ECall (.mk (.EPath ⟨_, some p⟩ us) _) _ [v, x]) r := call | return call
  let some y ← into_iter_i ge env x | throw "E0277: the argument of `extend` is not an iterator"
  let item ← item_type ge (← expr_type y)
  if ← try_unify item t then return call
  match item, other_versions ge p with
  | .TyRef _ .Shared u, q :: _ => do
    guard_i (← try_unify u t) s!"E0271: expected an iterator over {show_ty t}"
    return .mk ((← function_target ge q q us).make [v, x]) r
  | _, _ => throw s!"E0271: expected an iterator over {show_ty t}"

/-- `x.n::<own>(args)` -/
def method_i (ge : Genv) (env : LocalTypes) (visit : Expr → Option Ty → Infer Expr) (x : Expr)
    (n : SymId) (own : List Ty) (args : List Expr) (want : Option Ty) : Infer Expr := do
  let t ← expr_type x
  let name := symbol_name ge.symbols n
  let steps ← deref_steps ge x t
  if name == "into_iter" && own.isEmpty && args.isEmpty then
    for (e, u) in steps do
      -- A type of the crate may have a method of its own.
      if let .TyAdt ⟨_, some q⟩ _ := u then
        if has_key ge.fn_table (q ++ [n]) then break
      if let some y := ← into_iter_i ge env e then return y
      if let .TyAdt _ _ := u then break
  -- `collect` has the type of its result as an argument.
  let collects := name == "collect" && steps.any (has_iterator ge ·.2)
  let (own, result) := if collects then ([], own.head?) else (own, none)
  match ← first_method ge n own (receivers steps) with
  | none => match (steps.getLastD (x, t)).2 with
    | .TyVar _ => throw s!"E0282: type annotations needed to call `{name}`"
    | _ => throw s!"E0599: no method `{name}` found for {show_ty t}"
  | some ((e, u, adjust), target, _) => do
    let receiver ← adjusted ge env e u adjust
    let target ← range_version ge visit name u args target
    let call := fun target => call_i ge env visit target (some receiver) args want
    let u := match u with
      | .TyRef _ .Mut v => if has_iterator ge v then v else u
      | _ => u
    if collects && has_iterator ge u then
      let out ← match result, want with
        | some t, _ => pure t
        | none, some (.TyLib .Vec t) => pure (.TyLib .Vec t)
        | none, _ => fresh_ivar .IKGeneral
      solve_or_defer ge (.ObCollect (← item_type ge u) out)
      call { target with ret := out }
    else do
      if ["sum", "product"].contains name && has_iterator ge u then
        solve_or_defer ge (.ObSum (← item_type ge u) target.ret)
      let r ← call target
      match u with
      | .TyLib .Vec t => if name == "extend" then extend_items ge env t r else return r
      | _ => return r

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
  if p.isEmpty then lift_i ts.head? "a path without a type"
  else if begins_with ge p "Self" then lift_i (type_at ge m theta self .TySelf) "E0433: `Self` is not a type here"
  else match type_arity ge m theta p with
    | some k =>
      if ts.isEmpty then norm_i ge m theta self (.TyAdt (source_path p) (List.replicate k .TyInfer))
      else
        -- The arguments are types already, and have names here.
        let names := ts.zipIdx.map fun (_, i) => ge.symbols.size + 1 + i
        let t := Ty.TyAdt (source_path p) (names.map fun v => .TyAdt (source_path [v]) [])
        let theta := names.zip ts ++ theta
        lift_i (type_at ge m theta self t) (type_error ge m theta t)
    | none => match (p.head?.map (symbol_name ge.symbols)).bind fun s => int_types.lookup s with
      | some i => if p.length == 1 then return .TyInt i else throw s!"E0433: cannot find `{show_path ge p}`"
      | none => if begins_with ge p "char" then return .TyChar else throw s!"E0433: cannot find `{show_path ge p}`"

/-- The function `p` of the library, written as `path`, or the version of it that takes a first
argument of the type that `first` gives, if it has other versions. -/
def version_target (ge : Genv) (path p : PathId) (own : List Ty) (first : Infer Ty) : Infer (Option Target) := do
  let others := other_versions ge p
  if others.isEmpty then return none
  first_fitting (← first) ((p :: others).map (function_target ge path · own))

/-- `p::<ts>::n::<own>`, whose result may have to be of type `want` -/
def assoc_target (ge : Genv) (m : PathId) (theta : TyContext) (self : Option Ty) (p : PathId) (ts : List Ty) (n : SymId)
    (own : List Ty) (want : Option Ty := none) : Infer Target := do
  let u ← path_type_i ge m theta self p ts
  let name := symbol_name ge.symbols n
  let inherent := (type_owner ge u).bind fun q => if has_key ge.fn_table (q ++ [n]) then some (q ++ [n]) else none
  let library := owner_function u name
  match inherent, library with
  | some q, _ => function_target ge (p ++ [n]) q own (some u) none want
  | none, some g => library_target g own (some u)
  | none, none => match ← (traits_with ge n false).filterM (has_impl ge · u) with
    | [tr] => trait_target ge tr u n own
    | [] => throw s!"E0599: no function `{name}` found for {show_ty u}"
    | _ => throw s!"E0034: multiple applicable functions `{name}`"

end RustLight
