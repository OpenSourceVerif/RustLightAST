import RustLight.Elab.Instances

/-!
# Coercions

Isabelle does not have this file. What rustc converts without a word is written
into the tree, so that the evaluator has no rules of its own for it: the implicit
reborrow of a `&mut`, `&mut T` as `&T`, a reference as a raw pointer, the
dereferences of `&Box<T>` as `&T`, an array as a slice.
-/

namespace RustLight

/-! ## Written types with holes -/

mutual

/-- The type with a variable for every `_` in it, numbered from `next` on. -/
def number_holes (next : Nat) : Ty → Ty × Nat
  | .TyInfer => (.TyVar next, next + 1)
  | .TyRef l m t => let (u, n) := number_holes next t; (.TyRef l m u, n)
  | .TyPtr m t => let (u, n) := number_holes next t; (.TyPtr m u, n)
  | .TyBox t => let (u, n) := number_holes next t; (.TyBox u, n)
  | .TyRc t => let (u, n) := number_holes next t; (.TyRc u, n)
  | .TyContainer p k t => let (u, n) := number_holes next t; (.TyContainer p k u, n)
  | .TySlice t => let (u, n) := number_holes next t; (.TySlice u, n)
  | .TyPhantom t => let (u, n) := number_holes next t; (.TyPhantom u, n)
  | .TyLib k t => let (u, n) := number_holes next t; (.TyLib k u, n)
  | .TyDynFn ts t =>
    let (us, n) := numbers_holes next ts
    let (u, n) := number_holes n t
    (.TyDynFn us u, n)
  | .TyFn unsf ts t =>
    let (us, n) := numbers_holes next ts
    let (u, n) := number_holes n t
    (.TyFn unsf us u, n)
  | .TyArray t k => let (u, n) := number_holes next t; (.TyArray u k, n)
  | .TyArrayOf t k => let (u, n) := number_holes next t; (.TyArrayOf u k, n)
  | .TyTuple ts => let (us, n) := numbers_holes next ts; (.TyTuple us, n)
  | .TyAdt p ts => let (us, n) := numbers_holes next ts; (.TyAdt p us, n)
  | t => (t, next)

def numbers_holes (next : Nat) : List Ty → List Ty × Nat
  | [] => ([], next)
  | t :: ts =>
    let (u, n) := number_holes next t
    let (us, k) := numbers_holes n ts
    (u :: us, k)

end

mutual

/-- The paths in a written type, with the number of their type arguments. -/
def type_paths : Ty → List (PathId × Nat)
  | .TyRef _ _ t | .TyPtr _ t | .TyBox t | .TyRc t | .TySlice t | .TyArray t _ => type_paths t
  | .TyArrayOf t n => type_paths t ++ match n with
    | .TyCalc (.Of _) ts => types_paths ts
    | _ => []
  | .TyContainer p _ t => (p, 1) :: type_paths t
  | .TyTuple ts => types_paths ts
  | .TyDynFn ts t | .TyFn _ ts t => types_paths ts ++ type_paths t
  | .TyAdt p ts => (p.written_path, (ts.filter fun t => match t with
      | .TyLifetime _ => false
      | _ => true).length) :: types_paths ts
  | _ => []

def types_paths : List Ty → List (PathId × Nat)
  | [] => []
  | t :: ts => type_paths t ++ types_paths ts

end

/-- The number of type parameters of the type that a path means. -/
def type_arity (ge : Genv) (m : PathId) (theta : TyContext) (p : PathId) : Option Nat :=
  if (match p with
      | [n] => (theta.lookup n).isSome
      | _ => false) then some 0
  else
    let of_table := fun q => match ge.alias_params.lookup q with
      | some gs => some (formal_ids gs).length
      | none => (ge.adt_table.lookup q).map fun i => (formal_ids (adt_formals i)).length
    match lookup_path ge (type_namespace ge) m p with
    | some q => of_table q
    | none => do
      let names ← std_item ge m p
      if (library_type names []).isSome then some 0
      else if (library_type names [.TyUnit]).isSome then some 1
      else of_table (← std_path ge names)

def MIXED_ARGUMENTS : String := "E0747: a type is the argument for a constant, or a constant for a type"

/-- Why a written type is not supported. -/
def type_error (ge : Genv) (m : PathId) (theta : TyContext) (t : Ty) : String :=
  let wrong := (type_paths t).findSome? fun (p, n) =>
    if path_names ge.symbols p == ["impl"] then some "`impl` is only supported as the type of a parameter"
    else match type_arity ge m theta p with
    | none => some s!"E0425: cannot find type `{show_path ge p}` in this scope"
    | some k => if n == k then none
        else if (std_item ge m p).any (·.head? == some "iter") then some s!"the type `{show_path ge p}` is not supported in a program"
        else some s!"E0107: `{show_path ge p}` takes {k} type arguments but {n} were supplied"
  let numbered := (type_paths t).any fun (p, _) =>
    (((lookup_item ge ge.adt_table m p).bind (List.lookup · ge.adt_table)).map adt_formals).any (·.any (· matches .GPConst _))
  (wrong.orElse fun _ => length_error ge m (theta.map (·.1)) t).getD (if numbered then MIXED_ARGUMENTS else s!"the type {show_ty t} is not supported")

/-- A written type. A `_` in it is a type to be found. -/
def norm_i (ge : Genv) (m : PathId) (theta : TyContext) (self : Option Ty) (t : Ty) : Infer Ty := do
  let first := ge.symbols.size + 1
  let (u, n) := number_holes first t
  let holes ← (List.range (n - first)).mapM fun i => return (first + i, ← fresh_ivar .IKGeneral)
  lift_i (type_at ge m (theta ++ holes) self u) (type_error ge m theta t)

/-! ## Lifetimes that are left out -/

mutual

/-- The lifetimes that a written type mentions, `none` for one that is left out. Those
in a type `dyn Fn(..)` or `fn(..)` are its own. -/
def type_lifetimes (ge : Genv) (m : PathId) : Ty → List (Option Lt)
  | .TyRef l _ t => l :: type_lifetimes ge m t
  | .TyPtr _ t | .TyBox t | .TyRc t | .TySlice t | .TyArray t _ | .TyArrayOf t _ | .TyContainer _ _ t => type_lifetimes ge m t
  | .TyTuple ts => types_lifetimes ge m ts
  | .TyAdt p ts =>
    let written := ts.filterMap fun t => match t with
      | .TyLifetime l => some (some l)
      | _ => none
    let formals := ((lookup_item ge (type_namespace ge) m p.written_path).bind fun q =>
      (ge.adt_table.lookup q).map adt_formals).getD []
    let count := (formals.filter fun g => match g with
      | .GPLifetime _ => true
      | _ => false).length
    (if written.isEmpty then List.replicate count none else written) ++ types_lifetimes ge m ts
  | _ => []

def types_lifetimes (ge : Genv) (m : PathId) : List Ty → List (Option Lt)
  | [] => []
  | t :: ts => type_lifetimes ge m t ++ types_lifetimes ge m ts

end

def lifetime_missing (l : Option Lt) : Bool := l == none || l == some .LtAnon

/-- The result has a lifetime that is left out, and the parameters do not tell which it
is: there is no `&self`, and not exactly one lifetime. -/
def elision_fails (ge : Genv) (m : PathId) (sig : FnSig) : Bool :=
  let ref_self := match sig.args.head? with
    | some (_, .TyRef _ _ .TySelf) => true
    | _ => false
  let given := types_lifetimes ge m (sig.args.map (·.2))
  let number := (given.filter lifetime_missing).length + (given.filter (!lifetime_missing ·)).eraseDups.length
  !ref_self && number != 1 && (type_lifetimes ge m (sig.ret.getD .TyUnit)).any lifetime_missing

/-! ## Types that are known so far -/

def expr_type (e : Expr) : Infer Ty := do current_ty (← lift_i (typeof_expr e) "an expression without a type")

def try_unify (a b : Ty) : Infer Bool := do
  let s ← get
  match unify_ty_fuel (ty_size a + ty_size b + subst_size s + 1) a b s with
  | some s' => do
    set s'
    return true
  | none => return false

def mismatch {α} (actual expected : Ty) : Infer α := do
  throw s!"E0308: mismatched types: {show_ty (← current_ty expected)} expected, {show_ty (← current_ty actual)} found"

def require_fit (ok : Bool) (actual expected : Ty) : Infer Unit := if ok then pure () else mismatch actual expected

/-! ## Functions -/

/-- A function for given type arguments: the call as an expression, the types of the
parameters and of the result. `value`: the function itself, if it can be a value.
`is_value`: it is an associated constant, and `make []` its value. `kind`: how it is called; `unsafe` is an `unsafe fn` of the crate or written in the library. `settle` is
for when the types of the arguments are known. -/
structure Target where
  make : List Expr → EKind
  args : List Ty
  ret : Ty
  value : Option Expr := none
  is_value : Bool := false
  kind : FnKind := {}
  settle : Infer Unit := pure ()

def signature_i (ge : Genv) (m : PathId) (theta : TyContext) (self : Option Ty) (sig : FnSig) : Infer Ty :=
  let types := sig.args.map (·.2) ++ sig.ret.toList
  let wrong := types.find? fun t => (type_at ge m theta self t).isNone
  lift_i (signature_at ge m theta self sig) ((wrong.map (type_error ge m theta)).getD "the signature is not supported")

/-- Functions with another calling convention do not implement `Fn`. -/
def rust_calls (ge : Genv) (t : Ty) : Infer Unit :=
  let abi := callable_abi ge t
  guard_i (abi == .Rust) s!"E0277: `Fn` is not implemented for a function with the calling convention `{abi_name abi}`"

/-- The callable type `t`, or the function pointer `t`, is one with the signature of `u`. A
type that is not known is some callable, of which only this is known. -/
def bind_callable (ge : Genv) (t u : Ty) : Infer Unit := do
  let t ← current_ty t
  rust_calls ge t
  match t, u with
  | .TyFn k ts r, _ => do
    guard_i (!k.unsf) "E0277: an `unsafe` function pointer does not implement `Fn`"
    unify_ty (.TyDynFn ts r) u
  | .TyDynFn (.TyCode _ :: ts) r, _ | .TyDynFn ts r, _ => unify_ty (.TyDynFn ts r) u
  | .TyVar v, .TyDynFn ts r => do
    let some_callable := callable_type (← fresh_ivar .IKGeneral) (callable_args ts) r
    guard_i (← try_unify (.TyVar v) some_callable) s!"E0277: expected a closure of the type {show_ty u}, found a number"
  | t, _ => do guard_i (← try_unify t u) s!"E0277: expected a closure of the type {show_ty u}, found {show_ty t}"

/-- The type of a value that can be called without a dereference: how it is called, and its
signature. A closure is taken for one that has `Fn`, the borrow checker sees to the rest. -/
def callable_of (ge : Genv) : Ty → Option (Option Mut × List Ty × Ty)
  | .TyDynFn ts t =>
    if callable_abi ge (.TyDynFn ts t) == .Rust then some (callable_mode ts, callable_args ts, t) else none
  | .TyFn ⟨false, .Rust⟩ ts t => some (some .Shared, ts, t)
  | t => match ge.callables.lookup t with
    | some (name, .TyDynFn ts u) => some (trait_mode name, ts, u)
    | _ => none

/-- The type can be called: what is called, and its parameters and its result. -/
def callable_ty (ge : Genv) : Ty → Option (List Ty × Ty)
  | .TyDynFn ts t | .TyFn _ ts t => some (callable_args ts, t)
  | .TyRef _ _ t | .TyRc t | .TyBox t => callable_ty ge t
  | t => match ge.callables.lookup t with
    | some (_, .TyDynFn ts u) => some (ts, u)
    | _ => none

/-- The value of type `t` is called by value: a `FnOnce`, also in a box. -/
def called_once (ge : Genv) : Ty → Bool
  | .TyBox t => called_once ge t
  | t => (callable_of ge t).any (·.1.isNone)

/-- A `dyn FnMut`, also behind pointers. -/
def called_mut : Ty → Bool
  | .TyRef _ _ t | .TyBox t => called_mut t
  | .TyDynFn (.TyCalls (some .Mut) :: _) _ => true
  | _ => false

/-- `{ let mut f = x; move |a, ..| f(a, ..) }`: a value `x` of type `a` that is called through
a `Box` or a reference, as a callable of its own. -/
def callable_value (ge : Genv) (x : Expr) (a : Ty) (ts : List Ty) (t : Ty) : Expr :=
  -- The captures of the closure get the numbers after that of `f`.
  let f := Name.Gen (ts.length + 10)
  let g := Expr.mk (.EVar f) (some a)
  let g := if called_once ge a then .mk (.EIdentity [] [a] g) (some a) else g
  let params := ts.zipIdx.map fun (u, i) => (Name.Gen (i + 10), u)
  let body := Expr.mk (.ECall g [] (params.map fun (y, u) => .mk (.EVar y) (some u))) (some t)
  let u := some (callable_type (.TyTuple [a]) ts t)
  .mk (.EBlock (.mk [.SLet (.PVar .Mut f) none (some x)]
    (some (.mk (.EClosure true (params.map fun (y, u) => (.PVar .Shared y, some u)) (some t) body) u)))) u

/-- A type argument with a bound like `Fn(A) -> B` is a `dyn Fn(A) -> B` here, a function
pointer, or a type parameter with such a bound. If there are some, the arguments decide first
(`callable_vars`): `late` says that they are known. `scope` is where the bounds are written. -/
def bind_callables (ge scope : Genv) (m : PathId) (theta : TyContext) (gs : List Gparam) (ws : List Wpred)
    (late : Bool) (self : Option Ty := none) : Infer Unit := do
  if late || ge.callables.isEmpty then
    (callables_assumed scope m theta self gs ws).forM fun (t, name, u) => do
      let t ← current_ty t
      match ge.callables.lookup t with
      | some (_, v) => do
        guard_i ((callable_of ge t).any (mode_serves ·.1 (trait_mode name))) s!"E0277: the type {show_ty t} does not implement `{name}`"
        unify_ty v u
      | none => bind_callable ge t u
  else
    (callables_assumed scope m theta self gs ws).forM fun (t, _, _) => do
      if let .TyVar v := ← current_ty t then modify fun s => { s with callable_vars := v :: s.callable_vars }

/-- The type arguments `us` with types to be found for the parameters of `gs` that stand for
an `impl`, which no program can write. -/
def with_impls (ge : Genv) (gs : List Gparam) (us : List Ty) : Infer (List Ty) := do
  return us ++ (← ((formal_ids gs).filter (names_impl ge.symbols)).mapM fun _ => fresh_ivar .IKGeneral)

/-- The number of type arguments that a program can write for the parameters. -/
def written_arity (ge : Genv) (gs : List Gparam) : Nat :=
  ((formal_ids gs).filter (!names_impl ge.symbols ·)).length

/-- A type argument of `t` that is a function pointer in the type that is wanted is one
here: its bound alone would make it a callable type of its own. -/
def prefer_pointers : Ty → Ty → Infer Unit
  | .TyRef _ _ t, .TyRef _ _ u | .TyBox t, .TyBox u | .TyRc t, .TyRc u => prefer_pointers t u
  | .TyAdt p us, .TyAdt q vs => do
    if p.resolved_path == q.resolved_path then
      for (u, v) in us.zip vs do
        if (← current_ty v) matches .TyFn _ _ _ then let _ ← try_unify u v
  | _, _ => return

/-- The function `p` of the crate or of the library. `own` are the type arguments that
are written for the function itself, `owner` is the type it is looked up in, `receiver`
the type that its first argument may have to be, `want` that of its result. -/
def function_target (ge : Genv) (path : PathId) (p : PathId) (own : List Ty) (owner : Option Ty := none)
    (receiver : Option Ty := none) (want : Option Ty := none) : Infer Target := do
  let (scope, m, f) ← lift_i (function_context ge p) "unresolved function"
  let impl := ge.fn_impls.lookup p
  let outer := (impl.map fun (gs, _) => (formal_ids gs).length).getD 0
  let total := written_arity ge f.sig.gparams
  guard_i (own.isEmpty || own.length == total || outer + own.length == total)
    s!"E0107: `{show_path ge path}` takes {total - outer} type arguments but {own.length} were supplied"
  let us ← if own.length == total then pure own
    else do pure ((← (List.range (total - own.length)).mapM fun _ => fresh_ivar .IKGeneral) ++ own)
  let us ← with_impls ge f.sig.gparams us
  let theta ← lift_i (type_args f.sig.gparams us) MIXED_ARGUMENTS
  let bind := bind_callables ge scope m theta f.sig.gparams f.sig.preds
  if let (some (_, t), some u) := (impl, owner) then
    let t ← lift_i (type_at scope m theta none t) "the type of an implementation is not supported"
    guard_i (← try_unify t u) s!"E0599: no function `{show_path ge path}` for {show_ty u}"
  match ← signature_i scope m theta none f.sig with
  | .TyDynFn args ret => do
    for (t, hint) in (args.head?.toList.zip receiver.toList) ++ want.toList.map (ret, ·) do prefer_pointers t hint
    bind false
    let g := Expr.mk (.EPath ⟨path, some p⟩ us) (some (callable_type (.TyAdt ⟨p, some p⟩ us) args ret))
    return { make := .ECall g [], args, ret, value := some g, is_value := f.sig.is_value, kind := ⟨f.sig.is_unsafe, f.sig.abi⟩, settle := bind true }
  | _ => throw "not a function"

/-! ## Dereference -/

/-- `*e`, of type `t` -/
def deref_expr (e : Expr) (t : Ty) : Expr := .mk (.EUnOp .OpDeref e) (some t)

/-- What the compiler dereferences by itself: everything but a raw pointer. -/
def autoderef : Ty → Option Ty
  | .TyPtr _ _ => none
  | t => deref_type t

/-- The function of `impl Deref` or `impl DerefMut` for the type. A `Pin` has one for every
kind of pointer, and gives what it points to for writing only if that is `Unpin`. -/
def deref_function (ge : Genv) (name : String) : Ty → Option PathId
  | .TyAdt ⟨_, some q⟩ ts => do
    if std_path ge ["pin", "Pin"] == some q then
      let version ← match name, ts with
        | "deref", [.TyRef _ .Shared _] => some "deref"
        | "deref", [.TyRef _ .Mut _] => some "deref__2"
        | "deref", [.TyBox _] => some "deref__3"
        | "deref", [.TyRc _] => some "deref__4"
        | "deref_mut", [.TyRef _ .Mut t] => if is_unpin ge t then some "deref_mut" else none
        | "deref_mut", [.TyBox t] => if is_unpin ge t then some "deref_mut__2" else none
        | _, _ => none
      return q ++ [← symbol ge.symbols version]
    let p := q ++ [← symbol ge.symbols name]
    if ge.deref_impls.contains p then some p else none
  | _ => none

/-- `*Deref::deref(&e)` or `*DerefMut::deref_mut(&mut e)` for an `e` of type `t`. The path
of the function is left empty where it is written, since the call is not in the source. -/
def call_deref (ge : Genv) (m : Mut) (p : PathId) (e : Expr) (t : Ty) : Infer (Expr × Ty) := do
  let target ← function_target ge [] p [] (some t)
  let .TyRef _ _ u := target.ret | throw "`deref` does not give a reference"
  let u ← current_ty u
  let x := Expr.mk (.EBorrow m e) (some (.TyRef none m t))
  return (deref_expr (.mk (target.make [x]) (some target.ret)) u, u)

/-- `*e`, where the compiler goes by itself, with its type. -/
def deref_step (ge : Genv) (e : Expr) (t : Ty) : Infer (Option (Expr × Ty)) := do
  match autoderef t with
  | some u => do
    let u ← current_ty u
    return some (deref_expr e u, u)
  | none => match deref_function ge "deref" t with
    | some p => some <$> call_deref ge .Shared p e t
    | none => return none

def deref_steps_fuel (ge : Genv) : Nat → Expr → Ty → Infer (List (Expr × Ty))
  | 0, _, _ => throw "E0055: the type can be dereferenced too often"
  | k + 1, e, t => do
    match ← deref_step ge e t with
    | none => return [(e, t)]
    | some (e', u) => return (e, t) :: (← deref_steps_fuel ge k e' u)

/-- `e`, `*e`, `**e`, .. with their types, as far as the compiler goes by itself, which in
rustc is 128 times at most. -/
def deref_steps (ge : Genv) (e : Expr) (t : Ty) : Infer (List (Expr × Ty)) := deref_steps_fuel ge 128 e t

/-- The place for writing: every `*Deref::deref(&x)` in it becomes
`*DerefMut::deref_mut(&mut x)`. The fuel is the size of the expression. -/
def mutable_place (ge : Genv) (use : WriteUse) (env : LocalTypes) : Nat → Expr → Infer Expr
  | 0, e => return e
  | k + 1, e => do
    let inner := fun x => (do
      match ← expr_type x with
      | .TyRef _ .Shared _ | .TyPtr _ _ => return x
      | _ => mutable_place ge use env k x : Infer Expr)
    match e with
    | .mk (.EField x f) t => return .mk (.EField (← inner x) f) t
    | .mk (.EIndex x i) t => return .mk (.EIndex (← inner x) i) t
    | .mk (.EUnOp .OpDeref (.mk (.ECall (.mk (.EPath ⟨[], _⟩ _) _) _ [.mk (.EBorrow .Shared x) _]) _)) _ => do
      let t ← expr_type x
      let some p := deref_function ge "deref_mut" t
        | throw s!"{if use == .Borrow then "E0596" else "E0594"}: {show_ty t} does not implement `DerefMut`"
      let x ← inner x
      defer_write .Borrow env x
      return (← call_deref ge .Mut p x t).1
    | .mk (.EUnOp .OpDeref x) t => return .mk (.EUnOp .OpDeref (← inner x)) t
    | _ => return e

/-- An expression that is matched against the patterns: with `ref mut` it is a place for
writing. -/
def scrutinee_i (ge : Genv) (env : LocalTypes) (ps : List Pat) (x : Expr) : Infer Expr :=
  if scrutinee_mut ps == .Mut then mutable_place ge .Borrow env (expr_size x) x else pure x

/-- `&e` or `&mut e` for an `e` of type `t` -/
def borrow_i (ge : Genv) (env : LocalTypes) (m : Mut) (e : Expr) (t : Ty) : Infer Expr := do
  let e ← if m == .Mut then mutable_place ge .Borrow env (expr_size e) e else pure e
  if m == .Mut then defer_write .Borrow env e
  return .mk (.EBorrow m e) (some (.TyRef none m t))

/-- The expression that a field or an element is found in: `stop` tells its type. The
dereferences of types of the library and of the crate on the way there are written out,
those of references, `Box` and `Rc` are not. -/
def expose (ge : Genv) (stop : Ty → Bool) (e : Expr) : Infer Expr := do
  let steps ← deref_steps ge e (← expr_type e)
  let steps := match steps.findIdx? fun (_, t) => stop t with
    | some i => steps.take (i + 1)
    | none => steps
  let through := (steps.zip (steps.drop 1)).filterMap fun ((_, t), next) => match t with
    | .TyLib _ _ | .TyAdt _ _ => some next.1
    | _ => none
  return through.getLastD e

/-! ## Coercion -/

/-- A reference of type `&from u` where one of type `&to v` is expected. -/
def coerce_ref (ge : Genv) (env : LocalTypes) (x : Expr) (source : Mut) (target : Mut) (v : Ty) : Infer Expr := do
  let a ← expr_type x
  let wanted := Ty.TyRef none target v
  require_fit (source == .Mut || target == .Shared) a wanted
  let steps := (← deref_steps ge x a).drop 1
  let rec find : Nat → List (Expr × Ty) → Infer Expr
    | _, [] => mismatch a wanted
    | i, (e, t) :: rest => do
      if ← try_unify t v then
        if i == 0 && source == target && !place_expr ge x then return x
        else borrow_i ge env target e t
      else match t, ← current_ty v with
      | .TyArray u _, .TySlice w =>
        if ← try_unify u w then
          let slice := some (Ty.TyRef none target (.TySlice u))
          match i, x.kind with
          | 0, .EBorrow m inner => return .mk (.EBorrow target (if m == target then inner else e)) slice
          | _, _ => return .mk (← borrow_i ge env target e t).kind slice
        else find (i + 1) rest
      | .TyLib .Cell (.TyArray u _), .TyLib .Cell (.TySlice w) =>
        if target == .Shared && (← try_unify u w) then
          let p ← lift_i (std_path ge ["cell", "unsize"]) "cannot find the function"
          let g ← function_target ge p p []
          let y ← borrow_i ge env .Shared e t
          unify_ty (g.args.headD .TyUnit) (.TyRef none .Shared t)
          return .mk (g.make [y]) (some g.ret)
        else find (i + 1) rest
      -- A reference to a callable becomes one to a `dyn Fn` or the like.
      | t, .TyDynFn ts r => match if (callable_code ts).isSome then none else callable_of ge t with
        | some (m, us, u) => do
          if mode_serves m (callable_mode ts) && (← try_unify (.TyDynFn us u) (.TyDynFn (callable_args ts) r)) then
            let y ← if i == 0 && source == target && !place_expr ge x then pure x else borrow_i ge env target e t
            return .mk (.ECast y wanted) (some wanted)
          else find (i + 1) rest
        | none => find (i + 1) rest
      | _, _ => find (i + 1) rest
  find 0 steps

/-- The expression as one of type `want`. -/
def coerce_i (ge : Genv) (env : LocalTypes) (x : Expr) (want : Ty) : Infer Expr := do
  let a ← expr_type x
  match a, ← current_ty want with
  | .TyNever, .TyVar v => do
    modify fun s => { s with diverging := v :: s.diverging }
    return x
  | .TyNever, _ => return x
  | .TyRef _ source _, .TyRef _ target v => coerce_ref ge env x source target v
  | .TyRef _ source u, .TyPtr target v => do
    require_fit (source == .Mut || target == .Shared) a want
    -- An array becomes a slice before it becomes a pointer.
    let y ← match u, v with
      | .TyArray _ _, .TySlice _ | .TyDynFn _ _, .TyDynFn _ _ => coerce_ref ge env x source source v
      | _, _ => do
        require_fit (← try_unify u v) a want
        pure x
    return .mk (.EAddrOf target (deref_expr y v)) (some (.TyPtr target v))
  | .TyPtr source (.TyArray u _), .TyPtr target (.TySlice v) => do
    require_fit ((source == .Mut || target == .Shared) && (← try_unify u v)) a want
    return .mk (.ECast x (.TyPtr target (.TySlice v))) (some (.TyPtr target (.TySlice v)))
  | .TyPtr .Mut u, .TyPtr .Shared v => do
    require_fit (← try_unify u v) a want
    return .mk (.ECast x (.TyPtr .Shared v)) (some (.TyPtr .Shared v))
  | .TyBox (.TyArray u _), .TyBox (.TySlice v) => do
    require_fit (← try_unify u v) a want
    return .mk (.ECast x (.TyBox (.TySlice v))) (some (.TyBox (.TySlice v)))
  | .TyRc (.TyArray u _), .TyRc (.TySlice v) => do
    require_fit (← try_unify u v) a want
    return .mk (.ECast x (.TyRc (.TySlice v))) (some (.TyRc (.TySlice v)))
  | .TyBox u, .TyBox (.TyDynFn ts t) | .TyRc u, .TyRc (.TyDynFn ts t) => do
    let wanted ← current_ty want
    let u ← current_ty u
    if ← try_unify u (.TyDynFn ts t) then return x
    if (callable_code ts).isSome then return ← mismatch a want
    let some (m, us, r) := callable_of ge u
      | throw s!"E0277: expected a closure of the type {show_ty (.TyDynFn ts t)}, found {show_ty u}"
    require_fit (mode_serves m (callable_mode ts) && (← try_unify (.TyDynFn us r) (.TyDynFn (callable_args ts) t))) a want
    return .mk (.ECast x wanted) (some wanted)
  -- `impl Fn for &F` and `impl FnMut for &mut F`: the reference is the callable.
  | .TyRef _ _ u, .TyDynFn ts t => do
    let u ← current_ty u
    rust_calls ge u
    let signature := match callable_of ge u with
      | some (_, us, r) => some (us, r)
      | none => callable_ty ge u
    match signature with
    | some (us, r) => bind_callable ge (.TyDynFn us r) (.TyDynFn (callable_args ts) t)
    | none => bind_callable ge u (.TyDynFn (callable_args ts) t)
    if (callable_of ge u).isSome then
      unify_ty (callable_type a (callable_args ts) t) want
      return .mk (.ECast x want) (some want)
    unify_ty (callable_type (.TyTuple [a]) (callable_args ts) t) want
    return callable_value ge x a (callable_args ts) t
  -- `impl FnOnce for Box<F>` and the like
  | .TyBox u, .TyDynFn _ _ => match callable_ty ge u with
    | some (us, r) => do
      unify_ty (callable_type (.TyTuple [a]) us r) want
      return callable_value ge x a us r
    | none => mismatch a want
  | .TyBox u, .TyVar v => do
    match (← get).callable_vars.contains v, callable_ty ge u with
    | true, some (us, r) => do
      unify_ty want (callable_type (.TyTuple [a]) us r)
      return callable_value ge x a us r
    | _, _ => do
      unify_ty (.TyBox u) want
      return x
  | .TyRef m l u, .TyVar v => do
    let u ← current_ty u
    let callable : Option Ty := match u with
      | .TyFn ⟨false, .Rust⟩ ts t => some (.TyDynFn ts t)
      | .TyDynFn (.TyCalls _ :: ts) t => some (.TyDynFn ts t)
      | _ => (ge.callables.lookup u).map (·.2)
    match (← get).callable_vars.contains v, callable with
    | true, some (.TyDynFn ts t) => do
      let u := callable_type a ts t
      unify_ty want u
      return .mk (.ECast x u) (some u)
    | _, _ => do
      unify_ty (.TyRef m l u) want
      return x
  | .TyFn k us u, .TyDynFn ts t => do
    bind_callable ge (.TyFn k us u) (.TyDynFn (callable_args ts) t)
    if (callable_code ts).isSome then unify_ty (callable_type a (callable_args ts) t) want
    return .mk (.ECast x want) (some want)
  -- A function, or a closure without captures, which the borrow checker sees to.
  | .TyDynFn us u, .TyFn k ts t | .TyFn ⟨false, _⟩ us u, .TyFn k ts t => do
    require_fit (callable_abi ge a == k.abi && (← try_unify (.TyDynFn (callable_args us) u) (.TyDynFn ts t))) a want
    return if a matches .TyFn _ _ _ && !k.unsf then x else .mk (.ECast x want) (some want)
  | .TyDynFn (.TyCode _ :: _) _, .TyDynFn (.TyCode _ :: _) _ => do
    unify_ty a want
    return x
  | .TyAdt p [u], .TyAdt q [v] => do
    -- A pinned pointer to a callable becomes one to a `dyn Fn` or the like.
    if !(← try_unify u v) then
      let callable := match ← current_ty u, ← current_ty v with
        | .TyBox c, .TyBox (.TyDynFn ts t) | .TyRc c, .TyRc (.TyDynFn ts t) | .TyRef _ _ c, .TyRef _ _ (.TyDynFn ts t) =>
          if (callable_code ts).isSome then none else (callable_of ge c).map (·, ts, t)
        | _, _ => none
      let some ((m, us, r), ts, t) := callable | mismatch a want
      require_fit (p.resolved_path == q.resolved_path && p.resolved_path == std_path ge ["pin", "Pin"] &&
        mode_serves m (callable_mode ts) && (← try_unify (.TyDynFn us r) (.TyDynFn (callable_args ts) t))) a want
      return .mk (.ECast x want) (some want)
    unify_ty a want
    return x
  | a, .TyDynFn ts t => match ge.callables.lookup a with
    | some (_, u) => do
      unify_ty u (.TyDynFn (callable_args ts) t)
      if (callable_code ts).isSome then unify_ty (callable_type a (callable_args ts) t) want
      let u ← if ts.length == (callable_args ts).length then pure u else current_ty want
      return .mk (.ECast x u) (some u)
    | none => match a, ts with
      | _, .TyCode code :: _ => do
        if code matches .TyVar _ then bind_callable ge a (.TyDynFn (callable_args ts) t)
        unify_ty a want
        return x
      | .TyDynFn us r, .TyCalls _ :: ts => do
        if ← try_unify a want then return x
        bind_callable ge (.TyDynFn us r) (.TyDynFn ts t)
        return .mk (.ECast x want) (some want)
      | _, _ => do
        bind_callable ge a (.TyDynFn (callable_args ts) t)
        return x
  | _, w => do
    unify_ty a w
    return x

/-- The type is that of one function or closure. -/
def one_callable : Ty → Bool
  | .TyDynFn (.TyCode code :: _) _ => (code matches .TyAdt _ _ | .TyTuple _)
  | _ => false

/-- The function pointer that values of these types have in common: they are functions or
closures, and not all the same one. -/
def common_pointer (ge : Genv) (es : List Expr) : Option Ty := do
  let ts := (es.filterMap typeof_expr).filter (· != .TyNever)
  let first ← ts.head?
  let .TyDynFn args t ← ts.head? | none
  if ts.all one_callable && !ts.all (· == first) then some (.TyFn { abi := callable_abi ge first } (callable_args args) t) else none

/-- One of several expressions that have the type `t` together. Different functions and closures get
a `common_pointer` later. -/
def coerce_branch (ge : Genv) (env : LocalTypes) (x : Expr) (t : Ty) : Infer Expr := do
  let t ← current_ty t
  let u ← expr_type x
  if one_callable t && one_callable u && !(← try_unify t u) then
    match t, u with
    | .TyDynFn ts r, .TyDynFn us s => unify_ty (.TyDynFn (callable_args ts) r) (.TyDynFn (callable_args us) s)
    | _, _ => return x
    return x
  else coerce_i ge env x t

/-- `x as t`. What is a coercion is written as one. -/
def cast_i (ge : Genv) (env : LocalTypes) (x : Expr) (t : Ty) : Infer Expr := do
  let a ← expr_type x
  let t ← current_ty t
  let cast := fun (x : Expr) => do
    defer_i (.ObCast (← expr_type x) t)
    return Expr.mk (.ECast x t) (some t)
  match a, t with
  | .TyRef _ source u, .TyPtr target _ => do
    match (coerce_i ge env x t).run (← get) with
    | .ok (y, s) => do
      set s
      return y
    | .error _ => match u with
      | .TyArray _ _ => do
        if source == .Shared && target == .Mut then throw s!"E0606: cast from {show_ty a} to {show_ty t}"
        cast (.mk (.EAddrOf source (deref_expr x u)) (some (.TyPtr source u)))
      | _ => throw s!"E0606: cast from {show_ty a} to {show_ty t}"
  | .TyPtr _ u, .TyPtr _ v => do
    if pending_ty v then unify_ty v u
    -- A cast to the same type stays in the tree, since its lifetimes may be others.
    let t ← current_ty t
    if a == t then return .mk (.ECast x t) (some t) else cast x
  | .TyVar v, .TyPtr _ _ => do
    if kind_of (← get) v != some .IKInt then throw "E0282: type annotations needed for the operand of a cast"
    unify_ty a (.TyInt .Usize)
    cast x
  -- The address of a function
  | .TyDynFn ts u, .TyInt _ | .TyDynFn ts u, .TyPtr _ _ =>
    if (callable_code ts).any (· matches .TyTuple _) then throw s!"E0605: cast from a closure to {show_ty t}"
    else do cast (← coerce_i ge env x (.TyFn { abi := callable_abi ge a } (callable_args ts) u))
  | _, _ => cast x

/-- The arguments of a call, for a function with parameters of types `ts` and a
result of type `t`. As in rustc, the type that is wanted of the call tells what the
arguments may have to be, and closures come last. -/
def arguments_i (ge : Genv) (env : LocalTypes) (visit : Expr → Option Ty → Infer Expr) (args : List Expr) (ts : List Ty)
    (t : Ty) (want : Option Ty) (code : String := "E0061") : Infer (List Expr) := do
  guard_i (args.length == ts.length)
    s!"{code}: this function takes {ts.length} arguments but {args.length} were supplied"
  let s ← get
  let hints := match want with
    | none => ts
    | some w => match unify_ty_fuel (ty_size t + ty_size w + subst_size s + 1) t w s with
      | some s' => ts.map (resolve_ivar s')
      | none => ts
  -- A `&mut e` of the source is borrowed again for the call: only the borrows that are
  -- not written are two-phase borrows, and so the borrow checker can tell them.
  -- Where nothing is known of the type that is wanted, a `&mut` is moved.
  let one := fun (e : Expr) (t : Ty) (hint : Ty) => do
    let unknown := match ← current_ty hint with
      | .TyVar _ => true
      | _ => false
    let y ← visit e (some hint)
    let x ← if unknown && place_expr ge y then do
        unify_ty (← expr_type y) t
        pure y
      else coerce_i ge env y t
    match e.kind, x with
    | .EBorrow .Mut _, .mk (.EBorrow .Mut _) (some (.TyRef _ .Mut u)) => borrow_i ge env .Mut (deref_expr x u) u
    | _, _ => return x
  let is_closure := fun (e : Expr) => match e.kind with
    | .EClosure _ _ _ _ => true
    | _ => false
  let xs ← (args.zip (ts.zip hints)).mapM fun (e, t, hint) =>
    if is_closure e then return none else some <$> one e t hint
  (xs.zip (args.zip (ts.zip hints))).mapM fun (x, e, t, hint) => match x with
    | some x => return x
    | none => do one e t (if pending_ty (← current_ty t) then hint else t)

end RustLight
