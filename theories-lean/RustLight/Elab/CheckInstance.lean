import RustLight.Elab.InferInstance
import RustLight.Elab.Unsafe
import RustLight.Elab.Declarations

/-!
# One instance of a function

`theories/elab/RL_Check_Instance.thy`. The body of a function is elaborated for given types of its
type parameters: names are resolved, types are inferred, and the result is checked for what is
still unknown, wrong declarations and missing `unsafe`.
-/

namespace RustLight

mutual

/-- The type with the types that the function is elaborated for in place of its type
parameters. -/
def close_type (actual : List (Ty × Ty)) : Ty → Ty
  | .TyAdt p ts => match actual.lookup (.TyAdt p []) with
    | some t => t
    | none => .TyAdt p (close_types actual ts)
  | .TyRef l m t => .TyRef l m (close_type actual t)
  | .TyPtr m t => .TyPtr m (close_type actual t)
  | .TyLib k t => .TyLib k (close_type actual t)
  | .TyBox t => .TyBox (close_type actual t)
  | .TyRc t => .TyRc (close_type actual t)
  | .TyPhantom t => .TyPhantom (close_type actual t)
  | .TySlice t => .TySlice (close_type actual t)
  | .TyArray t n => .TyArray (close_type actual t) n
  | .TyTuple ts => .TyTuple (close_types actual ts)
  -- A callable that is none of its own type by now is a `dyn Fn`, and a parameter is the callable
  -- it stands for.
  | .TyDynFn (.TyCode (.TyVar _) :: ts) t => .TyDynFn (close_types actual ts) (close_type actual t)
  | .TyDynFn ts t => .TyDynFn (match close_types actual ts with
    | .TyCode (.TyDynFn us _) :: vs => (us.take 1).filter (· matches .TyCode _) ++ vs
    | us => us) (close_type actual t)
  | .TyFn u ts t => .TyFn u (close_types actual ts) (close_type actual t)
  | .TyCode t => .TyCode (close_type actual t)
  | t => t

def close_types (actual : List (Ty × Ty)) : List Ty → List Ty
  | [] => []
  | t :: ts => close_type actual t :: close_types actual ts

end

def fill_instance (f : Ty → Ty) : Expr → Expr
  | .mk node ann =>
    .mk (match node with
      | .EPath p ts => .EPath p (ts.map f)
      | .ETraitCall tr t n ts args => .ETraitCall tr (f t) n (ts.map f) args
      | .ECtor p ts es => .ECtor p (ts.map f) es
      | .EStruct p ts fs => .EStruct p (ts.map f) fs
      | .EClosure mv args ret e => .EClosure mv (args.map fun (p, t) => (p, t.map f)) (ret.map f) e
      | .ECast e t => .ECast e (f t)
      | .EIdentity p ts e => .EIdentity p (ts.map f) e
      | .EOffsetOf t fs => .EOffsetOf (f t) fs
      | .EBuiltin g ts es => .EBuiltin g (ts.map f) es
      | _ => node) (ann.map f)

/-- The function of the library that is `clone_from` for the type `t`, which has no
implementation of `Clone` that is written, with its type arguments. -/
def clone_from_function (ge : Genv) (t : Ty) : String × List Ty :=
  let is := fun p names => std_path ge names == some p
  match t with
  | .TyLib .Vec u => ("vec", [u])
  | .TyLib .RefCell u => ("ref_cell", [u])
  | .TyArray u n => ("array", [u, .TyConst n])
  | .TyBox u => if u matches .TySlice _ | .TyStr then ("any", [t]) else ("boxed", [u])
  | .TyAdt ⟨_, some p⟩ us =>
    if is p ["string", "String"] then ("string", [])
    else if is p ["option", "Option"] then ("option", us)
    else if is p ["result", "Result"] then ("result", us) else ("any", [t])
  | _ => ("any", [t])

/-- `Clone::clone(&e)` for a type parameter is `e.clone()` if the type has no
implementation that is written, and `clone_from` a function of the library. -/
def settle_clone (ge : Genv) (e : Expr) : Expr :=
  match e with
  | .mk (.ETraitCall tr t n [] [x, y]) ann =>
    let written := match t with
      | .TyAdt ⟨_, some q⟩ _ => written_impl ge ["clone", "Clone"] q
      | _ => false
    if some tr != clone_trait ge || symbol_name ge.symbols n != "clone_from" || written then e
    else
      let (name, us) := clone_from_function ge t
      match (do
        let p ← lift_i (std_path ge ["clone_from", name]) "cannot find `clone_from`"
        function_target ge p p us : Infer Target).run {} with
      | .ok (target, _) => .mk (target.make [x, y]) ann
      | .error _ => e
  | .mk (.ETraitCall tr t n [] [x]) ann =>
    let written := match t with
      | .TyAdt ⟨_, some q⟩ _ => written_impl ge ["clone", "Clone"] q
      | _ => false
    if some tr != clone_trait ge || n != SYM_CLONE || written then e
    else .mk (.EMethod (match x with
      | .mk (.EBorrow .Shared y) _ => y
      | x => x) SYM_CLONE [] [] (some [SYM_CLONE])) ann
  | e => e

/-- What is wrong with an expression: its type is not known, or a function or method
that it names may not be used with its type arguments. -/
def node_error (ge : Genv) (e : Expr) (children : List (Option String)) : Option String :=
  (children.findSome? id).orElse fun _ => match typeof_expr e with
    | none => some "an expression without a type"
    | some t =>
      if !ground_type t then some s!"E0282: type annotations needed: {show_ty t}"
      else if !sized_parts ge t then some s!"E0277: a type argument in {show_ty t} has no size that is known"
      else
        let bound := "E0277: a trait bound is not satisfied"
        match e.kind with
        | .EPath path us =>
          if !us.all ground_type then some "E0282: type annotations needed"
          else match path.resolved_path.bind (function_context ge) with
            | some (scope, m, f) => match type_args f.sig.gparams us with
              | none => some "wrong number of type arguments"
              | some theta =>
                -- The bounds of an implementation decide whether a type has the method.
                let of_impl := (path.resolved_path.bind (ge.fn_impls.lookup ·)).any fun (gs, _) =>
                  path.written_path.length == 1 && !allowed_signature scope m theta none { f.sig with gparams := gs, preds := [] }
                if allowed_signature scope m theta none f.sig then none
                else some (if of_impl then "E0599: the type does not satisfy the bounds of the method" else bound)
            | none => none
        | .ETraitCall tr a n us _ => if (method_instance ge tr a n us).isSome then none else some bound
        | .EBuiltin _ us _ => if us.all ground_type then none else some "E0282: type annotations needed"
        | .EOffsetOf u _ => if ground_type u then none else some "E0282: type annotations needed"
        | _ => none

/-- A message with the names of the types that `show_ty` gives by their paths. -/
def name_types (tab : Symtab) (message : String) : String :=
  match message.splitOn "type#[" with
  | [] => message
  | first :: rest => first ++ String.join (rest.map fun part =>
    match part.splitOn "]" with
    | path :: more =>
      let last := ((path.splitOn ", ").getLastD "").toNat?.getD tab.size
      (if last < tab.size then symbol_name tab last else "Self") ++ "]".intercalate more
    | [] => part)

/-- The parameters with their types, the type of the result, the body. -/
structure CheckedBody where
  params : List (Pat × Ty)
  ret : Ty
  body : Blk
  deriving Inhabited

/-- What `Self` is in the function `f` of an implementation for the closed type `t`, or in
a method that a trait gives: as a written type, with the generics around the function; or
a type parameter with the trait as its bound. -/
inductive SelfType
  | Written (t : Ty) (gs : List Gparam) (ws : List Wpred)
  | Parameter (tr : TraitId)

def self_written (ge : Genv) (m : PathId) (t : Ty) (f : FnDecl) : Option SelfType :=
  (ge.impl_table.findSome? fun (m', i) => match i with
    | .IImpl _ gs (some name) head ws fs => do
      if m' != m || !fs.contains f then none
      let tr ← lookup_item ge ge.trait_table m name
      let _ ← match_impl ge tr t (m, i)
      some (.Written head gs ws)
    | _ => none).orElse fun _ =>
  ge.trait_table.findSome? fun (tr, i) => match i with
    | .ITrait _ _ _ _ _ _ _ ds =>
      if tr.dropLast == m && ds.contains f && (select_impl ge tr t).isSome then some (.Parameter tr) else none
    | _ => none

/-- The modules `iter`, `cmp` and `try_from_int` of the library. Their functions are typed for the types of a call,
and an error in one is a bound that these types do not satisfy. -/
def typed_directly (ge : Genv) (m : PathId) : Bool := ["iter", "cmp", "try_from_int"].any (std_path ge [·] == some m)

def instance_error (ge : Genv) (m : PathId) (message : String) : String :=
  let parts := (name_types ge.symbols message).splitOn ": "
  if typed_directly ge m && (parts.headD "").startsWith "E0" then ": ".intercalate ("E0277" :: parts.drop 1)
  else ": ".intercalate parts

def check_with (original : Genv) (m : PathId) (theta : TyContext) (self : Option Ty) (f : FnDecl) :
    Elab CheckedBody := Except.mapError (instance_error original m) do
  let shape := fun (ge : Genv) theta self => (do
    match ← signature_i ge m theta self f.sig with
    | .TyDynFn ts t => return (ts, t)
    | _ => throw "not a function" : Infer (List Ty × Ty))
  let closed := { original with late_types := true, self_type := self.orElse fun _ => original.self_type }
  let ((ts, ret), _) ← (shape closed theta self).run {}
  if elision_fails closed m f.sig then throw "E0106: missing lifetime specifier in the type of the result"
  if !allowed_signature closed m theta self f.sig then throw "E0277: a trait bound of the function is not satisfied"
  if names_in_blocks closed f (theta.map (·.1)) then throw "an item in a block with the name of a type parameter is not supported"
  -- The body is typed for type parameters of which only the bounds are known. The
  -- parameters `const N: usize` have their values.
  let closed := { closed with const_params := theta.filterMap fun (v, t) => match t with
    | .TyConst n => some (v, n)
    | _ => none }
  let direct := typed_directly closed m
  let params := theta.map fun (v, t) =>
    (v, if direct || t matches .TyConst _ then t else opaque_type closed.symbols v)
  let self_type := self.bind (self_written closed m · f)
  let self_param := opaque_type closed.symbols (closed.symbols.size + 1)
  let raw_self := match self_type with
    | some (.Written t _ _) => some t
    | _ => closed.self_type
  let open_self := match self_type with
    | some (.Parameter _) => some self_param
    | some (.Written _ _ _) => none
    | none => self
  let ge := { closed with self_type := open_self.orElse fun _ => raw_self }
  let assumed := bounds_assumed ge m params open_self f.sig.gparams f.sig.preds ++ match self_type with
    | some (.Written _ gs ws) => bounds_assumed ge m params none gs ws
    | some (.Parameter tr) => [(tr, self_param)]
    | none => []
  let callables := callables_assumed ge m params open_self f.sig.gparams f.sig.preds ++ match self_type with
    | some (.Written _ gs ws) => callables_assumed ge m params none gs ws
    | _ => []
  let ge := { ge with
    assumed := with_supertraits ge ge.trait_table.length assumed
    callables }
  let ((open_ts, open_ret), _) ← (shape ge params open_self).run {}
  let fuel := body_fuel (blk_size f.body)
  let (decl, _) ← (resolve_decl_with (resolve_block fuel) ge m f).run 0
  let patterns := decl.sig.args.map (·.1)
  let (scope, inner) := enter_block ge m decl.body
  let some env := (patterns.zip open_ts).mapM fun (p, t) => pattern_types ge p t | throw "unsupported pattern of a parameter"
  let env := env.flatten ++ if f.sig.is_unsafe then [(UNSAFE_MARK, .AccessShared, .TyUnit)] else []
  let (block, s) ← (do
    let (block, t) ← (instance_inference params open_self fuel).infer_body_at scope inner env open_ret decl.body (some open_ret)
    coerce_ty t open_ret
    return block : Infer Blk).run {}
  let final ← finish_inference scope s
  let actual := (params.zip theta).map (fun ((_, a), (_, t)) => (a, t)) ++ (self.map (self_param, ·)).toList
  let typed := map_blk (fun e => settle_clone closed (fill_instance (close_type actual ∘ resolve_ivar final) e)) block
  let own := filter_stmts (!is_local_fn ·) typed
  let scope := { scope with assumed := [], callables := [], self_type := closed.self_type, const_params := [] }
  let body := Expr.mk (.EBlock typed) (some ret)
  let codes := codes_in theta self (expr_size body + 1) { scope with block_functions := ge.block_functions } m body
  if let some why := (used_impls scope [] own).findSome? (impl_error scope) then throw why
  if let some why := (fold_blk (node_error (scope.with_codes codes)) own).findSome? id then throw why
  if let some why := declaration_error scope own then throw why
  if let some why := unsafe_error scope f.sig.is_unsafe own patterns then throw why
  if ground_type (.TyDynFn ts ret) then return ⟨patterns.zip ts, ret, typed⟩ else throw "E0282: type annotations needed"

/-- The body of `f` for these types. If there are parameters `const N: usize`, it is typed
for other numbers first: rustc does not know the number, and what holds for the given one
alone is an error. -/
def check_instance (ge : Genv) (m : PathId) (theta : TyContext) (self : Option Ty) (f : FnDecl) : Elab CheckedBody := do
  let number := fun v => 2 ^ 32 + v
  let consts := theta.filterMap fun (v, t) => if t matches .TyConst _ then some v else none
  if !consts.isEmpty then
    let other := theta.map fun (v, t) => (v, if consts.contains v then .TyConst (number v) else t)
    let self := match self.bind (self_written ge m · f) with
      | some (.Written t _ _) => type_at { ge with late_types := true } m other none t
      | _ => self
    let named := fun (message : String) =>
      consts.foldl (fun s v => s.replace (toString (number v)) (symbol_name ge.symbols v)) message
    let _ ← (check_with ge m other self f).mapError named
  check_with ge m theta self f

/-- The function `p` with the type arguments `ts`: the environment its body is
read in, its module, the types of its type parameters, its typed body. -/
def prepare_instance (ge : Genv) (p : PathId) (ts : List Ty) : Elab (Genv × PathId × TyContext × CheckedBody) := do
  let some (scope, m, f) := function_context ge p | throw s!"cannot find function `{show_path ge p}`"
  let some theta := type_args f.sig.gparams ts | throw "wrong number of type arguments"
  let body ← check_instance scope m theta none f
  return (scope, m, theta, body)

/-- The value of a constant in the module `m`, elaborated (`RL_Generic.const_expr`). -/
def const_expr (ge : Genv) (m : PathId) (raw : Ty) (e : Expr) : Elab (Ty × Expr) :=
    Except.mapError (name_types ge.symbols) do
  let ge := { ge with late_types := true }
  let some t := type_at ge m [] none raw | throw (type_error ge m [] raw)
  let fuel := body_fuel (expr_size e)
  let (x, _) ← (resolve_expr fuel ge m [] e).run 0
  let (y, s) ← ((instance_inference [] none fuel).infer_node_at ge m [] t x (some t)).run {}
  let final ← finish_inference ge s
  let z := map_expr (fill_instance (close_type [] ∘ resolve_ivar final)) y
  if let some why := fold_expr (node_error ge) z then throw why
  if let some why := declaration_error ge (.mk [] (some z)) then throw why
  if let some why := unsafe_error ge false (.mk [] (some z)) then throw why
  return (t, z)

/-! ## Items

Lean only: what the evaluator asks of the frontend. -/

/-- The static `p`: whether it is mutable, its type, its initialiser. -/
def static_expr (ge : Genv) (p : PathId) : Elab (Mut × Ty × Expr) :=
  match ge.static_table.lookup p with
  | none => throw s!"cannot find `{show_path ge p}`"
  | some (m, raw, e) => do
    let (t, x) ← const_expr ge p.dropLast raw e
    return (m, t, x)

/-- The trait and the method of an implementation that is written for a type of the
crate or of the library. -/
def written_method (ge : Genv) (names : List String) (method : String) : Ty → Option (TraitId × SymId)
  | .TyAdt ⟨_, some q⟩ _ => do
    if !written_impl ge names q then none
    some (← std_path ge names, ← symbol ge.symbols method)
  | _ => none

/-- `impl Drop for t` -/
def drop_impl (ge : Genv) (t : Ty) : Option (TraitId × SymId) := written_method ge ["ops", "Drop"] "drop" t

/-- `impl Clone for t`; not `derive(Clone)` -/
def clone_impl (ge : Genv) (t : Ty) : Option (TraitId × SymId) := written_method ge ["clone", "Clone"] "clone" t

end RustLight
