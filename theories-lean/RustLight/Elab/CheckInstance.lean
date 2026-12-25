import RustLight.Elab.Methods
import RustLight.Elab.Unsafe

/-!
# One instance of a function

`theories/elab/RL_Check_Instance.thy`. The body of a function is elaborated for
given types of its type parameters. This covers what the monomorphic fragment
leaves out: generic functions, trait methods, closures, arrays, loops, let
chains, strings.

Lean only: the implicit coercions are written out (`Elab/Coerce.lean`), and calls of
methods and through types are resolved (`Elab/Methods.lean`); `unsafe`, raw pointers,
statics, ranges as an index, the functions of the library, labels, and jumps as
expressions.
-/

namespace RustLight

def callable_ty (ge : Genv) : Ty → Option (List Ty × Ty)
  | .TyDynFn ts t => some (ts, t)
  | .TyRef _ _ t | .TyRc t | .TyBox t => callable_ty ge t
  | t => match ge.callables.lookup t with
    | some (_, .TyDynFn ts u) => some (ts, u)
    | _ => none

def index_ty : Ty → Option Ty
  | .TyArray t _ | .TySlice t => some t
  | .TyRef _ _ t | .TyBox t | .TyRc t => index_ty t
  | _ => none

def is_str : Ty → Bool
  | .TyStr => true
  | .TyRef _ _ t | .TyBox t | .TyRc t => is_str t
  | _ => false

/-- The type itself has the field. -/
def has_field (ge : Genv) (f : Member) : Ty → Bool
  | .TyTuple ts => match f with
    | .TupleIdx i => i < ts.length
    | _ => false
  | .TyAdt ⟨_, some q⟩ _ => match ge.ctor_table.lookup q, f with
    | some (_, .FNamed fs), .NamedField n => fs.any (·.2.1 == n)
    | some (_, .FTuple fs), .TupleIdx i => i < fs.length
    | _, _ => false
  | _ => false

/-- `bind_callables` for the constructor `p` with the type arguments `us`. -/
def bind_ctor (ge : Genv) (p : PathId) (us : List Ty) (late : Bool) : Infer Unit := do
  let some (owner, _) := ge.ctor_table.lookup p | return
  match ge.adt_table.lookup owner with
  | some (.IStruct _ _ _ gs ws _) | some (.IEnum _ _ _ gs ws _) => do
    let env ← lift_i (type_args gs us) "wrong number of type arguments"
    bind_callables ge ge owner.dropLast env gs ws late
  | _ => return

/-- The constructor `p` with the type arguments `ts`, or fresh ones. -/
def ctor_i (ge : Genv) (p : PathId) (ts : List Ty) : Infer (Fields × List Ty × Ty × List Ty) := do
  let (owner, fs) ← lift_i (ge.ctor_table.lookup p) "unresolved constructor"
  guard_i (!(field_types fs).any fun t => (type_lifetimes ge owner.dropLast t).any lifetime_missing)
    "E0106: missing lifetime specifier in a field"
  let item ← lift_i (ge.adt_table.lookup owner) "unresolved type"
  let env ← instantiate_i (adt_formals item) ts
  let us := env.map (·.2)
  bind_ctor ge p us false
  let (_, args, t) ← lift_i (applied_ctor ge p us) "unsupported constructor"
  return (fs, args, t, us)

/-- What `x.expect("..")` needs for an `Option`: its constructors, its type argument and the
message. It becomes a `match`, since a `panic!` has a literal for its message. -/
def expected_option (ge : Genv) (t : Ty) (n : SymId) : List Expr → Option (PathRef × PathRef × Ty × MacroStringLiteral)
  | [.mk (.ELit (.LStr bytes)) _] => match t with
    | .TyAdt ⟨_, some p⟩ [u] =>
      if symbol_name ge.symbols n == "expect" && some p == std_path ge ["option", "Option"] then do
        let ctor := fun s => (symbol ge.symbols s).map fun s => (⟨p ++ [s], some (p ++ [s])⟩ : PathRef)
        return (← ctor "Some", ← ctor "None", u, ⟨bytes, bytes⟩)
      else none
    | _ => none
  | _ => none

/-- The value of a path: a function, a constructor, a constant or a static. -/
def path_i (ge : Genv) (path : PathRef) (ts : List Ty) : Infer Expr := do
  let p ← lift_i path.resolved_path "unresolved path"
  let item := fun raw => do
    guard_i ts.isEmpty "E0107: a constant or a static has no type arguments"
    let (scope, m) := item_context ge p
    return Expr.mk (.EPath path []) (some (← lift_i (type_at scope m [] none raw) (type_error scope m [] raw)))
  if (function_context ge p).isSome then do
    let target ← function_target ge path.written_path p ts
    guard_i (!target.needs_unsafe) "an unsafe function as a value is not supported"
    lift_i target.value "not a function"
  else if let some (t, _) := ge.const_table.lookup p then item t
  else if let some (_, t, _) := ge.static_table.lookup p then item t
  else do
    let (fs, args, t, us) ← ctor_i ge p ts
    match fs with
    | .FUnit => return .mk (.EPath path us) (some t)
    | .FTuple _ => return .mk (.EPath path us) (some (.TyDynFn args t))
    | _ => throw "E0533: a struct without its fields"

/-- `i32::MAX` and the like, as literals. -/
def integer_constant (i : IntTy) (name : String) : Option Expr :=
  let t := some (Ty.TyInt i)
  let bits := int_ty_bits i
  let lit := fun n => Expr.mk (.ELit (.LInt n (some i))) t
  match name with
  | "MAX" => some (lit (2 ^ (if signed_int_ty i then bits - 1 else bits) - 1))
  | "MIN" => some (if signed_int_ty i then .mk (.EUnOp .OpNeg (lit (2 ^ (bits - 1)))) t else lit 0)
  | "BITS" => some (.mk (.ELit (.LInt bits (some .U32))) (some (.TyInt .U32)))
  | _ => none

/-- `S { a: v, ..e }` with `missing` the other fields and their types. For a place `e` it is
`S { a: v, b: e.b }`, and else, with the variables `x, y, ..`, so that the values are
computed in this order,

    match v { y => match e { x => S { a: y, b: x.b } } } -/
def struct_update (make : List (SymId × Expr) → Expr) (t : Ty) (missing : List (SymId × Ty)) (fields : List (SymId × Expr))
    (e : Expr) (variables : List Expr) : Expr :=
  let rest := fun e => missing.map fun (n, u) => (n, Expr.mk (.EField e (.NamedField n)) (some u))
  let bind := fun (x e body : Expr) => match x.kind with
    | .EVar x => Expr.mk (.EMatch e [.mk (.PVar .Shared x) none body]) (some t)
    | _ => body
  match variables with
  | [] => make (fields ++ rest e)
  | x :: ys =>
    let values := (fields.zip ys).map fun ((n, v), y) => (n, Expr.mk y.kind (typeof_expr v))
    let last := bind x e (make (values ++ rest (.mk x.kind (some t))))
    ((fields.map (·.2)).zip ys).foldr (fun (v, y) body => bind y v body) last

def closure_i (prev : Inference) (ge : Genv) (m : PathId) (env : LocalTypes) (norm : Ty → Infer Ty) (mv : Bool)
    (args : List (Pat × Option Ty)) (rt : Option Ty) (e : Expr) (want : Option Ty) : Infer Expr := do
  let arg_ty := fun ann => match ann with
    | none => fresh_ivar .IKGeneral
    | some t => norm t
  let ts ← args.mapM fun (_, ann) => arg_ty ann
  let result ← arg_ty rt
  let t := Ty.TyDynFn ts result
  if let some (.TyDynFn us _) := want then
    if us.length == ts.length then expect_ty t want
  let bindings ← (args.zip ts).mapM fun ((p, _), u) => infer_pattern ge p u
  let mark ← fresh_ivar .IKGeneral
  let x ← prev.infer_node_at ge m (bindings.flatten ++ (CLOSURE_MARK, .AccessShared, mark) :: env) result e (some result)
  if let .TyVar id := mark then modify fun s => { s with closures := id :: s.closures }
  return .mk (.EClosure mv ((args.map (·.1)).zip (ts.map some)) (some result) x) (some t)

/-- The type of a loop and its body. `valued`: a `break` may have a value. The type is
`!` if no `break` leaves the loop. -/
def loop_i (prev : Inference) (ge : Genv) (m : PathId) (env : LocalTypes) (ret : Ty) (label : Option SymId)
    (valued : Bool) (b : Blk) (want : Option Ty := none) : Infer (Blk × Ty) := do
  let t ← match want with
    | some (.TyVar v) => pure (.TyVar v)
    | _ => fresh_ivar .IKGeneral
  if !valued then unify_ty t .TyUnit
  else if let some u := want then if t != u && u != .TyNever then unify_ty t u
  let mark := (if valued then BindingAccess.AccessMut else .AccessShared, t)
  let marks := (LOOP_MARK, mark) :: (label.toList.map fun l => (Name.Raw l, mark))
  let left := fun (s : IState) => s.left_loops.any (t == .TyVar ·)
  let before := left (← get)
  let (b', u) ← prev.infer_body_at (enter_block ge m b) m (marks ++ env) ret b (some .TyUnit)
  coerce_ty u .TyUnit
  return (b', if valued && (before || !left (← get)) then .TyNever else t)

/-- A block with a label. -/
def labeled_block_i (prev : Inference) (ge : Genv) (m : PathId) (env : LocalTypes) (ret : Ty) (label : SymId)
    (b : Blk) (want : Option Ty) : Infer (Blk × Ty) := do
  let t ← fresh_ivar .IKGeneral
  if let some u := want then if u != .TyNever then unify_ty t u
  let (b', u) ← prev.infer_body_at (enter_block ge m b) m ((.Raw label, .AccessUninit, t) :: env) ret b (some t)
  let left := (← get).left_loops.any (t == .TyVar ·)
  return (b', if u == .TyNever && !left then .TyNever else t)

def infer_conditions (prev : Inference) (ge : Genv) (m : PathId) (ret : Ty) :
    LocalTypes → List (Option Pat × Expr) → Infer (List (Option Pat × Expr) × LocalTypes)
  | env, [] => return ([], env)
  | env, (p, e) :: cs => do
    let x ← prev.infer_node_at ge m env ret e (if p.isNone then some .TyBool else none)
    let t ← expr_type x
    let bs ← match p with
      | none => pure []
      | some q => infer_pattern ge q t
    let (ys, env') ← infer_conditions prev ge m ret (bs ++ env) cs
    return ((p, x) :: ys, env')

/-- The operands of a comparison. References are compared by what they point to. -/
def comparison_operands : Nat → Expr → Expr → Infer (Expr × Expr)
  | 0, x, y => return (x, y)
  | k + 1, x, y => do
    match ← expr_type x, ← expr_type y with
    | .TyRef _ _ a, .TyRef _ _ b | .TyBox a, .TyBox b | .TyRc a, .TyRc b =>
      comparison_operands k (deref_expr x a) (deref_expr y b)
    | _, _ => return (x, y)

/-- An operand of an arithmetic operator may be a reference to a number. -/
def arithmetic_operand (x : Expr) : Infer Expr := do
  match ← expr_type x with
  | .TyRef _ _ t => match ← current_ty t with
    | .TyInt _ | .TyBool => return deref_expr x t
    | .TyVar v => return if kind_of (← get) v == some .IKInt then deref_expr x t else x
    | _ => return x
  | _ => return x

/-- What the operand of `&` may have to be. A place has the type it has, and for an
unsized type only the elements of an array are known. -/
def operand_hint (e : Expr) (want : Option Ty) : Option Ty := do
  let t ← match ← want with
    | .TyRef _ _ t | .TyPtr _ t => some t
    | _ => none
  match e.kind, t with
  | .EArray _, _ | .ERepeat _ _, _ => some t
  | _, .TySlice _ | _, .TyStr | .EVar _, _ | .EField _ _, _ | .EIndex _ _, _ | .EUnOp .OpDeref _, _ | .EPath _ _, _ => none
  | _, _ => some t

def element_hint : Option Ty → Option Ty
  | some (.TyArray t _) | some (.TySlice t) => some t
  | _ => none

/-- One expression of the instance; what is not treated here is as in the
monomorphic fragment. `want` is what the expression may have to be: here it is a hint,
and it is `infer_node_at` that makes the expression one of this type. -/
def instance_node (theta : TyContext) (self : Option Ty) (prev : Inference) (ge : Genv) (m : PathId)
    (env : LocalTypes) (ret : Ty) (e : Expr) (expected : Option Ty) : Infer Expr := do
  let want ← opt_i current_ty expected
  let norm := norm_i ge m theta self
  let types := fun (ts : List Ty) => ts.mapM norm
  let visit := prev.infer_node_at ge m env ret
  let hinted := prev.infer_hint_at ge m env ret
  let finish := fun (node : EKind) (t : Ty) => (return .mk node (some t) : Infer Expr)
  let body := fun bs b expected => prev.infer_body_at (enter_block ge m b) m (bs ++ env) ret b expected
  let mono := infer_node prev ge m env ret e none
  let call := fun target args => call_i ge env visit target none args want
  -- The content of a new `Box` or `Rc` with its type. For a slice an array is wanted.
  let owned := fun (want : Option Ty) e (type : Ty → Ty) => (do
    match want with
    | some (.TyBox (.TySlice t)) | some (.TyRc (.TySlice t)) => do
      let x ← hinted e (some (.TySlice t))
      return (x, ← expr_type x)
    | _ => do
      let t ← fresh_ivar .IKGeneral
      let xs ← arguments_i ge env visit [e] [t] (type t) want
      return (← lift_i xs.head? "no argument", t) : Infer (Expr × Ty))
  -- The branches of `if`: without `else` it has no value, and else the second becomes
  -- what the first is.
  let branches := fun bs b (alt : Option Expr) => (do
    match alt with
    | none => do
      if let some w := want then
        guard_i (w == .TyUnit || w == .TyNever || pending_ty w) "E0317: `if` without `else` has no value"
      let (b', _) ← body bs b (some .TyUnit)
      return (b', none, .TyUnit)
    | some e => do
      let (b', t) ← body bs b want
      let t ← current_ty t
      if t == .TyNever then do
        let y ← visit e want
        return (b', some y, ← expr_type y)
      else match want with
        | some w => return (b', some (← visit e want), w)
        | none => return (b', some (← coerce_i ge env (← visit e none) t), t) : Infer (Blk × Option Expr × Ty))
  match e.kind with
  | .EVar (.Global s p) => path_i ge ⟨[s], some p⟩ []
  | .EPath p ts => do path_i ge p (← types ts)
  | .EAssocPath p ts n => do
    let name := symbol_name ge.symbols n
    let constant ← match p.written_path, ts with
      | [_], [] => do
        match (path_type_i ge m theta self p.written_path []).run (← get) with
        | .ok (.TyInt i, _) => pure (integer_constant i name)
        | _ => pure none
      | _, _ => pure none
    match constant with
    | some x => return x
    | none => do
      let target ← assoc_target ge m theta self p.written_path (← types ts) n []
      lift_i target.value s!"`{name}` is not supported as a value"
  | .ECall f own args => do
    let function := fun (path : PathRef) ts => (do
      let some p := path.resolved_path | return none
      if (function_context ge p).isNone then return none
      return some (← function_target ge path.written_path p (← types ts)) : Infer (Option Target))
    let target ← match f.kind with
      | .EAssocPath p ts n => do pure (some (← assoc_target ge m theta self p.written_path (← types ts) n (← types own)))
      | .EVar (.Global s p) => function ⟨[s], some p⟩ []
      | .EPath p ts => function p ts
      | _ => pure none
    match target with
    | some t => call t args
    | none => do
      let g ← visit f none
      if let .EVar x := g.kind then modify fun s => { s with closure_calls := (env, x) :: s.closure_calls }
      let u ← expr_type g
      let kind := ((ge.callables.lookup u).map (·.1)).getD ""
      -- `call_mut(&mut g, ..)` and `call_once(g, ..)`: the type of `g` does not tell which.
      let g ← match kind with
        | "FnMut" => borrow_i ge env .Mut g u
        | "FnOnce" => pure (Expr.mk (.EIdentity [] [u] g) (some u))
        | _ => pure g
      let (ts, t) ← lift_i (callable_ty ge u) s!"E0618: expected function, found {show_ty u}"
      let code := match g.kind with
        | .EPath _ _ => "E0061"
        | _ => "E0057"
      let xs ← arguments_i ge env visit args ts t want code
      finish (.ECall g [] xs) t
  | .EMethod x n ts args target => do
    let x ← visit x none
    let inherent := match ← expr_type x with
      | .TyVar _ => false
      | t => has_inherent_clone ge t
    if n == SYM_CLONE && ts.isEmpty && args.isEmpty && !inherent then clone_i ge env x
    else if let some (some_, none_, u, msg) := expected_option ge (← expr_type x) n args then do
      let y := Name.Gen 3
      finish (.EMatch x [.mk (.PCtor some_ (some [.PVar .Shared y])) none (.mk (.EVar y) (some u)),
        .mk (.PCtor none_ none) none (.mk (.EPanic (some msg)) (some .TyNever))]) u
    else if target == some [] then do
      let t ← expr_type x
      let s ← get
      let unknown : Bool := match t with
        | .TyVar v => kind_of s v != some .IKInt
        | _ => false
      let x ← into_iter_i ge env x
      lift_i x (if unknown then "E0282: type annotations needed" else s!"E0277: {show_ty t} is not an iterator")
    else method_i ge env visit x n (← types ts) args want
  | .ETraitCall tr raw n own args => do
    let u ← norm raw
    let own ← types own
    let builtin := some tr == clone_trait ge && n == SYM_CLONE && match u with
      | .TyAdt p _ => !p.resolved_path.any fun q => written_impl ge ["clone", "Clone"] q || !has_key ge.adt_table q
      | _ => true
    match builtin, args with
    | true, [x] => do
      let x ← visit x (some (.TyRef none .Shared u))
      let t ← expr_type (← clone_i ge env x)
      unify_ty t u
      finish (.EMethod x SYM_CLONE [] [] (some [SYM_CLONE])) u
    | _, _ => call (← trait_target ge tr u n own) args
  | .EBuiltin .VecFrom ts [x] => do
    let t ← match ← types ts, want with
      | [t], _ | _, some (.TyLib .Vec t) => pure t
      | _, _ => fresh_ivar .IKGeneral
    let x ← match x.kind with
      | .EArray _ | .ERepeat _ _ => hinted x (some (.TySlice t))
      | _ => hinted x none
    match ← expr_type x with
    | .TyArray u _ => do
      unify_ty u t
      finish (.EBuiltin .VecFrom [t] [x]) (.TyLib .Vec t)
    | u => throw s!"`Vec::from` of a value of type {show_ty u} is not supported"
  | .EBuiltin f ts args => do
    let g ← lift_i (Library.functions.find? (·.call == .Call f)) "a function without a signature"
    call (← library_target g (← types ts)) args
  | .ECtor p ts args => do
    let q ← lift_i p.resolved_path "unresolved constructor"
    let (fs, us, t, vs) ← ctor_i ge q (← types ts)
    guard_i (ctor_pat_shape fs (some (args.map fun _ => .PWild))) "E0061: wrong number of arguments"
    let xs ← arguments_i ge env visit args us t want
    bind_ctor ge q vs true
    finish (.ECtor p vs xs) t
  | .EStruct p ts fs => do
    let q ← lift_i p.resolved_path "unresolved struct"
    let (fields, us, t, vs) ← ctor_i ge q (← types ts)
    match fields with
    | .FNamed gs => do
      let names := gs.map (·.2.1)
      let (fs, base) := match fs.getLast? with
        | some (n, .mk (.ETuple base) _) => if n == BASE_FIELD then (fs.dropLast, base) else (fs, [])
        | _ => (fs, [])
      guard_i (distinct (fs.map (·.1))) "E0062: a field is given twice"
      let given ← fs.mapM fun (n, _) => lift_i ((names.zip us).lookup n)
        s!"E0560: the struct has no field `{symbol_name ge.symbols n}`"
      let missing := (names.zip us).filter fun (n, _) => !(fs.map (·.1)).contains n
      let xs ← arguments_i ge env visit (fs.map (·.2)) given t want
      bind_ctor ge q vs true
      let make := fun fs => Expr.mk (.EStruct p vs fs) (some t)
      match base, missing.head? with
      | [], some (n, _) => throw s!"E0063: missing field `{symbol_name ge.symbols n}`"
      | [], none => return make ((fs.map (·.1)).zip xs)
      | e :: variables, _ => do
        let e ← visit e (some t)
        unify_ty (← expr_type e) t
        return struct_update make t missing ((fs.map (·.1)).zip xs) e variables
    | _ => throw "E0574: not a struct with named fields"
  | .EClosure mv args rt e => closure_i prev ge m env norm mv args rt e want
  | .ECast e raw => do
    let t ← norm raw
    match t with
    | .TyPhantom _ => do
      -- the value `PhantomData`
      guard_i (e.kind == .ELit .LUnit) "E0605: cast to `PhantomData`"
      finish (.ECast (.mk e.kind (some .TyUnit)) t) t
    | .TyInt _ => do cast_i ge env (← visit e (if cast_literal_hint e then some t else none)) t
    | .TyPtr _ _ => do cast_i ge env (← hinted e none) t
    | .TyChar => do
      let u8 := Ty.TyInt .U8
      let x ← visit e (if cast_literal_hint e then some u8 else none)
      let a ← expr_type x
      if a == t then return x
      guard_i (← try_unify a u8) s!"E0604: only `u8` can be cast as `char`, not `{show_ty a}`"
      finish (.ECast (.mk (.ECast x (.TyInt .U32)) (some (.TyInt .U32))) t) t
    | _ =>
      if (callable_ty ge t).isSome then do finish (.ECast (← visit e (some t)) t) t
      else do
        let x ← hinted e none
        match (coerce_i ge env x t).run (← get) with
        | .ok (y, s) => do
          set s
          return y
        | .error _ => do
          let a ← expr_type x
          throw s!"{if t == .TyBool then "E0054" else "E0605"}: cast from {show_ty a} to {show_ty t}"
  | .EIdentity p ts e => do
    let us ← types ts
    guard_i (us.length ≤ 1) "E0107: wrong number of type arguments"
    let t ← match us with
      | [t] => pure t
      | _ => fresh_ivar .IKGeneral
    let xs ← arguments_i ge env visit [e] [t] t want
    finish (.EIdentity p us (← lift_i xs.head? "no argument")) t
  | .EBoxNew p e => do
    let (x, t) ← owned want e .TyBox
    finish (.EBoxNew p x) (.TyBox t)
  | .ERcNew p e => do
    let (x, t) ← owned want e .TyRc
    finish (.ERcNew p x) (.TyRc t)
  | .EBorrow mode e => do
    let x ← hinted e (operand_hint e want)
    borrow_i ge env mode x (← expr_type x)
  | .EAddrOf mode e => do
    let x ← hinted e none
    guard_i (place_expr ge x) "E0745: cannot take the address of a temporary"
    let x ← if mode == .Mut then mutable_place ge .Borrow env (expr_size x) x else pure x
    if mode == .Mut then defer_write .Borrow env x
    finish (.EAddrOf mode x) (.TyPtr mode (← expr_type x))
  | .ETuple es => do
    let xs ← match want with
      | some (.TyTuple ts) =>
        if ts.length == es.length then (es.zip ts).mapM fun (e, t) => visit e (some t) else es.mapM (visit · none)
      | _ => es.mapM (visit · none)
    finish (.ETuple xs) (.TyTuple (← xs.mapM expr_type))
  | .EArray es => do
    let mut hint := element_hint want
    let mut xs := []
    for e in es do
      let x ← visit e hint
      xs := x :: xs
      if hint.isNone then
        let t ← expr_type x
        if t != .TyNever then hint := some t
    let u ← match hint with
      | some u => pure u
      | none => fresh_ivar .IKGeneral
    finish (.EArray xs.reverse) (.TyArray u es.length)
  | .ERepeat e n => do
    let x ← visit e (element_hint want)
    let t ← expr_type x
    if n > 1 then defer_i (.ObCopy t "E0277")
    finish (.ERepeat x n) (.TyArray t n)
  | .EField e f => do
    let x ← expose ge (has_field ge f) (← visit e none)
    let u ← fresh_ivar .IKGeneral
    solve_or_defer ge (.ObField (← expr_type x) f u)
    finish (.EField x f) u
  | .EIndex e i => do
    let x ← expose ge (fun t => (index_ty t).isSome || is_str t) (← visit e none)
    let u ← expr_type x
    let usize := Ty.TyInt .Usize
    match i.kind with
    | .ERange lo hi k => do
      let t ← if is_str u then pure .TyStr
        else do pure (.TySlice (← lift_i (index_ty u) s!"E0608: cannot index into {show_ty u}"))
      let range := EKind.ERange (← opt_i (visit · (some usize)) lo) (← opt_i (visit · (some usize)) hi) k
      finish (.EIndex x (.mk range (some .TyUnit))) t
    | _ => do
      guard_i (!is_str u) "E0277: a string cannot be indexed by an integer"
      let t ← lift_i (index_ty u) s!"E0608: cannot index into {show_ty u}"
      let ix ← hinted i (some usize)
      let v ← expr_type ix
      guard_i (← try_unify v usize) s!"E0277: the type {show_ty u} cannot be indexed by {show_ty v}"
      finish (.EIndex x ix) t
  | .ERange _ _ _ => throw "a range is only supported as an index and in `for`"
  | .EBinOp op l r =>
    if is_logic op then do finish (.EBinOp op (← visit l (some .TyBool)) (← visit r (some .TyBool))) .TyBool
    else do
      let x ← visit l none
      let y ← visit r none
      let (x, y) ← if comparison op then do comparison_operands (ty_size (← expr_type x)) x y
        else do pure (← arithmetic_operand x, ← arithmetic_operand y)
      let a ← expr_type x
      let y ← match a with
        | .TyPtr _ _ => if comparison op then coerce_i ge env y a else pure y
        | _ => pure y
      let b ← expr_type y
      if !comparison op && !(integer_ty a || pending_ty a || a == .TyBool || a == .TyNever) then
        throw s!"E0369: binary operation on {show_ty a} and {show_ty b}"
      if !is_shift op then unify_ty b a
      let t := if comparison op then .TyBool else a
      defer_i (.ObBinOp op a b t)
      finish (.EBinOp op x y) t
  | .EAssign e rhs => do
    let x ← visit e none
    let y ← visit rhs (some (← expr_type x))
    let x ← mutable_place ge .Assign env (expr_size x) x
    defer_write .Assign env x
    finish (.EAssign x y) .TyUnit
  | .EUnOp .OpDeref e => do
    let x ← visit e none
    let t ← expr_type x
    match deref_function ge "deref" t with
    | some p => do return (← call_deref ge .Shared p x t).1
    | none => do
      let u ← fresh_ivar .IKGeneral
      solve_or_defer ge (.ObDeref t u)
      finish (.EUnOp .OpDeref x) u
  | .EAssignOp op e rhs => do
    guard_i (compound_operator op) "not a compound assignment"
    let x ← visit e none
    let t ← expr_type x
    let y ← arithmetic_operand (← hinted rhs (if is_shift op then none else some t))
    let y ← if is_shift op then pure y else coerce_i ge env y t
    let x ← mutable_place ge .Compound env (expr_size x) x
    defer_i (.ObBinOp op t (← expr_type y) t)
    defer_write .Compound env x
    finish (.EAssignOp op x y) .TyUnit
  -- A character is the cast of its number, which is how it is represented.
  | .ELit (.LChar n) => finish (.ECast (.mk (.ELit (.LInt n (some .U32))) (some (.TyInt .U32))) .TyChar) .TyChar
  | .ELit (.LStr _) => finish e.kind (.TyRef none .Shared .TyStr)
  | .ELit (.LByteStr bs) => finish e.kind (.TyRef none .Shared (.TyArray (.TyInt .U8) bs.length))
  | .EBlock b => do
    let (b', t) ← body [] b want
    finish (.EBlock b') t
  | .EUnsafe b => do
    let (b', t) ← body [(UNSAFE_MARK, .AccessShared, .TyUnit)] b want
    finish (.EUnsafe b') t
  | .EIf c b alt => do
    let x ← visit c (some .TyBool)
    let (b', y, t) ← branches [] b alt
    finish (.EIf x b' y) t
  | .EIfLet p e b alt => do
    let x ← visit e none
    let bs ← infer_pattern ge p (← expr_type x)
    let (b', y, t) ← branches bs b alt
    finish (.EIfLet p x b' y) t
  | .EIfLetChain cs b alt => do
    let (ys, env') ← infer_conditions prev ge m ret env cs
    let (b', y, t) ← branches (env'.take (env'.length - env.length)) b alt
    finish (.EIfLetChain ys b' y) t
  | .EMatch e arms => do
    let x ← visit e none
    let t ← expr_type x
    let mut merged := want
    let mut ys := []
    let mut returns := false
    for arm in arms do
      let .mk p g rhs := arm
      let bs ← infer_pattern ge p t
      let sub := prev.infer_node_at ge m (bs ++ env) ret
      let guard ← opt_i (sub · (some .TyBool)) g
      let y ← sub rhs want
      let y ← match want, merged with
        | none, some t => coerce_i ge (bs ++ env) y t
        | _, _ => pure y
      ys := Arm.mk p guard y :: ys
      let u ← expr_type y
      if u != .TyNever then
        returns := true
        if merged.isNone then merged := some u
    finish (.EMatch x ys.reverse) (if returns then merged.getD .TyUnit else .TyNever)
  | .ELoop b => do
    let (b', t) ← loop_i prev ge m env ret none true b want
    finish (.ELoop b') t
  | .EWhile c b => do
    let x ← visit c (some .TyBool)
    let (b', t) ← loop_i prev ge m env ret none false b
    finish (.EWhile x b') t
  | .ELabeled l e => do
    let (node, t) ← match e.kind with
      | .ELoop b => do
        let (b', t) ← loop_i prev ge m env ret (some l) true b want
        pure (EKind.ELoop b', t)
      | .EWhile c b => do
        let x ← visit c (some .TyBool)
        let (b', t) ← loop_i prev ge m env ret (some l) false b
        pure (.EWhile x b', t)
      | .EBlock b => do
        let (b', t) ← labeled_block_i prev ge m env ret l b want
        pure (.EBlock b', t)
      | _ => throw "a label is only supported at a loop or a block"
    finish (.ELabeled l (.mk node (some t))) t
  | .EBreak l value => do
    let (t, valued) ← loop_type env l true
    match value with
    | none => do
      unify_ty .TyUnit t
      finish (.EBreak l none) .TyNever
    | some e => do
      guard_i valued "E0571: `break` with a value in a loop that has none"
      finish (.EBreak l (some (← visit e (some t)))) .TyNever
  | .EContinue l => do
    let _ ← loop_type env l false
    finish (.EContinue l) .TyNever
  | .EReturn value => do
    guard_i (value.isSome || (← current_ty ret) == .TyUnit) "E0069: `return;` in a function that has a result"
    finish (.EReturn (← opt_i (visit · (some ret)) value)) .TyNever
  | _ => mono

def instance_inference (theta : TyContext) (self : Option Ty) : Nat → Inference
  | 0 => no_inference
  | k + 1 =>
    let prev := instance_inference theta self k
    let hinted := instance_node theta self prev
    { infer_hint_at := hinted
      infer_node_at := fun ge m env ret e want => do
        let x ← hinted ge m env ret e want
        match want with
        | none => return x
        | some t => coerce_i ge env x t
      infer_body_at := infer_body_with (fun ge m => norm_i ge m theta self) prev }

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
  | .TyDynFn ts t => .TyDynFn (close_types actual ts) (close_type actual t)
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
      | .EBuiltin g ts es => .EBuiltin g (ts.map f) es
      | _ => node) (ann.map f)

/-- `Clone::clone(&e)` for a type parameter is `e.clone()` if the type has no
implementation that is written. -/
def settle_clone (ge : Genv) (e : Expr) : Expr :=
  match e with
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
      else
        let bound := "E0277: a trait bound is not satisfied"
        match e.kind with
        | .EPath path us =>
          if !us.all ground_type then some "E0282: type annotations needed"
          else match path.resolved_path.bind (function_context ge) with
            | some (scope, m, f) => match type_args f.sig.gparams us with
              | none => some "wrong number of type arguments"
              | some theta => if allowed_signature scope m theta none f.sig then none else some bound
            | none => none
        | .ETraitCall tr a n us _ => if (method_instance ge tr a n us).isSome then none else some bound
        | .EBuiltin _ us _ => if us.all ground_type then none else some "E0282: type annotations needed"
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

def check_instance (original : Genv) (m : PathId) (theta : TyContext) (self : Option Ty) (f : FnDecl) :
    Elab CheckedBody := Except.mapError (name_types original.symbols) do
  let shape := fun (ge : Genv) theta self => (do
    match ← signature_i ge m theta self f.sig with
    | .TyDynFn ts t => return (ts, t)
    | _ => throw "not a function" : Infer (List Ty × Ty))
  let closed := { original with late_types := true, self_type := self.orElse fun _ => original.self_type }
  let ((ts, ret), _) ← (shape closed theta self).run {}
  if elision_fails closed m f.sig then throw "E0106: missing lifetime specifier in the type of the result"
  if !allowed_signature closed m theta self f.sig then throw "E0277: a trait bound of the function is not satisfied"
  -- The body is typed for type parameters of which only the bounds are known.
  let params := theta.map fun (v, _) => (v, opaque_type closed.symbols v)
  let self_type := self.bind (self_written closed m · f)
  let self_param := opaque_type closed.symbols (closed.symbols.size + 1)
  let raw_self := match self_type with
    | some (.Written t _ _) => some t
    | _ => closed.self_type
  let open_self := match self_type with
    | some (.Parameter _) => some self_param
    | some (.Written _ _ _) => none
    | none => self
  let ge := enter_function { closed with self_type := open_self.orElse fun _ => raw_self } m f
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
  let scope := enter_block ge m decl.body
  let some env := (patterns.zip open_ts).mapM fun (p, t) => pattern_types ge p t | throw "unsupported pattern of a parameter"
  let env := env.flatten ++ if f.sig.is_unsafe then [(UNSAFE_MARK, .AccessShared, .TyUnit)] else []
  let (block, s) ← (do
    let (block, t) ← (instance_inference params open_self fuel).infer_body_at scope m env open_ret decl.body (some open_ret)
    coerce_ty t open_ret
    return block : Infer Blk).run {}
  let final ← finish_inference scope s
  let actual := (params.zip theta).map (fun ((_, a), (_, t)) => (a, t)) ++ (self.map (self_param, ·)).toList
  let typed := map_blk (fun e => settle_clone closed (fill_instance (close_type actual ∘ resolve_ivar final) e)) block
  let own := filter_stmts (!is_local_item ·) typed
  let scope := { scope with assumed := [], callables := [], self_type := closed.self_type }
  if let some why := (fold_blk (node_error scope) own).findSome? id then throw why
  if let some why := unsafe_error scope f.sig.is_unsafe own then throw why
  if ground_type (.TyDynFn ts ret) then return ⟨patterns.zip ts, ret, typed⟩ else throw "E0282: type annotations needed"

/-- The function `p` with the type arguments `ts`: the environment its body is
read in, its module, the types of its type parameters, its typed body. -/
def prepare_instance (ge : Genv) (p : PathId) (ts : List Ty) : Elab (Genv × PathId × TyContext × CheckedBody) := do
  let some (scope, m, f) := function_context ge p | throw s!"cannot find function `{show_path ge p}`"
  let some theta := type_args f.sig.gparams ts | throw "wrong number of type arguments"
  let body ← check_instance scope m theta none f
  return (scope, m, theta, body)

/-- The value of a constant, elaborated (`RL_Execute.const_expr`). `scope` is the path
of the constant without its name: a module, or for a constant in a function a place
in `Genv.local_items`. -/
def const_expr (ge : Genv) (scope : PathId) (raw : Ty) (e : Expr) : Elab (Ty × Expr) :=
    Except.mapError (name_types ge.symbols) do
  let declared := (ge.local_items.flatMap fun (_, xs) => xs.map (·.2)).find? (·.dropLast == scope)
  let (ge, m) := (declared.map (item_context ge)).getD (ge, scope)
  let ge := { ge with late_types := true }
  let some t := type_at ge m [] none raw | throw (type_error ge m [] raw)
  let fuel := body_fuel (expr_size e)
  let (x, _) ← (resolve_expr fuel ge m [] e).run 0
  let (y, s) ← ((instance_inference [] none fuel).infer_node_at ge m [] t x (some t)).run {}
  let final ← finish_inference ge s
  let z := map_expr (fill_instance (resolve_ivar final)) y
  if let some why := fold_expr (node_error ge) z then throw why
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
