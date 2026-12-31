import RustLight.Elab.Methods
import RustLight.Elab.Unsafe
import RustLight.Elab.Declarations
import RustLight.Semantics.Capture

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

def index_ty : Ty → Option Ty
  | .TyArray t _ | .TyArrayVar t _ | .TySlice t => some t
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

/-- The type of the field `f` in a value of type `t`, for `offset_of!`. -/
def member_type (ge : Genv) (t : Ty) (f : Member) : Infer Ty := do
  if let .TyAdt ⟨_, some q⟩ _ := t then
    if (ge.adt_table.lookup q).any (· matches .IEnum _ _ _ _ _ _) then throw "E0658: `offset_of!` of an enum is not stable"
  let name := match f with
    | .NamedField n => symbol_name ge.symbols n
    | .TupleIdx i => toString i
  guard_i (has_field ge f t) s!"E0609: no field `{name}` on type {show_ty t}"
  lift_i (project_ty ge t f) "a field without a type"

/-- `bind_callables` for the constructor `p` with the type arguments `us`. -/
def bind_ctor (ge : Genv) (p : PathId) (us : List Ty) (late : Bool) : Infer Unit := do
  let some (owner, _) := ge.ctor_table.lookup p | return
  match ge.adt_table.lookup owner with
  | some (.IStruct _ _ _ gs ws _) | some (.IUnion _ _ _ gs ws _) | some (.IEnum _ _ _ gs ws _) => do
    let env ← lift_i (type_args gs us) "wrong number of type arguments"
    bind_callables ge ge owner.dropLast env gs ws late
  | _ => return

/-- The constructor `p` with the type arguments `ts`, or fresh ones, where a value of type
`want` may be asked for. -/
def ctor_i (ge : Genv) (p : PathId) (ts : List Ty) (want : Option Ty := none) : Infer (Fields × List Ty × Ty × List Ty) := do
  let (owner, fs) ← lift_i (ge.ctor_table.lookup p) "unresolved constructor"
  guard_i (!(field_types fs).any fun t => (type_lifetimes ge owner.dropLast t).any lifetime_missing)
    "E0106: missing lifetime specifier in a field"
  let item ← lift_i (ge.adt_table.lookup owner) "unresolved type"
  let env ← instantiate_i (adt_formals item) ts
  let us := env.map (·.2)
  want.forM (prefer_pointers (.TyAdt ⟨owner, some owner⟩ us))
  bind_ctor ge p us false
  let (_, args, t) ← lift_i (applied_ctor ge p us)
    (((field_types fs).findSome? (length_error ge owner.dropLast (env.map (·.1)))).getD "unsupported constructor")
  return (fs, args, t, us)

/-- `x.expect("..")` and `x.expect_err("..")` for an `Option` or a `Result` of type `t`. It
becomes a `match`, since a `panic!` has a literal for its message. -/
def expect_i (ge : Genv) (x : Expr) (t : Ty) (n : SymId) : List Expr → Option (EKind × Ty)
  | [.mk (.ELit (.LStr bytes)) _] => do
    let .TyAdt ⟨_, some p⟩ us := t | none
    let ctor := fun s => (symbol ge.symbols s).map fun s => (⟨p ++ [s], some (p ++ [s])⟩ : PathRef)
    let result := some p == std_path ge ["result", "Result"]
    let (yes, no, u) ← match symbol_name ge.symbols n, us with
      | "expect", [u] => if some p == std_path ge ["option", "Option"] then some ("Some", "None", u) else none
      | "expect", [u, _] => if result then some ("Ok", "Err", u) else none
      | "expect_err", [_, u] => if result then some ("Err", "Ok", u) else none
      | _, _ => none
    let y := Name.Gen 3
    let x := if result then .mk (.EIdentity [] [t] x) (some t) else x
    return (.EMatch x [.mk (.PCtor (← ctor yes) (some [.PVar .Shared y])) none (.mk (.EVar y) (some u)),
      .mk (.PCtor (← ctor no) (if result then some [.PWild] else none)) none
        (.mk (.EPanic (some ⟨bytes, bytes⟩)) (some .TyNever))], u)
  | _ => none

/-- The function as a value. An `unsafe fn` is a function pointer, since no other
callable is `unsafe`; a function of a trait or of the library is a closure that calls it. An
associated constant is its value. -/
def function_value (target : Target) : Expr :=
  if target.is_value then .mk (target.make []) (some target.ret) else
  match target.value with
  | some f => if target.kind.unsf then
      let u := Ty.TyFn target.kind target.args target.ret
      .mk (.ECast f u) (some u)
    else f
  | none =>
    let params := target.args.zipIdx.map fun (u, i) => (Name.Gen (i + 10), u)
    let node := target.make (params.map fun (x, u) => .mk (.EVar x) (some u))
    let t := match node with
      | .ETraitCall tr t n us _ => callable_type (.TyAdt ⟨tr ++ [n], some (tr ++ [n])⟩ (t :: us)) target.args target.ret
      | _ => .TyDynFn target.args target.ret
    let body := Expr.mk node (some target.ret)
    .mk (.EClosure false (params.map fun (x, u) => (.PVar .Shared x, some u)) (some target.ret) body) (some t)

/-- The value of a path: a function, a constructor, a constant or a static. -/
def path_i (ge : Genv) (path : PathRef) (ts : List Ty) : Infer Expr := do
  let p ← lift_i path.resolved_path "unresolved path"
  let item := fun raw => do
    guard_i ts.isEmpty "E0107: a constant or a static has no type arguments"
    let (scope, m) := item_context ge p
    return Expr.mk (.EPath path []) (some (← lift_i (type_at scope m [] none raw) (type_error scope m [] raw)))
  if (function_context ge p).isSome then do
    let target ← function_target ge path.written_path p ts
    return function_value target
  else if let some (t, _) := ge.const_table.lookup p then item t
  else if let some (_, t, _) := ge.static_table.lookup p then item t
  else do
    let (fs, args, t, us) ← ctor_i ge p ts
    match fs with
    | .FUnit => return .mk (.EPath path us) (some t)
    | .FTuple _ => return .mk (.EPath path us) (some (callable_type (.TyAdt ⟨p, some p⟩ us) args t))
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

/-- A closure, of the type that `code` says. -/
def closure_i (prev : Inference) (ge : Genv) (m : PathId) (env : LocalTypes) (norm : Ty → Infer Ty) (code : Ty) (mv : Bool)
    (args : List (Pat × Option Ty)) (rt : Option Ty) (e : Expr) (want : Option Ty) : Infer Expr := do
  let arg_ty := fun ann => match ann with
    | none => fresh_ivar .IKGeneral
    | some t => norm t
  let ts ← args.mapM fun (_, ann) => arg_ty ann
  let result ← arg_ty rt
  let t := callable_type code ts result
  let wanted := match want with
    | some (.TyDynFn us u) | some (.TyFn _ us u) =>
      let us := callable_args us
      if us.length == ts.length then some (callable_type code us u) else none
    | _ => none
  if wanted.isSome then expect_ty t wanted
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
  let (inside, inner) := enter_block ge m b
  let (b', u) ← prev.infer_body_at inside inner (marks ++ env) ret b (some .TyUnit)
  coerce_ty u .TyUnit
  return (b', if valued && (before || !left (← get)) then .TyNever else t)

/-- A block with a label. -/
def labeled_block_i (prev : Inference) (ge : Genv) (m : PathId) (env : LocalTypes) (ret : Ty) (label : SymId)
    (b : Blk) (want : Option Ty) : Infer (Blk × Ty) := do
  let t ← fresh_ivar .IKGeneral
  if let some u := want then if u != .TyNever then unify_ty t u
  let (inside, inner) := enter_block ge m b
  let (b', u) ← prev.infer_body_at inside inner ((.Raw label, .AccessUninit, t) :: env) ret b (some t)
  let left := (← get).left_loops.any (t == .TyVar ·)
  return (b', if u == .TyNever && !left then .TyNever else t)

def infer_conditions (prev : Inference) (ge : Genv) (m : PathId) (ret : Ty) :
    LocalTypes → List (Option Pat × Expr) → Infer (List (Option Pat × Expr) × LocalTypes)
  | env, [] => return ([], env)
  | env, (p, e) :: cs => do
    let x ← prev.infer_node_at ge m env ret e (if p.isNone then some .TyBool else none)
    let x ← scrutinee_i ge env p.toList x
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
  | _, .TySlice _ | _, .TyStr | _, .TyLib .Cell (.TySlice _) | .EVar _, _ | .EField _ _, _ | .EIndex _ _, _ | .EUnOp .OpDeref _, _ | .EPath _ _, _ => none
  | _, _ => some t

def element_hint : Option Ty → Option Ty
  | some (.TyArray t _) | some (.TySlice t) => some t
  | _ => none

/-- A number of type `a` is always one of type `b`, and `From` says so. -/
def always_fits (a b : IntTy) : Bool :=
  let sized := fun i => i != IntTy.Usize && i != .Isize
  let (m, n) := (int_ty_bits a, int_ty_bits b)
  a == b || (sized a && (sized b || m ≤ 16) && match signed_int_ty a, signed_int_ty b with
    | false, true => m < n && (sized b || m < 16)
    | true, false => false
    | _, _ => m < n)

/-- The value `x` of type `a` as one of type `t`, by the one function in this module of the library that
takes the one and gives the other. `why`: there is none. -/
def conversion_i (ge : Genv) (module : String) (x : Expr) (a t : Ty) (why : String) : Infer Expr := do
  let functions := (ge.fn_table.map (·.1)).filter fun p => std_path ge [module] == some p.dropLast
  let call := fun p => (do
    let target ← function_target ge p p []
    if !(← try_unify target.ret t) || !(← try_unify (target.args.headD .TyUnit) a) then return none
    -- A bound that is not satisfied leaves the others.
    let bounds := do
      let (scope, m, f) ← function_context ge p
      let .mk (.EPath _ us) _ ← target.value | none
      return (scope, m, f, us)
    let some (scope, m, f, us) := bounds | return none
    let us ← us.mapM current_ty
    let known := (type_args f.sig.gparams us).all fun theta => allowed_signature scope m theta none f.sig
    return if us.all ground_type && !known then none else some target
      : Infer (Option Target))
  let s ← get
  let fits ← functions.filterM fun p => do
    set s
    return (← call p).isSome
  set s
  match fits with
  | [p] => do
    let target ← lift_i (← call p) "no conversion"
    target.settle
    return .mk (target.make [x]) (some target.ret)
  | [] => throw why
  | _ => throw "E0282: type annotations needed"

/-- The value `x` as one of type `t`, by an implementation of `From`; `t` may not be known to
its end. -/
def convert_i (ge : Genv) (x : Expr) (t : Ty) : Infer Expr := do
  let t ← current_ty t
  let a ← match t, ← expr_type x with
    -- The conversion does not tell the type of a literal, unless there is only one.
    | .TyInt i, .TyVar v => do
      guard_i (kind_of (← get) v == some .IKInt) "E0283: type annotations needed"
      let j := if i == .U8 || i == .I8 then i else .I32
      unify_ty (.TyVar v) (.TyInt j)
      pure (Ty.TyInt j)
    | _, a => pure a
  if a == t then return x
  match a, t with
  | _, .TyVar _ => throw "E0283: type annotations needed"
  | .TyInt i, .TyInt j => do
    guard_i (always_fits i j) s!"E0277: `From<{show_ty a}>` is not implemented for {show_ty t}"
    return .mk (.ECast x t) (some t)
  | .TyBool, .TyInt _ | .TyChar, .TyInt .U32 | .TyChar, .TyInt .U64 | .TyChar, .TyInt .U128 => return .mk (.ECast x t) (some t)
  | .TyInt .U8, .TyChar => return .mk (.ECast (.mk (.ECast x (.TyInt .U32)) (some (.TyInt .U32))) t) (some t)
  | _, _ => conversion_i ge "convert" x a t s!"E0277: `From<{show_ty a}>` is not implemented for {show_ty t}"

/-- `t::from(x)`, where a value of type `want` may be asked for. -/
def from_i (ge : Genv) (x : Expr) (t : Ty) (want : Option Ty) : Infer Expr := do
  let s ← get
  if let some w := want then
    if ← try_unify t w then
      match (convert_i ge x t).run (← get) with
      | .ok (y, s) => do
        set s
        return y
      | .error _ => set s
  convert_i ge x t

/-- The type `Result<t, e>` -/
def result_type (ge : Genv) (t e : Ty) : Option Ty := (std_path ge ["result", "Result"]).map fun p => .TyAdt ⟨p, some p⟩ [t, e]

/-- The value `x` as a `Result` of type `t`, by an implementation of `TryFrom`. -/
def try_convert_i (ge : Genv) (env : LocalTypes) (x : Expr) (t : Ty) : Infer Expr := do
  let t ← current_ty t
  let error ← fresh_ivar .IKGeneral
  let result ← lift_i (result_type ge t error) "cannot find `Result`"
  -- The method borrows a slice.
  let x ← match ← expr_type x with
    | .TySlice u => borrow_i ge env .Shared x (.TySlice u)
    | _ => pure x
  let a ← expr_type x
  let why := s!"E0277: `TryFrom<{show_ty a}>` is not implemented for {show_ty t}"
  let integer := fun i j => (do
    let p ← lift_i (std_path ge ["try_from_int", if always_fits i j then "always" else "checked"]) "cannot find the conversion"
    let target ← function_target ge p p [.TyInt i, t]
    return .mk (target.make [x]) (some target.ret) : Infer Expr)
  match a, t with
  | _, .TyVar _ => throw "E0283: type annotations needed"
  | .TyInt i, .TyInt j => integer i j
  | .TyVar _, .TyInt j => do
    -- A literal
    unify_ty a (.TyInt .I32)
    integer .I32 j
  | .TyRef _ _ (.TySlice _), .TyArray _ _ | .TyRef _ _ (.TySlice _), .TyRef _ _ (.TyArray _ _)
  | .TyLib .Vec _, .TyArray _ _ | .TyBox (.TySlice _), .TyBox (.TyArray _ _) => conversion_i ge "try_from" x a result why
  | _, _ => throw why

/-- `x.try_into()`, whose result decides which function it is. -/
def is_try_into (ge : Genv) (e : Expr) : Bool :=
  match e.kind with
  | .EMethod _ n [] [] _ => symbol_name ge.symbols n == "try_into"
  | _ => false

/-- The type that `e` has to have so that its `Ok` or `Some` has a `t`, if that decides a `try_into`:
`e` is `x.try_into()`, `x.try_into().ok()` or `x.try_into().map_err(..)`. -/
def try_into_type (ge : Genv) (e : Expr) (t : Ty) : Infer (Option Ty) := do
  let result := do return result_type ge t (← fresh_ivar .IKGeneral)
  if is_try_into ge e then result
  else match e.kind with
    | .EMethod x n _ _ _ =>
      if !is_try_into ge x then return none
      else match symbol_name ge.symbols n with
        | "ok" => return (std_path ge ["option", "Option"]).map fun p => .TyAdt ⟨p, some p⟩ [t]
        | "map_err" | "or_else" => result
        | _ => return none
    | _ => return none

/-- What `x` in `x.n(..)` has to be for a result of type `want`, if that decides a `try_into`. -/
def try_into_want (ge : Genv) (x : Expr) (n : SymId) (want : Option Ty) : Infer (Option Ty) := do
  let some w := want | return none
  let name := symbol_name ge.symbols n
  if name.startsWith "unwrap" || name == "expect" then try_into_type ge x w
  else match w with
    | .TyAdt _ (t :: _) => if ["ok", "map_err", "or_else"].contains name then try_into_type ge x t else return none
    | _ => return none

/-- `x?` in a function that returns a `ret`:

    match identity(x) { Some(v) => v, None => return None }
    match identity(x) { Ok(v) => v, Err(e) => return Err(From::from(e)) } -/
def try_i (ge : Genv) (x : Expr) (ret : Ty) : Infer (EKind × Ty) := do
  let t ← expr_type x
  let ret ← current_ty ret
  let fails := fun (_ : Unit) => s!"E0277: the `?` operator on {show_ty t} in a function that returns {show_ty ret}"
  let .TyAdt ⟨_, some p⟩ us := t | throw (if t matches .TyVar _ then "E0282: type annotations needed" else fails ())
  let ctor := fun s => (do
    let s ← lift_i (symbol ge.symbols s) "cannot find a constructor of the library"
    return (⟨p ++ [s], some (p ++ [s])⟩ : PathRef) : Infer PathRef)
  let v := Name.Gen 3
  let var := fun u => Expr.mk (.EVar v) (some u)
  let arm := fun c ps e => Arm.mk (.PCtor c ps) none e
  let leave := fun e => Expr.mk (.EReturn (some e)) (some .TyNever)
  let x := Expr.mk (.EIdentity [] [t] x) (some t)
  let other ← us.mapM fun _ => fresh_ivar .IKGeneral
  let result := Ty.TyAdt ⟨p, some p⟩ other
  -- The other arm does not return.
  if let some (.TyVar w) := us.head? then modify fun s => { s with diverging := w :: s.diverging }
  if std_path ge ["option", "Option"] == some p then do
    guard_i (← try_unify result ret) (fails ())
    let none_ ← ctor "None"
    return (.EMatch x [arm (← ctor "Some") (some [.PVar .Shared v]) (var (us.headD .TyUnit)),
      arm none_ none (leave (.mk (.EPath none_ other) (some result)))], us.headD .TyUnit)
  else if std_path ge ["result", "Result"] == some p then do
    let [a, b] := us | throw (fails ())
    let [_, c] := other | throw (fails ())
    guard_i (← try_unify result ret) (fails ())
    let err ← ctor "Err"
    let e ← convert_i ge (var b) c
    return (.EMatch x [arm (← ctor "Ok") (some [.PVar .Shared v]) (var a),
      arm err (some [.PVar .Shared v]) (leave (.mk (.ECtor err other [e]) (some result)))], a)
  else throw (fails ())

/-- `Vec::from(x)` for a `Vec` of `t` -/
def vec_from_i (ge : Genv) (env : LocalTypes) (x : Expr) (t : Ty) : Infer Expr := do
  let through := fun name (a : Ty) (x : Expr) => (do
    let p ← lift_i (std_path ge ["slice", name]) "cannot find the function"
    unify_ty a t
    let target ← function_target ge p p [t]
    return .mk (target.make [x]) (some target.ret) : Infer Expr)
  match ← expr_type x with
  | .TyArray u _ => do
    unify_ty u t
    return .mk (.EBuiltin .VecFrom [t] [x]) (some (.TyLib .Vec t))
  | .TyBox (.TySlice a) => through "into_vec" a x
  | .TyRef _ _ (.TySlice a) | .TyRef _ _ (.TyArray a _) => do
    through "to_vec" a (← coerce_i ge env x (.TyRef none .Shared (.TySlice a)))
  | _ => convert_i ge x (.TyLib .Vec t)

/-- Values of the type are compared by an operation, not by a function. -/
def compared_directly (s : IState) : Ty → Bool
  | .TyInt _ | .TyBool | .TyChar | .TyNever | .TyPtr _ _ | .TyFn _ _ _ | .TyLib .NonNull _ => true
  | .TyVar v => kind_of s v == some .IKInt
  | _ => false

/-- `x == y` or `x != y` as a call: of an implementation of `PartialEq`, or of a function that compares
slices or strings, which may have other types than each other. `none`: the values are compared directly, or a type is not known. -/
def equality_i (ge : Genv) (env : LocalTypes) (op : Bop) (x y : Expr) : Infer (Option Expr) := do
  let a ← expr_type x
  let b ← expr_type y
  let s ← get
  let direct := compared_directly s
  if direct a then
    guard_i (direct b || b matches .TyVar _) s!"E0277: `PartialEq<{show_ty b}>` is not implemented for {show_ty a}"
    return none
  if a matches .TyVar _ then return none
  let tr ← lift_i (std_path ge ["cmp", "PartialEq"]) "cannot find `PartialEq`"
  let holds := fun a b => (do
    let a ← current_ty a
    let b ← current_ty b
    match equality_goals ge tr (ty_size a + ty_size b) a b with
    | none => return false
    | some goals => return admissible ge (some (goals.filter (ground_type ·.2))) : Infer Bool)
  if let .TyAdt ⟨_, some p⟩ _ := a then
    guard_i ((ge.impl_table.filter fun (m, i) => match i with
      | .IImpl _ _ (some name) head _ _ => impl_owner ge m head == some p && lookup_item ge ge.trait_table m name == some tr
      | _ => false).length ≤ 1) s!"E0119: conflicting implementations of `PartialEq` for {show_ty a}"
  guard_i (← holds a a) s!"E0369: binary operation on {show_ty a}"
  let sequences := compared_sequences a b
  let strings := compared_strings (is_string ge) a b
  match sequences with
  | some (t, u) => let _ ← try_unify t u
  | none =>
    if !strings && !(a matches .TyRef _ _ _ | .TyStr | .TySlice _ | .TyArray _ _ | .TyLib .Vec _) && !is_string ge a then
      require_fit (← try_unify b a) b a
  guard_i (!direct b && (← holds a b)) s!"E0277: `PartialEq<{show_ty b}>` is not implemented for {show_ty a}"
  let negated := fun e => if op == .OpEq then e else Expr.mk (.EUnOp .OpNot e) (some .TyBool)
  let call := fun name us xs => (do
    let p ← lift_i (std_path ge ["cmp", name]) s!"cannot find `cmp::{name}`"
    let g ← function_target ge p p us
    return some (negated (.mk (g.make xs) (some g.ret))) : Infer (Option Expr))
  let view := fun e t u => (do coerce_i ge env (← borrow_i ge env .Shared e t) (.TyRef none .Shared u) : Infer Expr)
  if let some (t, u) := sequences then
    let xs := [← view x a (.TySlice t), ← view y b (.TySlice u)]
    let t ← current_ty t
    let u ← current_ty u
    return ← match t with
      | .TyBool => call "numbers_as" [t, .TyInt .U8] xs
      | .TyChar => call "numbers_as" [t, .TyInt .U32] xs
      | _ => if t == u && t matches .TyInt _ | .TyVar _ then call "numbers" [t] xs else call "slices" [t, u] xs
  if strings then return ← call "strings" [] [← view x a .TyStr, ← view y b .TyStr]
  let n ← lift_i (symbol ge.symbols (if op == .OpEq then "eq" else "ne")) "cannot find `eq`"
  let g ← trait_target ge tr a n []
  return some (.mk (g.make [← borrow_i ge env .Shared x a, ← borrow_i ge env .Shared y b]) (some .TyBool))

/-- `x < y` and the like for values of one type that are not compared directly, by its `PartialOrd`. -/
def order_i (ge : Genv) (env : LocalTypes) (name : String) (x y : Expr) : Infer (Option Expr) := do
  let a ← expr_type x
  let b ← expr_type y
  let s ← get
  if compared_directly s a then
    guard_i (compared_directly s b || b matches .TyVar _) s!"E0277: `PartialOrd<{show_ty b}>` is not implemented for {show_ty a}"
    return none
  if a matches .TyVar _ then return none
  let tr ← lift_i (std_path ge ["cmp", "PartialOrd"]) "cannot find `PartialOrd`"
  let known := fun t => admissible ge ((equality_goals ge tr (2 * ty_size t) t t).map (·.filter (ground_type ·.2)))
  guard_i ((← has_impl ge tr a) && known a) s!"E0369: binary operation on {show_ty a}"
  require_fit (← try_unify b a) b a
  let t ← current_ty a
  guard_i (known t) s!"E0369: binary operation on {show_ty t}"
  let g ← trait_target ge tr a (← lift_i (symbol ge.symbols name) "cannot find the comparison") []
  return some (.mk (g.make [← borrow_i ge env .Shared x a, ← borrow_i ge env .Shared y b]) (some .TyBool))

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
  let body := fun bs b expected =>
    let (ge, m) := enter_block ge m b
    prev.infer_body_at ge m (bs ++ env) ret b expected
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
      let x ← lift_i xs.head? "no argument"
      match x.kind, ← current_ty t with
      -- A callable is stored as what it is, and then the pointer to it becomes one to the `dyn Fn`.
      | .ECast y _, .TyDynFn ts _ => do
        let u ← expr_type y
        if (callable_code ts).isNone && u matches .TyDynFn (.TyCode _ :: _) _ then return (y, u) else return (x, t)
      | _, _ => return (x, t) : Infer (Expr × Ty))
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
        | none => return (b', some (← coerce_branch ge env (← visit e none) t), t) : Infer (Blk × Option Expr × Ty))
  -- Branches that end with different functions have a function pointer in common.
  let joined := fun (node : EKind) (t : Ty) (ends : List Expr) => (do
    let e ← finish node t
    let last := fun (e : Expr) => match e.kind with
      | .EBlock b => b.tail.getD e
      | _ => e
    match want, common_pointer ge (ends.map last) with
    | none, some u => coerce_i ge env e u
    | _, _ => return e : Infer Expr)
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
      return function_value target
  | .ECall f own args => do
    let first := do expr_type (← hinted (← lift_i args.head? "E0061: wrong number of arguments") none)
    let function := fun (path : PathRef) ts => (do
      let some p := path.resolved_path | return none
      if (function_context ge p).isNone then return none
      if let some target := ← version_target ge path.written_path p (← types ts) first then return some target
      return some (← function_target ge path.written_path p (← types ts) none none want) : Infer (Option Target))
    -- `T::from(x)` for a type of the library
    let converted : Option Ty ← match f.kind, args with
      | .EAssocPath p ts n, [_] => do
        if symbol_name ge.symbols n != "from" || !(traits_with ge n false).isEmpty then pure none
        else
          let t ← path_type_i ge m theta self p.written_path (← types ts)
          pure (if ((type_owner ge t).bind (below_std ge.symbols)).isSome then some t else none)
      | .EPath p [], [_] =>
        if p.resolved_path.isSome && p.resolved_path == std_path ge ["string", "String", "from"] then
          pure ((std_path ge ["string", "String"]).map fun q => .TyAdt ⟨q, some q⟩ [])
        else pure none
      | _, _ => pure none
    if let (some t, [x]) := (converted, args) then return ← from_i ge (← hinted x none) t want
    -- `T::try_from(x)` for such a type or one of the compiler
    if let (.EAssocPath p ts n, [x]) := (f.kind, args) then
      if symbol_name ge.symbols n == "try_from" && (traits_with ge n false).isEmpty then
        let t ← path_type_i ge m theta self p.written_path (← types ts)
        if t matches .TyInt _ | .TyArray _ _ | .TyRef _ _ _ | .TyBox _ then
          let x ← hinted x none
          let x ← match ← expr_type x with
            | .TyRef _ m (.TyArray u _) | .TyRef _ m (.TyLib .Vec u) => coerce_i ge env x (.TyRef none m (.TySlice u))
            | _ => pure x
          return ← try_convert_i ge env x t
    let target ← match f.kind with
      | .EAssocPath p ts n => do
        let (us, own) := (← types ts, ← types own)
        let owner := type_owner ge (← path_type_i ge m theta self p.written_path us)
        match ← version_target ge (p.written_path ++ [n]) (owner.getD [] ++ [n]) own first with
        | some target => pure (some target)
        | none => pure (some (← assoc_target ge m theta self p.written_path us n own want))
      | .EVar (.Global s p) => function ⟨[s], some p⟩ []
      | .EPath p ts => function p ts
      | _ => pure none
    match target.filter (!·.is_value) with
    | some t => call t args
    | none => do
      let g ← visit f none
      if let .EVar x := g.kind then modify fun s => { s with closure_calls := (env, x) :: s.closure_calls }
      let u ← expr_type g
      -- What is called may be behind a guard or a pointer of the crate.
      let steps ← if (callable_ty ge u).isSome then pure [] else deref_steps ge g u
      let inner := steps.find? fun (_, t) => (callable_ty ge t).isSome
      let (g, u) := inner.getD (g, u)
      let kind := if called_once ge u then "FnOnce" else if inner.isSome && called_mut u then "FnMut"
        else ((ge.callables.lookup u).map (·.1)).getD ""
      -- `call_mut(&mut g, ..)` and `call_once(g, ..)`: the type of `g` does not tell which.
      let g ← match kind with
        | "FnMut" => borrow_i ge env .Mut g u
        | "FnOnce" => pure (Expr.mk (.EIdentity [] [u] g) (some u))
        | _ => pure g
      let (ts, t) ← lift_i (callable_ty ge u) s!"E0618: expected function, found {show_ty u}"
      let code := match g.kind, u with
        | .EPath _ _, _ | _, .TyFn _ _ _ => "E0061"
        | _, _ => "E0057"
      let xs ← arguments_i ge env visit args ts t want code
      finish (.ECall g [] xs) t
  | .EMethod x n ts args target => do
    let x ← hinted x (← try_into_want ge x n want)
    let inherent := match ← expr_type x with
      | .TyVar _ => false
      | t => has_inherent_clone ge t
    if n == SYM_CLONE && ts.isEmpty && args.isEmpty && !inherent then clone_i ge env x
    else if let some (node, u) := expect_i ge x (← expr_type x) n args then finish node u
    else if target == some [] then do
      let t ← expr_type x
      let s ← get
      let unknown : Bool := match t with
        | .TyVar v => kind_of s v != some .IKInt
        | _ => false
      let x ← into_iter_i ge env x
      lift_i x (if unknown then "E0282: type annotations needed" else s!"E0277: {show_ty t} is not an iterator")
    else if symbol_name ge.symbols n == "into" && ts.isEmpty && args.isEmpty then do
      -- The type may have a method of this name itself.
      match (method_i ge env visit x n [] [] want).run (← get), want with
      | .ok (y, s), _ => do
        set s
        return y
      | .error _, some (.TyLib .Vec t) => vec_from_i ge env x t
      | .error _, _ => convert_i ge x (← lift_i want "E0283: type annotations needed")
    else if symbol_name ge.symbols n == "try_into" && ts.isEmpty && args.isEmpty then do
      match (method_i ge env visit x n [] [] want).run (← get), want with
      | .ok (y, s), _ => do
        set s
        return y
      | .error _, some (.TyAdt _ [t, _]) => try_convert_i ge env x t
      | .error _, _ => throw "E0283: type annotations needed"
    else if let ([y], some op) := (args, [("eq", Bop.OpEq), ("ne", .OpNe)].lookup (symbol_name ge.symbols n)) then do
      let s ← get
      match (method_i ge env visit x n (← types ts) args want).run s with
      | .ok (z, s) => do
        set s
        return z
      | .error e => do
        -- `x.eq(y)` for operands of two types
        let some z ← (do
            let y ← visit y none
            let .TyRef _ _ b ← expr_type y | return none
            let x := match ← expr_type x with
              | .TyRef _ _ a => deref_expr x a
              | _ => x
            equality_i ge env op x (deref_expr y b) : Infer (Option Expr)) | throw e
        return z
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
    | _, _ => do
      let target ← trait_target ge tr u n own
      if target.is_value then visit (.mk (.ECall (.mk (.ETraitPath tr raw n own) none) [] args) none) want
      else call target args
  | .ETraitPath tr raw n own => do
    let target ← trait_target ge tr (← norm raw) n (← types own)
    guard_i (!(target.is_value && raw == .TyInfer)) "E0790: a constant of a trait without the type that implements it"
    return function_value target
  | .EBuiltin .VecFrom ts [x] => do
    let t ← match ← types ts, want with
      | [t], _ | _, some (.TyLib .Vec t) => pure t
      | _, _ => fresh_ivar .IKGeneral
    let x ← match x.kind with
      | .EArray _ | .ERepeat _ _ => hinted x (some (.TySlice t))
      | _ => hinted x none
    vec_from_i ge env x t
  -- It takes a `&mut`, or a `&`.
  | .EBuiltin .NonNullFrom ts [x] => do
    let t ← match ← types ts with
      | [t] => pure t
      | _ => fresh_ivar .IKGeneral
    let x ← hinted x none
    match ← expr_type x with
    | .TyRef _ .Shared u => do
      unify_ty u t
      finish (.EBuiltin .NonNullFromRef [t] [x]) (.TyLib .NonNull t)
    | u => do
      unify_ty u (.TyRef none .Mut t)
      finish (.EBuiltin .NonNullFrom [t] [x]) (.TyLib .NonNull t)
  | .EBuiltin f ts args => do
    let g ← lift_i (Library.functions.find? (·.call == .Call f)) "a function without a signature"
    call (← library_target g (← types ts)) args
  | .ECtor p ts args => do
    let q ← lift_i p.resolved_path "unresolved constructor"
    let (fs, us, t, vs) ← ctor_i ge q (← types ts) want
    guard_i (ctor_pat_shape fs (some (args.map fun _ => .PWild))) "E0061: wrong number of arguments"
    let xs ← arguments_i ge env visit args us t want
    bind_ctor ge q vs true
    finish (.ECtor p vs xs) t
  | .EStruct p ts fs => do
    let q ← lift_i p.resolved_path "unresolved struct"
    let (fields, us, t, vs) ← ctor_i ge q (← types ts) want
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
      if is_union ge q then
        guard_i (xs.length == 1) "E0784: a union expression has exactly one field"
        guard_i base.isEmpty "E0436: functional record update syntax requires a struct"
        return make ((fs.map (·.1)).zip xs)
      match base, missing.head? with
      | [], some (n, _) => throw s!"E0063: missing field `{symbol_name ge.symbols n}`"
      | [], none => return make ((fs.map (·.1)).zip xs)
      | e :: variables, _ => do
        let e ← visit e (some t)
        unify_ty (← expr_type e) t
        return struct_update make t missing ((fs.map (·.1)).zip xs) e variables
    | _ => throw "E0574: not a struct with named fields"
  | .EClosure mv args rt body => do
    let code ← match typeof_expr e with
      | some (.TyConst n) => pure (closure_type_code n (theta.map (·.2) ++ self.toList))
      | _ => fresh_ivar .IKGeneral
    closure_i prev ge m env norm code mv args rt body want
  | .ECast e raw => do
    let t ← norm raw
    match t with
    | .TyPhantom _ => do
      -- the value `PhantomData`
      guard_i (e.kind == .ELit .LUnit) "E0605: cast to `PhantomData`"
      finish (.ECast (.mk e.kind (some .TyUnit)) t) t
    | .TyInt _ => do cast_i ge env (← visit e (if cast_literal_hint e then some t else none)) t
    | .TyPtr _ u => do
      -- `x as *mut _`: the type that is expected here says what `_` is.
      if let some (.TyPtr _ v) := want then
        if pending_ty (← current_ty u) then let _ ← try_unify u v
      cast_i ge env (← hinted e none) t
    | .TyChar => do
      let u8 := Ty.TyInt .U8
      let x ← visit e (if cast_literal_hint e then some u8 else none)
      let a ← expr_type x
      if a == t then return x
      guard_i (← try_unify a u8) s!"E0604: only `u8` can be cast as `char`, not `{show_ty a}`"
      finish (.ECast (.mk (.ECast x (.TyInt .U32)) (some (.TyInt .U32))) t) t
    | _ =>
      let pointer := t matches .TyFn _ _ _
      if (callable_ty ge t).isSome && !pointer then do finish (.ECast (← visit e (some t)) t) t
      else do
        let x ← hinted e (if pointer then some t else none)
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
      let x ← match element_hint want, hint with
        | none, some t => if one_callable t then do coerce_branch ge env (← hinted e none) t else visit e hint
        | _, _ => visit e hint
      xs := x :: xs
      if hint.isNone then
        let t ← expr_type x
        if t != .TyNever then hint := some t
    if let (none, some u) := (element_hint want, common_pointer ge xs) then
      xs ← xs.mapM (coerce_i ge env · u)
      hint := some u
    let u ← match hint with
      | some u => pure u
      | none => fresh_ivar .IKGeneral
    finish (.EArray xs.reverse) (.TyArray u es.length)
  | .ERepeat e n => do
    let x ← visit e (element_hint want)
    let t ← expr_type x
    -- A constant is evaluated for each element, which need not be `Copy`.
    let x := if constant_call ge x.kind && !(t matches .TyInt _ | .TyBool | .TyChar) then
      .mk (.EConst (.mk [] (some x))) (some t) else x
    if n > 1 && !(x.kind matches .EConst _) then defer_i (.ObCopy t "E0277")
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
      let ix ← hinted i (some usize)
      let v ← expr_type ix
      if let some (kind, start, _) := range_type ge v then
        guard_i (!(kind == .Closed && start)) "an index of type `RangeInclusive` is not supported"
        let t ← if is_str u then pure .TyStr
          else do pure (.TySlice (← lift_i (index_ty u) s!"E0608: cannot index into {show_ty u}"))
        let _ ← range_of_usize v s!"E0277: the type {show_ty u} cannot be indexed by {show_ty v}"
        return ← finish (.EIndex x ix) t
      guard_i (!is_str u) "E0277: a string cannot be indexed by an integer"
      let t ← lift_i (index_ty u) s!"E0608: cannot index into {show_ty u}"
      guard_i (← try_unify v usize) s!"E0277: the type {show_ty u} cannot be indexed by {show_ty v}"
      finish (.EIndex x ix) t
  | .ERange lo hi k => do
    let (name, fields) := range_struct lo hi k
    let p ← lift_i (std_path ge ["ops", name]) "cannot find the type of a range"
    let fs ← fields.mapM fun (f, x) => do return (← lift_i (symbol ge.symbols f) "cannot find a field of a range", x)
    visit (.mk (.EStruct ⟨p, some p⟩ [] fs) none) want
  | .EBinOp op l r =>
    if is_logic op then do finish (.EBinOp op (← visit l (some .TyBool)) (← visit r (some .TyBool))) .TyBool
    else do
      let x ← visit l none
      let y ← visit r none
      let (x, y) ← if comparison op then comparison_operands (ty_size (← expr_type x)) x y
        else do pure (← arithmetic_operand x, ← arithmetic_operand y)
      if op == .OpEq || op == .OpNe then
        if let some e ← equality_i ge env op x y then return e
      if let some name := [(Bop.OpLt, "lt"), (.OpLe, "le"), (.OpGt, "gt"), (.OpGe, "ge")].lookup op then
        if let some e ← order_i ge env name x y then return e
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
  | .EConst b => do
    let (b', t) ← body [] b want
    finish (.EConst b') t
  | .EUnsafe b => do
    let (b', t) ← body [(UNSAFE_MARK, .AccessShared, .TyUnit)] b want
    finish (.EUnsafe b') t
  | .EIf c b alt => do
    let x ← visit c (some .TyBool)
    let (b', y, t) ← branches [] b alt
    joined (.EIf x b' y) t (b'.tail.toList ++ y.toList)
  | .EIfLet p e b alt => do
    let x ← scrutinee_i ge env [p] (← visit e none)
    let bs ← infer_pattern ge p (← expr_type x)
    let (b', y, t) ← branches bs b alt
    joined (.EIfLet p x b' y) t (b'.tail.toList ++ y.toList)
  | .EIfLetChain cs b alt => do
    let (ys, env') ← infer_conditions prev ge m ret env cs
    let (b', y, t) ← branches (env'.take (env'.length - env.length)) b alt
    finish (.EIfLetChain ys b' y) t
  | .EMatch e arms => do
    let x ← scrutinee_i ge env (arms.map fun | .mk p _ _ => p) (← visit e none)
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
        | none, some t => coerce_branch ge (bs ++ env) y t
        | _, _ => pure y
      ys := Arm.mk p guard y :: ys
      let u ← expr_type y
      if u != .TyNever then
        returns := true
        if merged.isNone then merged := some u
    joined (.EMatch x ys.reverse) (if returns then merged.getD .TyUnit else .TyNever) (ys.map fun | .mk _ _ e => e)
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
  | .EOffsetOf raw fs => do
    let t ← norm raw
    let _ ← fs.foldlM (member_type ge) t
    finish (.EOffsetOf t fs) (.TyInt .Usize)
  | .EReturn value => do
    guard_i (value.isSome || (← current_ty ret) == .TyUnit) "E0069: `return;` in a function that has a result"
    finish (.EReturn (← opt_i (visit · (some ret)) value)) .TyNever
  | .ETry e => do
    let hint ← match want with
      | some t => try_into_type ge e t
      | none => pure none
    let (node, t) ← try_i ge (← hinted e hint) ret
    finish node t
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
      infer_body_at := infer_body_with (fun ge m => norm_i ge m theta self) scrutinee_i prev }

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

/-- The value of a constant in the module `m`, elaborated (`RL_Execute.const_expr`). -/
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
