import RustLight.Elab.Unify

/-!
# Type inference

The third part of `theories/elab/RL_Typing.thy`: every expression gets a type. The rules here are those
for all functions; those for the rest of the language are in `Elab/InferInstance.lean`.

Borrows, moves, lifetimes and initialisation are not looked at here, but in `BorrowCheck/`.
-/

namespace RustLight

/-! ## Inference -/

def infer_int (neg : Bool) (n : Int) (suffix : Option IntTy) : Infer Ty := do
  let t ← match suffix with
    | none => fresh_ivar .IKInt
    | some i => pure (.TyInt i)
  defer_i (.ObLitRange neg n suffix t)
  return t

def infer_lit : Lit → Infer Ty
  | .LInt n suffix => infer_int false n suffix
  | l => lift_i (lit_type none l) "a literal of an unsupported type"

/-- `norm` reads a type that is written in the pattern. -/
def infer_pat (norm : Ty → Infer Ty) : Nat → Genv → Option Mut → Pat → Ty → Infer LocalTypes
  | 0, _, _, _, _ => throw "fuel"
  | k + 1, ge, mode0, p, t => do
    let sub := infer_pat norm k ge mode0
    let many := fun (ps : List Pat) (ts : List Ty) => do
      guard_i (ps.length == ts.length) "E0308: wrong number of patterns"
      return ((← (ps.zip ts).mapM fun (q, u) => sub q u).flatten : LocalTypes)
    let ctor := fun (path : PathRef) => do
      let q ← lift_i path.resolved_path "unresolved constructor"
      lift_i (ctor_for ge q (← current_ty t)) "E0308: the pattern is not for a value of this type"
    let actual ← current_ty t
    -- Since edition 2024 what looks through a reference has only plain variables in it.
    let plain : Bool := match p with
      | .PVar .Mut _ | .PAt .Mut _ _ | .PByRef _ _ | .PRef _ _ | .PSlice _ (some (some _, .Mut)) _ => false
      | _ => true
    guard_i (!ge.late_types || mode0.isNone || plain)
      "binding mode: `mut`, `ref` and `&` may only be written when the default binding mode is `move`"
    if structural_pat p && is_ref actual then match actual with
      | .TyRef _ m u => infer_pat norm k ge (adjust_binding mode0 m) p u
      | _ => throw "unreachable"
    else match p with
    | .PWild => return []
    | .PVar mode (.Local s uid) => return [(.Local s uid, binding_access_of mode, binding_ty mode0 t)]
    | .PByRef mode (.Local s uid) => return [(.Local s uid, .AccessShared, .TyRef none mode t)]
    | .PAt mode (.Local s uid) q =>
      return (.Local s uid, binding_access_of mode, binding_ty mode0 t) :: (← sub q t)
    | .PLit l => do
      unify_ty (← infer_lit l) t
      return []
    | .PRef mode q => do
      let u ← fresh_ivar .IKGeneral
      unify_ty t (.TyRef none mode u)
      sub q u
    | .PTuple ps => do
      let ts ← ps.mapM fun _ => fresh_ivar .IKGeneral
      unify_ty t (.TyTuple ts)
      many ps ts
    | .PCtor path ps => do
      let (fs, ts, out) ← ctor path
      let args ← lift_i (ctor_pattern_args fs ps) "the pattern does not fit the constructor"
      unify_ty out t
      many args ts
    | .PStruct path ps rest => do
      let (fs, ts, out) ← ctor path
      unify_ty t out
      match fs with
      | .FNamed gs => do
        guard_i (distinct (ps.map (·.1)) && (rest || gs.length == ps.length || path.resolved_path.any (is_union ge)))
          "the pattern does not fit the struct"
        return (← ps.mapM fun (n, pat) => do
          sub pat (← lift_i (((gs.map (·.2.1)).zip ts).lookup n) "no such field")).flatten
      | _ => throw "the pattern does not fit the constructor"
    | .POr (q :: qs) => do
      let bs ← sub q t
      let bss ← qs.mapM (sub · t)
      let known := fun (cs : LocalTypes) => cs.mapM fun (n, mode, u) => return (n, mode, ← current_ty u)
      let bs' ← known bs
      if ge.late_types then
        for cs in bss do
          for (n, mode, u) in cs do
            match bs.lookup n with
            | some (mode', v) => do
              guard_i (mode == mode') "E0409: a variable is bound in different ways in the alternatives of a pattern"
              unify_ty u v
            | none => throw "E0408: the alternatives of a pattern bind different variables"
        return bs
      for cs in bss do
        guard_i (same_set (← known cs) bs') "a variable has different types in the alternatives of a pattern"
      return bs
    | .PRange lo _ hi => do
      let u ← fresh_ivar .IKInt
      unify_ty t u
      for l in lo.toList ++ hi.toList do
        unify_ty u (← infer_lit l)
      return []
    | .PSlice before rest after => do
      let (u, v) ← liftM (slice_pattern_types actual (before.length + after.length) rest.isSome)
      let bs ← (before ++ after).mapM (sub · u)
      match rest with
      | some (some (.Local s uid), mode) => do
        if let (.TySlice _, none) := (v, mode0) then throw "E0277: the rest of a slice pattern has no size"
        return (.Local s uid, binding_access_of mode, binding_ty mode0 v) :: bs.flatten
      | _ => return bs.flatten
    | .PTyped u q => do
      unify_ty (← norm u) t
      sub q t
    | _ => throw "unsupported pattern"

mutual

/-- The pattern without the types that are written in it. -/
def untyped_pat : Pat → Pat
  | .PTyped _ p => untyped_pat p
  | .PAt m x p => .PAt m x (untyped_pat p)
  | .PRef m p => .PRef m (untyped_pat p)
  | .PTuple ps => .PTuple (untyped_pats ps)
  | .PCtor path (some ps) => .PCtor path (some (untyped_pats ps))
  | .PStruct path fs rest => .PStruct path (untyped_fields fs) rest
  | .POr ps => .POr (untyped_pats ps)
  | .PSlice before rest after => .PSlice (untyped_pats before) rest (untyped_pats after)
  | p => p

def untyped_pats : List Pat → List Pat
  | [] => []
  | p :: ps => untyped_pat p :: untyped_pats ps

def untyped_fields : List (SymId × Pat) → List (SymId × Pat)
  | [] => []
  | (n, p) :: fs => (n, untyped_pat p) :: untyped_fields fs

end

/-- The pattern for a value of type `t`, without types in it, and its variables. -/
def infer_pattern (norm : Ty → Infer Ty) (ge : Genv) (p : Pat) (t : Ty) : Infer (Pat × LocalTypes) := do
  let u ← current_ty t
  return (untyped_pat p, ← infer_pat norm (pat_size p + ty_size u + 1) ge none p u)

def expect_types {α β} (visit : α → Option Ty → Infer β) (xs : List α) (ts : List Ty) : Infer (List β) := do
  guard_i (xs.length == ts.length) s!"E0061: this function takes {ts.length} arguments but {xs.length} were supplied"
  (xs.zip ts).mapM fun (x, t) => visit x (some t)

def join_branches (ts : List Ty) : Infer Ty := do
  let us ← ts.mapM current_ty
  match us.filter (· != .TyNever) with
  | [] => return .TyNever
  | t :: rest => do
    rest.forM (unify_ty t)
    return t

/-- The target of a cast decides the type of a literal under it, also through
unary operators and the tail of a block. -/
def cast_literal_hint : Expr → Bool
  | .mk (.ELit (.LInt _ none)) _ => true
  | .mk (.EUnOp op e) _ => op != .OpDeref && cast_literal_hint e
  | .mk (.EBlock (.mk _ (some e))) _ => cast_literal_hint e
  | _ => false

/-- The two judgments of inference, one level of fuel below. Lean only: in
`infer_hint_at` the type is only a hint, which the expression need not have. `norm_at`
reads a written type. -/
structure Inference where
  norm_at : Genv → PathId → Ty → Infer Ty
  infer_node_at : Genv → PathId → LocalTypes → Ty → Expr → Option Ty → Infer Expr
  infer_hint_at : Genv → PathId → LocalTypes → Ty → Expr → Option Ty → Infer Expr := infer_node_at
  infer_body_at : Genv → PathId → LocalTypes → Ty → Blk → Option Ty → Infer (Blk × Ty)

def infer_decl_with (prev : Inference) (ge : Genv) (m : PathId) (f : FnDecl) : Elab FnDecl := do
  let sig := f.sig
  if !sig.gparams.isEmpty || !sig.preds.isEmpty then throw "a generic function in a block"
  let some env := sig.args.mapM fun (p, t) => do pattern_types ge p (← decl_type ge m t)
    | throw "the type of a parameter is not supported"
  let some ret := decl_type ge m (sig.ret.getD .TyUnit) | throw "the type of the result is not supported"
  let (scope, inner) := enter_block ge m f.body
  let (body, s) ← (do
    let (body, t) ← prev.infer_body_at scope inner env.flatten ret f.body (some ret)
    coerce_ty t ret
    return body : Infer Blk).run {}
  let final ← finish_inference scope s
  let typed := map_blk (fill_annotation final) body
  if (fold_blk concrete_slot typed).all id then return .mk f.attrs f.vis sig typed
  else throw "a type of the function is not in the monomorphic fragment"

/-- One expression, in the monomorphic fragment. `ret` is the type of the
result of the function, `want` that of the expression, if it is known. -/
def infer_node (prev : Inference) (ge : Genv) (m : PathId) (env : LocalTypes) (ret : Ty) (e : Expr)
    (want : Option Ty) : Infer Expr :=
  let visit := prev.infer_node_at ge m env ret
  let body := fun bs b expected =>
    let (ge, m) := enter_block ge m b
    prev.infer_body_at ge m (bs ++ env) ret b expected
  let finish := annotate_i want
  let typ := fun e => lift_i (typeof_expr e) "an expression without a type"
  let branches := fun bs b (alt : Option Expr) => do
    let (b', t) ← body bs b (if alt.isNone then some .TyUnit else none)
    let y ← opt_i (visit · none) alt
    let u ← match y with
      | none => pure Ty.TyUnit
      | some e => typ e
    return (b', y, ← join_branches [t, u])
  match e.kind with
  | .ELit l => do finish e.kind (← infer_lit l)
  | .EVar x => do finish e.kind (← lift_i (var_type ge env x) "the type of a name is not known")
  | .EPath p [] => do
    let q ← lift_i p.resolved_path "unresolved path"
    finish e.kind (← lift_i (global_type ge q) "the type of a path is not known")
  | .ECall f [] args => do
    let g ← visit f none
    match ← current_ty (← typ g) with
    | .TyDynFn ts t => do
      let xs ← expect_types visit args ts
      finish (.ECall g [] xs) t
    | t => throw s!"E0618: expected function, found {show_ty t}"
  | .ECtor p [] args => do
    let q ← lift_i p.resolved_path "unresolved constructor"
    let (_, ts, t) ← lift_i (ctor_sig ge q) "unsupported constructor"
    let xs ← expect_types visit args ts
    finish (.ECtor p [] xs) t
  | .EStruct p [] fs => do
    let q ← lift_i p.resolved_path "unresolved struct"
    let (fields, ts, t) ← lift_i (ctor_sig ge q) "unsupported struct"
    match fields with
    | .FNamed gs => do
      guard_i (distinct (fs.map (·.1)) && fs.length == gs.length) "wrong fields in a struct expression"
      let xs ← fs.mapM fun (n, e) => do
        let u ← lift_i (((gs.map (·.2.1)).zip ts).lookup n) "no such field"
        return (n, ← visit e (some u))
      finish (.EStruct p [] xs) t
    | _ => throw "not a struct with named fields"
  | .EMethod e n [] [] _ => do
    guard_i (n == SYM_CLONE) s!"method `{symbol_name ge.symbols n}` is not supported"
    let x ← visit e none
    let t ← typ x
    let u ← fresh_ivar .IKGeneral
    solve_or_defer ge (.ObClone t u)
    finish (.EMethod x n [] [] (some [SYM_CLONE])) u
  | .ETuple es => do
    let xs ← match want with
      | some (.TyTuple ts) => expect_types visit es ts
      | _ => es.mapM (visit · none)
    finish (.ETuple xs) (.TyTuple (← xs.mapM typ))
  | .EField e f => do
    let x ← visit e none
    let t ← typ x
    let u ← fresh_ivar .IKGeneral
    solve_or_defer ge (.ObField t f u)
    finish (.EField x f) u
  | .EBinOp op l r => do
    let expected := if is_logic op then some Ty.TyBool else none
    let x ← visit l expected
    let a ← typ x
    let y ← visit r expected
    let b ← typ y
    if !is_shift op && !is_logic op then unify_ty a b
    let t := if is_logic op || comparison op then .TyBool else a
    defer_i (.ObBinOp op a b t)
    finish (.EBinOp op x y) t
  | .EUnOp .OpNeg (.mk (.ELit (.LInt n suffix)) _) => do
    let t ← infer_int true n suffix
    defer_i (.ObUnOp .OpNeg t)
    finish (.EUnOp .OpNeg (.mk (.ELit (.LInt n suffix)) (some t))) t
  | .EUnOp op e => do
    let x ← visit e none
    let t ← typ x
    let u ← if op == .OpDeref then do
        let u ← fresh_ivar .IKGeneral
        solve_or_defer ge (.ObDeref t u)
        pure u
      else do
        defer_i (.ObUnOp op t)
        pure t
    finish (.EUnOp op x) u
  | .ECast e t => do
    let b ← lift_i (decl_type ge m t) "the target of a cast is not supported"
    let x ← visit e (if integer_ty b && cast_literal_hint e then some b else none)
    defer_i (.ObCast (← typ x) b)
    finish (.ECast x t) b
  | .EBorrow mode e => do
    let x ← visit e (match want with
      | some (.TyRef _ _ u) => some u
      | _ => none)
    finish (.EBorrow mode x) (.TyRef none mode (← typ x))
  | .EIdentity p ts e => do
    guard_i (standard_path ge m p ["std", "convert", "identity"] false && ts.length ≤ 1) "unsupported `identity`"
    let us ← lift_i (ts.mapM (decl_type ge m)) "unsupported type argument"
    let x ← visit e (match us with
      | [u] => some u
      | _ => want)
    finish (.EIdentity p ts x) (← typ x)
  | .EBoxNew path e => do
    let x ← visit e (match want with
      | some (.TyBox t) => some t
      | _ => none)
    finish (.EBoxNew path x) (.TyBox (← typ x))
  | .ERcNew path e => do
    let x ← visit e (match want with
      | some (.TyRc t) => some t
      | _ => none)
    finish (.ERcNew path x) (.TyRc (← typ x))
  | .EPanic _ => do
    guard_i (standard_panic_macro ge m) "`panic!` is not that of std"
    finish e.kind .TyNever
  | .EBlock b => do
    let (b', t) ← body [] b want
    finish (.EBlock b') t
  | .EIf c b alt => do
    let x ← visit c (some .TyBool)
    let (b', y, t) ← branches [] b alt
    finish (.EIf x b' y) t
  | .EIfLet p e b alt => do
    let x ← visit e none
    let (p, bs) ← infer_pattern (prev.norm_at ge m) ge p (← typ x)
    let (b', y, t) ← branches bs b alt
    finish (.EIfLet p x b' y) t
  | .EMatch e arms => do
    let x ← visit e none
    let t ← typ x
    let ys ← arms.mapM fun arm => match arm with
      | .mk p g rhs => do
        let (p, bs) ← infer_pattern (prev.norm_at ge m) ge p t
        let sub := prev.infer_node_at ge m (bs ++ env) ret
        let guard ← opt_i (sub · (some .TyBool)) g
        let y ← sub rhs none
        return (Arm.mk p guard y, ← typ y)
    let u ← join_branches (ys.map (·.2))
    finish (.EMatch x (ys.map (·.1))) u
  | .EAssign e rhs => do
    let x ← visit e none
    let y ← visit rhs (some (← typ x))
    defer_write .Assign env x
    finish (.EAssign x y) .TyUnit
  | .EAssignOp op e rhs => do
    guard_i (compound_operator op) "not a compound assignment"
    let x ← visit e none
    let t ← typ x
    let y ← visit rhs (if is_shift op then none else some t)
    defer_i (.ObBinOp op t (← typ y) t)
    defer_write .Compound env x
    finish (.EAssignOp op x y) .TyUnit
  | _ => throw "the expression is not in the monomorphic fragment"

/-- Lean only: the type of the loop or the block that a jump goes to, and whether it
is one that has a value. `leave`: the jump is a `break`. -/
def loop_type (env : LocalTypes) (label : Option SymId) (leave : Bool) : Infer (Ty × Bool) := do
  let inside := env.takeWhile (·.1 != CLOSURE_MARK)
  match inside.lookup (match label with
    | none => LOOP_MARK
    | some l => .Raw l) with
  | some (kind, .TyVar v) => do
    if leave then modify fun s => { s with left_loops := v :: s.left_loops }
    else if kind == .AccessUninit then throw "E0696: `continue` of a block that is not a loop"
    return (.TyVar v, kind != .AccessShared)
  | _ => throw (if label.isSome then "E0426: use of undeclared label"
      else if env.length != inside.length then "E0267: jump inside of a closure"
      else "E0268: jump outside of a loop")

/-- The first statement of a block, then the rest with one level less. `scrutinee` is the
value of a `let` as the place that the pattern needs. -/
def infer_body_with (scrutinee : Genv → LocalTypes → List Pat → Expr → Infer Expr) (prev : Inference) (ge : Genv) (m : PathId)
    (env : LocalTypes) (ret : Ty) (b : Blk) (want : Option Ty) : Infer (Blk × Ty) :=
  let visit := prev.infer_node_at ge m env ret
  -- A jump, as in `Elab/InferInstance.lean`.
  let jump := fun (leave : Bool) => do
    if ge.late_types then
      let (t, _) ← loop_type env none leave
      if leave then unify_ty .TyUnit t
  match b with
  | .mk [] none => return (.mk [] none, .TyUnit)
  | .mk [] (some e) => do
    let x ← visit e want
    return (.mk [] (some x), ← lift_i (typeof_expr x) "an expression without a type")
  | .mk (s :: ss) tail => do
    let (s', env', abrupt) ← match s with
      | .SLet p ann init => do
        let expected ← opt_i (prev.norm_at ge m) ann
        let x ← opt_i (visit · expected) init
        let x ← opt_i (scrutinee ge env [p]) x
        let t ← match expected.orElse fun _ => x.bind typeof_expr with
          | some t => pure t
          | none => do
            guard_i ge.late_types "`let` needs a type or a value"
            fresh_ivar .IKGeneral
        if let (.PVar _ y, some shared) := (p, x.bind closure_value) then
          modify fun s => { s with closure_vars := (s.closures.take 1).map (fun id => (y, id, shared)) ++ s.closure_vars }
        let (p, bs) ← infer_pattern (prev.norm_at ge m) ge p t
        let abrupt := ge.late_types && x.any fun x => typeof_expr x == some .TyNever
        pure (Stmt.SLet p ann x, uninitialized_bindings x bs ++ env, abrupt)
      | .SExpr e semi => do
        let x ← visit e (if ge.late_types && !semi then some .TyUnit else none)
        pure (.SExpr x semi, after_assignment x env, typeof_expr x == some .TyNever)
      | .SReturn e => do
        guard_i (e.isSome || (← current_ty ret) == .TyUnit) "E0069: `return;` in a function that has a result"
        pure (.SReturn (← opt_i (visit · (some ret)) e), env, true)
      | .SLocalFn f =>
        if ge.late_types then pure (.SLocalFn f, env, false)
        else do pure (.SLocalFn (← liftM (infer_decl_with prev ge m f)), env, false)
      | .SBreak => do
        jump true
        pure (.SBreak, env, true)
      | .SContinue => do
        jump false
        pure (.SContinue, env, true)
      | .SLocalItem _ => pure (s, env, false)
      | .SLetElse _ _ _ _ => throw "`let else` before names are resolved"
    let (b, u) ← prev.infer_body_at ge m env' ret (.mk ss tail) want
    return (.mk (s' :: b.stmts) b.tail, if abrupt then .TyNever else u)

def no_inference : Inference where
  norm_at := fun _ _ _ => throw "fuel"
  infer_node_at := fun _ _ _ _ _ _ => throw "fuel"
  infer_body_at := fun _ _ _ _ _ _ => throw "fuel"

end RustLight
