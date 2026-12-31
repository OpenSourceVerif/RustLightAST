import RustLight.Elab.Types

/-!
# Unknown types

The second part of `theories/elab/RL_Typing.thy`: the state of inference, with variables for the types
that are not known yet, unification, and the obligations, for what cannot be decided at once.
-/

namespace RustLight

/-! ## The state of inference -/

/-- `IKInt`: the type of an integer literal without a suffix. -/
inductive IvarKind
  | IKGeneral
  | IKInt
  deriving Repr, BEq, DecidableEq

/-- What is still to be decided when more is known about the types. The last
type is that of the result. -/
inductive Obligation
  | ObField (t : Ty) (f : Member) (out : Ty)
  | ObDeref (t out : Ty)
  | ObClone (t out : Ty)
  | ObUnOp (op : Uop) (t : Ty)
  | ObBinOp (op : Bop) (a b out : Ty)
  | ObCast (a b : Ty)
  | ObCopy (t : Ty) (code : String)
  | ObLitRange (neg : Bool) (n : Int) (suffix : Option IntTy) (t : Ty)
  /-- `sum` or `product` of items of type `t` -/
  | ObSum (t out : Ty)
  /-- `collect` of items of type `t` -/
  | ObCollect (t out : Ty)
  deriving Repr, BEq

structure IState where
  next_ivar : Nat := 0
  ivar_kinds : List (Nat × IvarKind) := []
  ivar_subst : List (Nat × Ty) := []
  obligations : List Obligation := []
  write_checks : List (WriteUse × LocalTypes × Expr) := []
  /-- Lean only: the variables that stand for the type of an expression that does
  not return, and those of the loops that a `break` leaves. -/
  diverging : List Nat := []
  left_loops : List Nat := []
  /-- Lean only, to find a closure that changes what it captures and is called without
  `mut`: the closures, by the numbers in their marks, the last one first; the variables
  that hold one, and whether in an `Rc`; the calls of variables. -/
  closures : List Nat := []
  closure_vars : List (Name × Nat × Bool) := []
  closure_calls : List (LocalTypes × Name) := []
  /-- Lean only: the variables for type arguments with a bound like `Fn(A) -> B`. -/
  callable_vars : List Nat := []

abbrev Infer := StateT IState Elab

def lift_i {α} (x : Option α) (why : String) : Infer α := match x with
  | some v => pure v
  | none => throw why

def guard_i (ok : Bool) (why : String) : Infer Unit := if ok then pure () else throw why

def opt_i {α β} (f : α → Infer β) : Option α → Infer (Option β)
  | none => pure none
  | some x => some <$> f x

def fresh_ivar (kind : IvarKind) : Infer Ty := modifyGet fun s =>
  (.TyVar s.next_ivar, { s with next_ivar := s.next_ivar + 1, ivar_kinds := (s.next_ivar, kind) :: s.ivar_kinds })

def resolve_ty_fuel : Nat → List (Nat × Ty) → Ty → Ty
  | 0, _, t => t
  | k + 1, sub, t =>
    let visit := resolve_ty_fuel k sub
    match t with
    | .TyVar v => match sub.lookup v with
      | none => t
      | some u => visit u
    | .TyRef _ mode u => .TyRef none mode (visit u)
    | .TyBox u => .TyBox (visit u)
    | .TyRc u => .TyRc (visit u)
    | .TyTuple ts => .TyTuple (ts.map visit)
    | .TyArray u n => .TyArray (visit u) n
    | .TySlice u => .TySlice (visit u)
    | .TyPhantom u => .TyPhantom (visit u)
    | .TyAdt p ts => .TyAdt p (ts.map visit)
    | .TyDynFn ts u => .TyDynFn (ts.map visit) (visit u)
    | .TyFn unsf ts u => .TyFn unsf (ts.map visit) (visit u)
    | .TyArrayVar u v => match sub.lookup v with
      | some (.TyConst n) => .TyArray (visit u) n
      | some (.TyVar w) => visit (.TyArrayVar u w)
      | _ => .TyArrayVar (visit u) v
    | .TyPtr mode u => .TyPtr mode (visit u)
    | .TyLib kind u => .TyLib kind (visit u)
    | .TyCode u => .TyCode (visit u)
    | _ => t

def subst_size (s : IState) : Nat := (s.ivar_subst.map fun (_, t) => ty_size t + 1).sum

/-- The type with everything known about its variables. -/
def resolve_ivar (s : IState) (t : Ty) : Ty := resolve_ty_fuel (ty_size t + subst_size s + 1) s.ivar_subst t

mutual

def occurs_ivar (v : TyvarId) : Ty → Bool
  | .TyVar w => v == w
  | .TyRef _ _ t | .TyBox t | .TyRc t | .TyArray t _ | .TySlice t | .TyPhantom t | .TyPtr _ t | .TyLib _ t
  | .TyCode t => occurs_ivar v t
  | .TyTuple ts | .TyAdt _ ts => occurs_ivars v ts
  | .TyDynFn ts t | .TyFn _ ts t => occurs_ivars v ts || occurs_ivar v t
  | .TyArrayVar t w => v == w || occurs_ivar v t
  | _ => false

def occurs_ivars (v : TyvarId) : List Ty → Bool
  | [] => false
  | t :: ts => occurs_ivar v t || occurs_ivars v ts

end

def kind_of (s : IState) (v : TyvarId) : Option IvarKind := s.ivar_kinds.lookup v

def bind_ivar (v : TyvarId) (t : Ty) (s : IState) : Option IState := do
  if occurs_ivar v t then none
  let kind ← kind_of s v
  if kind == .IKGeneral || integer_ty t || (match t with
      | .TyVar w => kind_of s w == some .IKInt
      | _ => false)
  then some { s with ivar_subst := (v, t) :: s.ivar_subst } else none

def unify_ty_fuel : Nat → Ty → Ty → IState → Option IState
  | 0, _, _, _ => none
  | k + 1, a, b, s =>
    let x := resolve_ivar s a
    let y := resolve_ivar s b
    let sub := unify_ty_fuel k
    let many := fun (xs ys : List Ty) =>
      if xs.length == ys.length then (xs.zip ys).foldlM (fun state (u, v) => sub u v state) s else none
    if x == y then some s
    else match x, y with
    | .TyVar v, .TyVar w => if kind_of s v == some .IKInt then bind_ivar w x s else bind_ivar v y s
    | .TyVar v, _ => bind_ivar v y s
    | _, .TyVar w => bind_ivar w x s
    | .TyRef _ mode u, .TyRef _ mode' v => if mode == mode' then sub u v s else none
    | .TyBox u, .TyBox v | .TyRc u, .TyRc v | .TySlice u, .TySlice v | .TyPhantom u, .TyPhantom v => sub u v s
    | .TyArray u i, .TyArray v j => if i == j then sub u v s else none
    | .TyArrayVar u i, .TyArray v n | .TyArray u n, .TyArrayVar v i => (sub u v s).bind (sub (.TyVar i) (.TyConst n))
    | .TyArrayVar u i, .TyArrayVar v j => (sub u v s).bind (sub (.TyVar i) (.TyVar j))
    | .TyPtr mode u, .TyPtr mode' v => if mode == mode' then sub u v s else none
    | .TyLib kind u, .TyLib kind' v => if kind == kind' then sub u v s else none
    | .TyTuple us, .TyTuple vs => many us vs
    | .TyAdt p us, .TyAdt q vs =>
      if p.resolved_path.isSome && p.resolved_path == q.resolved_path then many us vs else none
    | .TyDynFn us u, .TyDynFn vs v =>
      if callable_mode us != callable_mode vs then none
      else ((many (callable_args us) (callable_args vs)).bind (sub u v)).bind fun s =>
        match callable_code us, callable_code vs with
        | some a, some b => sub a b s
        -- It is not known yet that this is no `dyn Fn`.
        | none, none | some (.TyVar _), none | none, some (.TyVar _) => some s
        | _, _ => none
    | .TyFn i us u, .TyFn j vs v => if i == j then (many us vs).bind (sub u v) else none
    | _, _ => none

mutual

/-- A type for a message. -/
def show_ty : Ty → String
  | .TyUnit => "()"
  | .TyBool => "bool"
  | .TyChar => "char"
  | .TyInt i => ((int_types.find? (·.2 == i)).map (·.1)).getD ""
  | .TyBigInt => "BigInt"
  | .TyStr => "str"
  | .TyNever => "!"
  | .TyTuple ts => "(" ++ show_tys ts ++ ")"
  | .TyRef _ m t => (if m == .Mut then "&mut " else "&") ++ show_ty t
  | .TyBox t => "Box<" ++ show_ty t ++ ">"
  | .TyRc t => "Rc<" ++ show_ty t ++ ">"
  | .TyDynFn (.TyCalls m :: ts) t => "dyn " ++ callable_trait m ++ "(" ++ show_tys ts ++ ") -> " ++ show_ty t
  | .TyDynFn (.TyCode _ :: ts) t | .TyDynFn ts t => "fn(" ++ show_tys ts ++ ") -> " ++ show_ty t
  | .TyCalls m => callable_trait m
  | .TyCode _ => ""
  | .TyFn k ts t => fn_words k ++ "(" ++ show_tys ts ++ ") -> " ++ show_ty t
  | .TyPhantom t => "PhantomData<" ++ show_ty t ++ ">"
  | .TyAdt p [] => s!"type#{p.written_path}"
  | .TyAdt p ts => s!"type#{p.written_path}" ++ "<" ++ show_tys ts ++ ">"
  | .TySlice t => "[" ++ show_ty t ++ "]"
  | .TyArray t n => "[" ++ show_ty t ++ s!"; {n}]"
  | .TyVar v => s!"?{v}"
  | .TySelf => "Self"
  | .TyInfer => "_"
  | .TyContainer p _ t => s!"container#{p}<" ++ show_ty t ++ ">"
  | .TyPtr m t => (if m == .Mut then "*mut " else "*const ") ++ show_ty t
  | .TyLib .Layout _ => "Layout"
  | .TyLib k t => (library_type_path k).getLastD "" ++ "<" ++ show_ty t ++ ">"
  | .TyLifetime _ => "'_"
  | .TyArrayOf t _ => "[" ++ show_ty t ++ "; ..]"
  | .TyCalc _ _ => ".."
  | .TyConst n => toString n
  | .TyArrayVar t _ => "[" ++ show_ty t ++ "; _]"

def show_tys : List Ty → String
  | [] => ""
  | [t] => show_ty t
  | t :: ts => show_ty t ++ ", " ++ show_tys ts

end

def unify_ty (a b : Ty) : Infer Unit := do
  let s ← get
  match unify_ty_fuel (ty_size a + ty_size b + subst_size s + 1) a b s with
  | some s' => set s'
  | none => throw s!"E0308: mismatched types: {show_ty (resolve_ivar s b)} expected, {show_ty (resolve_ivar s a)} found"

def current_ty (t : Ty) : Infer Ty := do return resolve_ivar (← get) t

/-- An expression of type `!` fits everywhere. -/
def coerce_ty (actual expected : Ty) : Infer Unit := do
  let a ← current_ty actual
  if a == .TyNever then return () else unify_ty a expected

def expect_ty (t : Ty) : Option Ty → Infer Unit
  | none => return ()
  | some u => coerce_ty t u

def annotate_i (want : Option Ty) (node : EKind) (t : Ty) : Infer Expr := do
  expect_ty t want
  return .mk node (some t)

/-! ## Obligations -/

inductive ObligationStatus
  | Pending
  | Invalid
  | Solved (action : Infer Unit)

def type_equation (t : Option Ty) (out : Ty) : ObligationStatus := match t with
  | none => .Invalid
  | some t => .Solved (unify_ty t out)

def projection_pending : Ty → Bool
  | .TyVar _ => true
  | .TyRef _ _ t | .TyBox t | .TyRc t => projection_pending t
  | _ => false

def pending_ty : Ty → Bool
  | .TyVar _ => true
  | _ => false

mutual

/-- The type with `i32` for the integer variables, to ask whether it can be
cloned without deciding the variables. -/
def clone_probe (s : IState) : Ty → Ty
  | .TyVar v => if kind_of s v == some .IKInt then .TyInt .I32 else .TyVar v
  | .TyRef l mode t => .TyRef l mode (clone_probe s t)
  | .TyBox t => .TyBox (clone_probe s t)
  | .TyArray t n => .TyArray (clone_probe s t) n
  | .TyLib k t => .TyLib k (clone_probe s t)
  | .TyTuple ts => .TyTuple (clone_probes s ts)
  | .TyAdt p ts => .TyAdt p (clone_probes s ts)
  | t => t

def clone_probes (s : IState) : List Ty → List Ty
  | [] => []
  | t :: ts => clone_probe s t :: clone_probes s ts

end

def clone_candidate (ge : Genv) (s : IState) : Ty → Option Ty
  | .TyRef l mode t =>
    if cloneable ge (clone_probe s t) then some t
    else if mode == .Shared then some (.TyRef l .Shared t)
    else clone_candidate ge s t
  | t => if cloneable ge (clone_probe s t) then some t else none

mutual

def clone_pending : Ty → Bool
  | .TyVar _ => true
  | .TyRef _ _ t | .TyBox t | .TyArray t _ | .TyLib _ t => clone_pending t
  | .TyTuple ts => clones_pending ts
  | _ => false

def clones_pending : List Ty → Bool
  | [] => false
  | t :: ts => clone_pending t || clones_pending ts

end

def fieldless_enum (ge : Genv) : Ty → Bool
  | .TyAdt p _ => (p.resolved_path.bind (List.lookup · ge.adt_table)).any fun i => match i with
    | .IEnum _ _ _ _ _ vs => vs.all (·.2 == .FUnit)
    | _ => false
  | _ => false

def unsized_type : Ty → Bool
  | .TyDynFn (.TyCode _ :: _) _ => false
  | .TyDynFn _ _ | .TySlice _ | .TyStr => true
  | .TyLib .Cell t | .TyLib .UnsafeCell t | .TyLib .RefCell t | .TyLib .ManuallyDrop t => unsized_type t
  | _ => false

/-- `e as t` for an `e` of type `a`. Raw pointers, and enums without fields, are only
found in the elaboration of an instance. -/
def cast_allowed (ge : Genv) (a t : Ty) : Bool :=
  match a, t with
  | .TyInt _, .TyInt _ | .TyBool, .TyInt _ | .TyChar, .TyInt _ => true
  | .TyInt .U32, .TyChar => ge.late_types
  | .TyPtr _ u, .TyInt _ => ge.late_types && !unsized_type u
  | .TyInt .Usize, .TyPtr _ u => ge.late_types && !unsized_type u
  | .TyPtr _ (.TyArray u _), .TyPtr _ (.TySlice v) => ge.late_types && u == v
  | .TyPtr _ u, .TyPtr _ v => ge.late_types && (!unsized_type v || unsized_type u)
  | .TyFn _ _ _, .TyInt _ => ge.late_types
  | .TyFn _ _ _, .TyPtr _ u => ge.late_types && !unsized_type u
  | a, .TyInt _ => ge.late_types && fieldless_enum ge a
  | _, _ => false

def obligation_step (ge : Genv) (s : IState) : Obligation → ObligationStatus
  | .ObField a f out =>
    let t := resolve_ivar s a
    if projection_pending t then .Pending else type_equation (project_ty ge t f) out
  | .ObDeref a out =>
    let t := resolve_ivar s a
    if pending_ty t then .Pending else type_equation (deref_type t) out
  | .ObClone a out =>
    let t := resolve_ivar s a
    if has_inherent_clone ge t then .Invalid
    else if clone_pending (clone_probe s t) then .Pending
    else type_equation (clone_candidate ge s t) out
  | .ObUnOp op a => match resolve_ivar s a with
    | .TyVar _ => .Pending
    | .TyInt i => if op == .OpNot || (op == .OpNeg && signed_ty i) then .Solved (pure ()) else .Invalid
    | .TyBool => if op == .OpNot then .Solved (pure ()) else .Invalid
    | _ => .Invalid
  | .ObBinOp op a b out =>
    let t := resolve_ivar s a
    let u := resolve_ivar s b
    if pending_ty t || pending_ty u then .Pending else type_equation (binary_type op t u) out
  | .ObCast a b =>
    let t := resolve_ivar s a
    let u := resolve_ivar s b
    let pending := fun t => match t with
      | Ty.TyPtr _ v => pending_ty v
      | v => pending_ty v
    if pending t || pending u then .Pending else if cast_allowed ge t u then .Solved (pure ()) else .Invalid
  | .ObCopy a _ =>
    let t := clone_probe s (resolve_ivar s a)
    if clone_pending t then .Pending else if copyable ge t then .Solved (pure ()) else .Invalid
  | .ObLitRange neg n suffix a =>
    let t := resolve_ivar s a
    if pending_ty t then .Pending
    else if lit_in_range neg t (.LInt n suffix) then .Solved (pure ()) else .Invalid
  | .ObSum a out => match resolve_ivar s a, resolve_ivar s out with
    | _, .TyVar _ => .Pending
    | t, u =>
      let item := match t with
        | .TyRef _ .Shared t => t
        | t => t
      match item with
      | .TyVar v => if kind_of s v == some .IKInt || t != item then type_equation (some u) item else .Pending
      | _ => if integer_ty u && item == u then .Solved (pure ()) else .Invalid
  | .ObCollect a out => match resolve_ivar s out with
    | .TyVar _ => .Pending
    | .TyLib .Vec u =>
      let t := resolve_ivar s a
      if (unify_ty_fuel (ty_size t + ty_size u + subst_size s + 1) t u s).isSome then type_equation (some t) u else .Invalid
    | _ => .Invalid

def show_obligation (ge : Genv) (s : IState) (ob : Obligation) : String :=
  let sh := fun t => show_ty (resolve_ivar s t)
  -- What rustc accepts, and is not supported here, has no code.
  let supported := fun t => match resolve_ivar s t with
    | .TyAdt p _ => !(p.resolved_path.bind (List.lookup · ge.adt_table)).any (derives .DPartialEq)
    | .TyTuple _ | .TyArray _ _ | .TySlice _ | .TyStr | .TyBox _ | .TyRc _ | .TyUnit | .TyLib _ _ => false
    | _ => true
  match ob with
  | .ObField t _ _ => match resolve_ivar s t with
    | .TyInt _ | .TyBool | .TyChar => s!"E0610: type {sh t} does not have fields"
    | _ => s!"E0609: no such field on type {sh t}"
  | .ObDeref t _ => s!"E0614: type {sh t} cannot be dereferenced"
  | .ObClone t _ => s!"E0599: no method `clone` found for type {sh t}"
  | .ObUnOp _ t => s!"E0600: cannot apply a unary operator to type {sh t}"
  | .ObBinOp op a b _ =>
    if comparison op && !supported a then s!"comparison of values of type {sh a} is not supported"
    else s!"E0369: binary operation on {sh a} and {sh b}"
  | .ObCast a b => match resolve_ivar s a with
    | .TyPtr _ _ => match resolve_ivar s b with
      | .TyPtr _ _ => s!"E0607: cast from {sh a} to {sh b}"
      | _ => s!"E0606: cast from {sh a} to {sh b}"
    | .TyAdt _ _ | .TyTuple _ | .TyUnit | .TyArray _ _ | .TyBox _ | .TyRc _ | .TyLib _ _ => s!"E0605: cast from {sh a} to {sh b}"
    | _ => s!"E0606: cast from {sh a} to {sh b}"
  | .ObCopy t code => s!"{code}: type {sh t} is not `Copy`"
  | .ObLitRange _ n _ t => s!"literal {n} out of range for {sh t}"
  | .ObSum t out | .ObCollect t out =>
    let other := match resolve_ivar s out with
      | .TyAdt p _ => p.resolved_path.any (has_key ge.adt_table)
      | .TyBox _ | .TyRc _ | .TyUnit => (ob matches .ObCollect _ _)
      | _ => false
    if resolve_ivar s out matches .TyVar _ then "E0283: type annotations needed"
    else if other then s!"a value of type {sh out} made of an iterator is not supported"
    else s!"E0277: a value of type {sh out} cannot be made of an iterator over {sh t}"

def defer_i (ob : Obligation) : Infer Unit := modify fun s => { s with obligations := ob :: s.obligations }

def solve_or_defer (ge : Genv) (ob : Obligation) : Infer Unit := do
  let s ← get
  match obligation_step ge s ob with
  | .Pending => defer_i ob
  | .Invalid => throw (show_obligation ge s ob)
  | .Solved action => action

/-- Go through the obligations until a round solves none. -/
def solve_obligations : Nat → Genv → IState → Elab IState
  | 0, _, s => return s
  | k + 1, ge, s => do
    let (_, s') ← (s.obligations.forM (solve_or_defer ge)).run { s with obligations := [] }
    if s'.obligations.length == s.obligations.length then return s' else solve_obligations k ge s'

/-- An integer literal about which nothing is known is an `i32`. -/
def fallback_ints (s : IState) : IState :=
  s.ivar_kinds.foldl (fun state (n, kind) =>
    if kind == .IKInt && (state.ivar_subst.lookup n).isNone
    then { state with ivar_subst := (n, .TyInt .I32) :: state.ivar_subst } else state) s

def fill_annotation (s : IState) : Expr → Expr
  | .mk node ann => .mk node (ann.map (resolve_ivar s))

/-- Lean only: since edition 2024 the type of an expression that does not return is
`!`, if nothing else is known about it. -/
def fallback_diverging (s : IState) : IState :=
  s.diverging.foldl (fun state n => match resolve_ivar state (.TyVar n) with
    | .TyVar w => (bind_ivar w .TyNever state).getD state
    | _ => state) s

/-- The variable that owns a place, or that the reference to it is in. -/
def place_root : Expr → Option Name
  | .mk (.EVar x) _ => some x
  | .mk (.EField e _) _ | .mk (.EIndex e _) _ => place_root e
  | .mk (.EUnOp .OpDeref e) _ => match typeof_expr e with
    | some (.TyPtr _ _) => none
    | _ => place_root e
  | _ => none

/-- The closures between a use of the variable and its declaration. -/
def closures_around (env : LocalTypes) (x : Name) : List Nat :=
  (env.takeWhile (·.1 != x)).filterMap fun (y, _, t) => match y == CLOSURE_MARK, t with
    | true, .TyVar v => some v
    | _, _ => none

/-- A closure that changes what it captures can only be called if it may be changed
itself. -/
def immutable_closure_called (s : IState) : Bool :=
  let direct := s.write_checks.flatMap fun (_, env, e) => ((place_root e).map (closures_around env)).getD []
  let changing := s.closure_calls.foldl (fun (ids : List Nat) _ => (s.closure_calls.flatMap fun (env, x) =>
    if (s.closure_vars.lookup x).any (ids.contains ·.1) then closures_around env x else []) ++ ids) direct
  s.closure_calls.any fun (env, x) => match s.closure_vars.lookup x, env.lookup x with
    | some (id, shared), some (access, _) => changing.contains id && (shared || access != .AccessMut)
    | _, _ => false

/-- The closure that is the value of the expression, and whether it is in an `Rc`. -/
def closure_value : Expr → Option Bool
  | .mk (.EClosure _ _ _ _) _ => some false
  | .mk (.EBoxNew _ e) _ => closure_value e
  | .mk (.ERcNew _ e) _ => (closure_value e).map fun _ => true
  | _ => none

def defer_write (use : WriteUse) (env : LocalTypes) (e : Expr) : Infer Unit :=
  modify fun s => { s with write_checks := (use, env, e) :: s.write_checks }

def finish_inference (ge : Genv) (s : IState) : Elab IState := do
  let solved ← solve_obligations (s.obligations.length + 1) ge s
  let final ← solve_obligations (solved.obligations.length + 1) ge (fallback_ints (fallback_diverging solved))
  if let some ob := final.obligations.head? then
    throw (match ob with
      | .ObSum _ _ | .ObCollect _ _ => show_obligation ge final ob
      | _ => s!"E0282: type annotations needed: {show_obligation ge final ob}")
  for (use, env, e) in final.write_checks.reverse do
    let place := map_expr (fill_annotation final) e
    if ge.late_types then
      if let some why := write_error ge use place then throw why
    else if !(if use == .Compound then compound_writable else assign_writable) env place then
      throw "assignment to a place that is not mutable"
  -- For an instance the borrow checker says this.
  if !ge.late_types && immutable_closure_called final then
    throw "E0596: cannot borrow as mutable a closure that is not mutable, to call it"
  return final

def concrete_slot : Expr → List Bool → Bool
  | .mk node ann, children => children.all id && match ann with
    | none => false
    | some t => mono_annotation node t

end RustLight
