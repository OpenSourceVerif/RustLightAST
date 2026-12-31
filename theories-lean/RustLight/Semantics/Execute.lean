import RustLight.Semantics.Capture
import RustLight.Semantics.Pattern
import RustLight.Semantics.Builtin
import RustLight.Semantics.Passing
import RustLight.Semantics.Program

/-!
# The evaluator

`theories/semantics/RL_Execute.thy` and `RL_Semantics.thy`: the elaborated tree
is run as it is. An expression is an action on the memory that gives a value, or
a place.

* The fuel bounds the depth of the evaluation and the rounds of a loop.
* The order of evaluation is that of rustc: operands from left to right, the
  right side of an assignment before the place.
* A value that needs a place gets a slot. A slot ends with the scope it is made
  in. `ext` says that the expression belongs to a `let`, and that what it
  borrows has to live as long as the variables of the `let`.

Not in Isabelle: the scopes of temporaries are those of edition 2024; a guard
runs for each alternative of a pattern that matches; the references a function
gets as arguments are protected while it runs.
-/

namespace RustLight

/-- Where an expression stands. `static`: in the value of a constant or a static,
where a temporary that is kept lives forever. -/
structure Ctx where
  prog : Program
  ge : Genv
  module : PathId := []
  theta : TyContext := []
  self : Option Ty := none
  vars : Venv := []
  static : Bool := false

def Ctx.bind (cx : Ctx) (vs : Venv) : Ctx := { cx with vars := vs ++ cx.vars }

/-! ## Expressions without evaluation -/

/-- The static that a path stands for. -/
def static_path (prog : Program) : EKind → Option PathId
  | .EPath p _ => p.resolved_path.filter (has_key prog.statics)
  | .EVar (.Global _ p) => if has_key prog.statics p then some p else none
  | _ => none

/-- The expression is a place, if its parts are. -/
def is_place (prog : Program) : EKind → Bool
  | .EVar (.Global i p) => (static_path prog (.EVar (.Global i p))).isSome
  | .EPath p ts => (static_path prog (.EPath p ts)).isSome
  | .EVar _ | .EField _ _ | .EIndex _ _ | .EUnOp .OpDeref _ => true
  | _ => false

/-- The shared borrow of the expression is a reference to a constant, which has a
cell of its own (rvalue static promotion in rustc). -/
def promotable (prog : Program) (e : Expr) : Bool :=
  fold_expr (fun e children => children.all id && match e.kind with
    | .EPath _ _ => (static_path prog e.kind).isNone
    | .ELit _ | .ETuple _ | .EArray _ | .ERepeat _ _ | .ECtor _ _ _ | .EStruct _ _ _ | .EBorrow .Shared _ => true
    | .EUnOp op _ => op != .OpDeref
    | .EBinOp op _ _ => op != .OpDiv && op != .OpRem
    | .EClosure _ _ _ _ => (free_vars e).isEmpty
    -- Not the address of a pointer as a number.
    | .ECast a t => !(t matches .TyInt _) || (typeof_expr a).any fun u => !(u matches .TyPtr _ _ | .TyFn _ _ _ | .TyDynFn _ _)
    | k => constant_call prog.ge k) e

/-- The same for a borrow of either kind: the only `&mut` of a constant is `&mut []`. -/
def promoted (prog : Program) (m : Mut) (e : Expr) : Bool :=
  if m == .Shared then promotable prog e else e.kind matches .EArray []

/-- The place is behind a reference or a raw pointer. -/
def behind_pointer (e : Expr) : Bool :=
  let pointer := fun (e : Expr) => typeof_expr e matches some (.TyRef _ _ _) | some (.TyPtr _ _)
  fold_expr (fun e children => match e.kind with
    | .EUnOp _ a | .EField a _ | .EIndex a _ => pointer a || children.headD false
    | _ => false) e

/-- The patterns to try for the arms of a match. An arm with a guard counts once
for each alternative of its pattern, since the guard runs again for the next
one that matches. -/
def arm_cases (arms : List Arm) : List (Pat × Option Expr × Expr) :=
  arms.flatMap fun | .mk p g e => (if g.isSome then pat_alternatives p else [p]).map (·, g, e)

/-! ## Outcomes -/

/-- The result of a body: `return` ends here. -/
def catch_return (a : Act Val) : Act Val := fun m =>
  match a m with
  | (.ResReturn v, m) => (.ResVal v, m)
  | (.ResBreak _ _, m) | (.ResContinue _, m) => (.ResStuck, m)
  | r => r

/-- A jump with the label `l` is for what has the label `here`. -/
def jumps_here (here l : Option SymId) : Bool := l.isNone || l == here

/-- A loop with the label `here` that began with the next tag `first`: the action
again and again, until it is left. The value is the one of the `break`. `limit` is
for `Mem.sweep`. -/
def iterate (here : Option SymId) (first : Tag) (a : Act Unit) : Nat → (limit : Nat := 16) → Act Val
  | 0, _, m => (.ResTimeout, m)
  | n + 1, limit, m =>
    let (m, limit) := m.sweep first limit
    match a m with
    | (.ResVal _, m) => iterate here first a n limit m
    | (.ResContinue l, m) => if jumps_here here l then iterate here first a n limit m else (.ResContinue l, m)
    | (.ResBreak l v, m) => if jumps_here here l then (.ResVal v, m) else (.ResBreak l v, m)
    | (.ResReturn v, m) => (.ResReturn v, m)
    | (.ResPanic r, m) => (.ResPanic r, m)
    | (.ResTimeout, m) => (.ResTimeout, m)
    | (.ResStuck w, m) => (.ResStuck w, m)

/-- A block with the label `here`, which `break` may leave. -/
def catch_break (here : SymId) (a : Act Val) : Act Val := fun m =>
  match a m with
  | (.ResBreak (some l) v, m) => if l = here then (.ResVal v, m) else (.ResBreak (some l) v, m)
  | r => r

/-- `catch_unwind`: whether the action came to its end. -/
def catch_panic (a : Act Unit) : Act Bool := fun m =>
  match a m with
  | (.ResPanic _, m) => (.ResVal false, m)
  | r => bind_v (fun _ => r) (fun _ => pure true) m

def expect_bool : Val → Act Bool
  | .VBool b => return b
  | _ => stuck

/-- A temporary of type `t`. One that is kept in the value of a constant or a static
gets a cell of its own. -/
def temporary (cx : Ctx) (ext : Bool) (t : Ty) (v : Val) : Act Pointer := do
  if ext && cx.static then return { root := .StaticCell (← alloc_static t v true) } else alloc_temp ext t v

/-! ## Closures -/

/-- The place that a closure captures, from the variable on. -/
def captured_place : List CaptureStep → Pointer → Act Pointer
  | [], p => return p
  | .Field f :: way, p => do captured_place way (← part_place p f)
  | .Deref :: way, p => do captured_place way (← deref_place p)

/-- `RL_Execute.capture_value`: the closure for an expression, with its captures
taken from the variables. -/
def make_closure (cx : Ctx) (moved : Bool) (args : List (Pat × Option Ty)) (rt : Option Ty) (body : Expr) :
    Act Val := do
  let (captures, code) ← require_v (closure_code cx.ge cx.module cx.theta cx.self moved args rt body)
  let vs ← captures.mapM fun ((x, way), t, mode) => do
    let p ← captured_place way (← require_v (cx.vars.lookup x))
    match mode with
    | none => take_value cx.ge t p
    | some m => make_ref cx.ge m t p
  return .VClosure { code with copy := (code.types.zip vs).all fun (t, v) => match t with
      | .TyDynFn _ _ => callable_copy v
      | _ => builtin_copy cx.ge t } (code.names.zip vs)

/-- The variables for the captures of the closure at a place. -/
def capture_env (code : ClosureCode) (captures : List (SymId × Val)) (p : Pointer) : Act Venv :=
  captures.mapM fun (i, _) => do
    let q := p.sub (.NamedField i)
    return (Name.Gen i, ← if code.borrowed.contains i then deref_place q else pure q)

/-! ## Values made from their parts -/

/-- `RL_Execute.constructor_value`: the constructor `path` of the type `t` with
positional fields. -/
def construct (path : PathId) (t : Ty) (vs : List Val) : Act Val := do
  return .VCtor (← require_v (adt_of t)) (last_name path) vs

/-- A constructor as a function. -/
def construct_applied (ge : Genv) (path : PathId) (ts : List Ty) (vs : List Val) : Act Val := do
  let (adt, _) ← require_v (ge.ctor_table.lookup path)
  return .VCtor ⟨adt, canon_tys ts⟩ (last_name path) vs

/-- The fields of a struct in the order of their declaration, which is the order
they are dropped in. -/
def ordered_fields (ge : Genv) (path : PathId) (fs : List (SymId × Val)) : Act (List (SymId × Val)) := do
  match ge.ctor_table.lookup path with
  | some (_, .FNamed gs) => gs.mapM fun (_, n, _) => return (n, ← require_v (fs.lookup n))
  | _ => stuck

/-! ## Pointers -/

/-- The raw pointer `p` of a place `*p`. The address of the place is `p` itself,
whatever is there. -/
def raw_target (e : Expr) : Option Expr :=
  match e.kind with
  | .EUnOp .OpDeref p => match typeof_expr p with
    | some (.TyPtr _ _) => some p
    | _ => none
  | _ => none

/-- `&raw const` or `&raw mut` of a place of type `t`. -/
def address_of (t : Ty) (p : Pointer) : Act Val := look (·.raw t p)

/-- The pointer `p` to a `u` as a pointer to a `t`. -/
def cast_pointer (u t : Ty) (p : Pointer) : Act Pointer := do
  if same_ty u t then return p else look (·.retype (cells_of_slice t) p)

/-- `eval_builtin`, also for a cell with a slice in it. -/
def call_builtin (ge : Genv) (d : Dropper) (user : AdtId → Option (Pointer → Act Val)) (f : Builtin) (ts : List Ty)
    (vs : List Val) : Act Val := do
  let inside := fun (v : Val) (t : Ty) => do cast_pointer (.TyLib .Cell t) t (← target v)
  match f, ts, vs with
  | .CellAsPtr, [.TySlice t], [v] | .UnsafeCellGet, [.TySlice t], [v] => do
    let p ← inside v (.TySlice t)
    look (·.raw (.TySlice t) p)
  | .CellGetMut, [.TySlice t], [v] | .UnsafeCellGetMut, [.TySlice t], [v] => do
    make_ref ge .Mut (.TySlice t) (← inside v (.TySlice t))
  | _, _, _ => eval_builtin ge d user f (ts.map cells_of_slice) vs

/-- The length of a pointer to a `u` with the length `n`, as a pointer to a `t`. -/
def new_length (u t : Ty) (n : Option Nat) : Option Nat :=
  match t, u with
  | .TySlice _, .TyArray _ k => some k
  | .TySlice _, _ | .TyStr, _ => n
  | _, _ => none

/-- `e as t` for a value of type `u`. The coercion of a reference to an array to one to
a slice is a cast, too. -/
def cast_value (ge : Genv) (u t : Ty) (v : Val) : Act Val := do
  match t, u, v with
  -- A cast looks for the function.
  | _, .TyFn _ _ _, .VPtr _ => stuck .Invalid
  | _, .TyFn _ _ _, .VAddr .. => stuck .NoStorage
  | .TyInt i, .TyAdt _ _, .VCtor c n _ => return .VInt i (cast_int i (← require_v ((discriminants ge c.path).lookup n)))
  | .TyInt i, _, .VPtr p => return .VInt i (cast_int i (← expose_pointer p))
  | .TyInt i, _, .VAddr n .. => return .VInt i (cast_int i n)
  | .TyInt i, .TyFn _ _ _, _ => return .VInt i (cast_int i (← expose_pointer (← function_cell v)))
  | .TyPtr _ t, .TyFn _ _ _, _ => return .VPtr (← look (·.retype t (← function_cell v)))
  | .TyPtr _ t, .TyPtr _ u, .VAddr n length e => return .VAddr n (new_length u t length) e
  | .TyInt i, _, _ => emit (eval_cast i v)
  | .TyPtr _ t, .TyPtr _ u, .VPtr p => return .VPtr (← cast_pointer u t p)
  | .TyPtr _ t, .TyRef _ _ u, .VRef _ p => do
    match ← look (·.raw u p) with
    | .VAddr n length e => return .VAddr n (new_length u t length) e
    | .VPtr p => return .VPtr (← cast_pointer u t p)
    | _ => stuck
  | .TyPtr _ t, .TyInt _, .VInt _ n => from_exposed t n.toNat
  | .TyRef _ _ (.TySlice t), .TyRef _ _ u, .VRef m p => return .VRef m (← cast_pointer u (.TySlice t) p)
  | .TyBox (.TySlice t), .TyBox u, .VBox p => return .VBox (← cast_pointer u (.TySlice t) p)
  | _, _, _ => return v

/-- The order of two raw pointers of the type `t`, or whether they are equal: by their addresses, and
then by their lengths, if they lead to slices. -/
def compare_pointers (t : Ty) (op : Bop) (v w : Val) : Act Val := do
  let (a, b) ← match v, w with
    | .VPtr p, .VPtr q => do
      match ← look (·.place p), ← look (·.place q), p.root == q.root with
      | some (_, i), some (_, j), true => pure (i, j)
      | _, _, _ => do pure (Int.ofNat (← address_number p), Int.ofNat (← address_number q))
    | _, _ => do pure (← number v, ← number w)
  let slices := t matches .TyPtr _ (.TySlice _) | .TyPtr _ .TyStr
  let length := fun (v : Val) => match v with
    | .VPtr p => if slices then (p.elems.map (·.2)).getD 0 else 0
    | .VAddr _ length _ => length.getD 0
    | _ => 0
  if a = b then emit (int_binop op .Usize (length v) .Usize (length w)) else emit (int_binop op .Usize a .Usize b)
where
  number : Val → Act Int
    | .VAddr n .. => return n
    | .VPtr p => do return (← address_number p)
    | v => do return (← address_number (← function_cell v))

/-- `v op w`, where `v` is of type `t`. -/
def binary_value (t : Ty) (op : Bop) (v w : Val) : Act Val :=
  match v, w with
  | .VPtr _, _ | .VAddr .., _ | .VFunction _, _ | .VClosure _ _, _ => compare_pointers t op v w
  | _, _ => emit (eval_bop op v w)

/-! ## What is called -/

/-- `RL_Execute.callable`: a function, or a closure, as the reference its body
gets or as a value. -/
inductive Callee
  | Function (key : FnKey)
  | Closure (code : ClosureCode) (captures : List (SymId × Val)) (self : Val)

/-- A reference to a callable is a callable, too, and has its type
(`impl Fn for &F`): the place of the callable itself. -/
def callee_place : Nat → Pointer → Act Pointer
  | 0, _ => emit .ResTimeout
  | k + 1, p => do
    match ← peek_place p with
    | .VRef _ _ => do callee_place k (← deref_place p)
    | _ => return p

/-- The callable at a place, ready to be called. It is taken before the arguments
are evaluated. -/
def callee_at (fuel : Nat) (ge : Genv) (t : Ty) (p : Pointer) : Act Callee := do
  let p ← callee_place fuel p
  match ← peek_place p with
  | .VFunction key => do
    let _ ← read_place p
    return .Function key
  | .VClosure code caps => match code.mode with
    | some m => return .Closure code caps (← make_ref ge m t p)
    | none => return .Closure code caps (← if code.copy then read_place p else move_place p)
  -- A function pointer that is only a number, or that leads to something else.
  | .VAddr .. => stuck .NoStorage
  | .VPtr _ => stuck .Invalid
  | v => stuck ((flaw v).getD .Unknown)

/-- The arguments `vs` of the types `ts` for the parameters of the types `ps`. -/
def pass_arguments : List Ty → List Ty → List Val → Act (List Val)
  | t :: ts, p :: ps, v :: vs => do
    let v ← transmute t p v
    return v :: (← pass_arguments ts ps vs)
  | _, _, vs => return vs

/-- The place of the static `p`, as it is used in an expression. One that is not `mut` is a shared
reference, so that only what is in a cell may be written. -/
def lend_static (prog : Program) (p : PathId) (q : Pointer) : Act Pointer :=
  match prog.statics.lookup p with
  | some (.Shared, t, _) =>
    let parts := frozen_parts prog.ge (type_fuel prog.ge t) t
    if parts.any (·.2) && parts.any (!·.2) then reborrow .Shared none parts q else return q
  | _ => return q

/-- The scope of a call. If there are references among the arguments, the call has a
slot, which stands for it as long as it goes on (`Guard`), and is the last one to end. -/
def call_scope (d : Dropper) (vs : List Val) (a : Option Nat → Act Val) : Act Val :=
  if !any_borrow_list (fun _ => true) vs then local_scope d (a none)
  else local_scope d do
    let i ← next_slot
    let _ ← alloc_slot .TyUnit .Moved
    guarded_call (local_scope d (a (some i)))

/-- The value of an argument in its slot. The references in it are made again for the
call, and protected until it ends. -/
def alloc_argument (ge : Genv) (call : Option Nat) (t : Ty) (v : Val) : Act Pointer := do
  if has_pointer v then alloc_slot t (.Alive (← retag ge call t v)) else alloc_slot t (value_slot v)

/-- The arguments of a function of the library. As for every call, the references are made again,
which is only seen after the call if one leads to a cell: a write by others ends it then. -/
def library_arguments (ge : Genv) : List Expr → List Val → Act (List Val)
  | e :: es, v :: vs => do
    let v ← match v, typeof_expr e with
      | .VRef .Mut p, some (.TyRef _ _ u) =>
        if has_cell ge (type_fuel ge u) u then pure (.VRef .Mut (← lend ge .Mut u p)) else pure v
      | .VBox p, some (.TyBox u) =>
        if has_cell ge (type_fuel ge u) u then pure (.VBox (← lend ge .Mut u p)) else pure v
      | _, _ => pure v
    return v :: (← library_arguments ge es vs)
  | _, vs => return vs

/-- `RL_Execute.bind_args`: the parameters get the arguments. A parameter that is
a pattern has a slot for the argument, too. -/
def bind_args (ge : Genv) (call : Option Nat) : List (Pat × Ty) → List Val → Act Venv
  | [], [] => return []
  | (p, t) :: ps, v :: vs => do
    let slot ← alloc_argument ge call t v
    let env ← match p with
      | .PVar _ x => pure [(x, slot)]
      | .PWild => pure []
      | _ => bind_value ge p t slot
    return (← bind_args ge call ps vs) ++ env
  | _, _ => stuck

/-! ## Evaluation -/

def type_of (e : Expr) : Act Ty := require_v (typeof_expr e)

mutual

/-- `Drop::drop` for the types that implement it. -/
def dropper (fuel : Nat) (prog : Program) : Dropper :=
  match fuel with
  | 0 => { fuel := 0, user := fun c => (prog.drops.lookup c).map fun _ _ => emit .ResTimeout }
  | k + 1 => { fuel := k, lend := while_lent prog.ge, user := fun c => (prog.drops.lookup c).map fun key p => do
      let _ ← call_function k prog key [.VRef .Mut p] }
termination_by structural fuel

/-- `Clone::clone` for the types that implement it themselves. -/
def cloner (fuel : Nat) (prog : Program) (c : AdtId) : Option (Pointer → Act Val) :=
  match fuel with
  | 0 => (prog.clones.lookup c).map fun _ _ => emit .ResTimeout
  | k + 1 => (prog.clones.lookup c).map fun key p => call_function k prog key [.VRef .Shared p]
termination_by structural fuel

/-- `RL_Execute.eval_expr`: the value of an expression. -/
def eval_expr (fuel : Nat) (cx : Ctx) (ext : Bool) (e : Expr) : Act Val :=
  match fuel with
  | 0 => emit .ResTimeout
  | k + 1 => do
    let ge := cx.ge
    let d := dropper k cx.prog
    let t ← type_of e
    let value := eval_expr k cx false
    let path := fun p ts =>
      if cx.prog.is_function ge p then return .VFunction (function_key ge p ts)
      else match cx.prog.consts.lookup p with
        | some x => eval_expr k { prog := cx.prog, ge := cx.prog.ge, module := p.dropLast, static := true } true x
        | none => match ge.ctor_table.lookup p with
          | some (_, .FUnit) => construct p t []
          | some (_, .FTuple _) => return .VFunction (.Fn p (canon_tys ts) [])
          | _ => stuck
    if is_place cx.prog e.kind then do transfer ge t (← eval_place k cx .Shared false e)
    else match e.kind with
    | .ELit l => literal t l
    | .EVar (.Global _ p) => path p []
    | .EPath p ts => do path (← require_v p.resolved_path) ts
    | .EUnOp .OpNeg (.mk (.ELit (.LInt n s)) _) => emit (literal_val t (.LInt (-n) s))
    | .EUnOp op a => do emit (eval_uop op (← value a))
    -- The temporaries of an operand of `&&` and `||` end with it.
    | .EBinOp .OpAnd a b => do
      if ← expect_bool (← local_scope d (value a)) then local_scope d (value b) else return .VBool false
    | .EBinOp .OpOr a b => do
      if ← expect_bool (← local_scope d (value a)) then return .VBool true else local_scope d (value b)
    | .EBinOp op a b => do
      let v ← value a
      binary_value (← type_of a) op v (← value b)
    | .ECast a _ => do
      let v ← eval_expr k cx ext a
      cast_value ge (← type_of a) t v
    | .EIdentity _ _ a => eval_expr k cx ext a
    | .EBorrow m a => do
      let u ← type_of a
      let p ← if is_place cx.prog a.kind then eval_place k cx m ext a
        else if promoted cx.prog m a then do
          let v ← value a
          if needs_drop d v || has_cell ge (type_fuel ge u) u then temporary cx ext u v
          else pure { root := .StaticCell (← alloc_static u v (m == .Mut)) }
        else eval_place k cx m ext a
      match t with
      | .TyRef _ _ (.TySlice w) => do
        let q ← follow_all ge m u p
        make_ref ge m (.TySlice w) (match pointee_type u with
          | .TyArray _ n => q.all_elements n
          | _ => q)
      | _ => make_ref ge m u p
    | .EAddrOf m a => match raw_target a with
      | some p => value p
      | none => do address_of (← type_of a) (← eval_place k cx m ext a)
    | .ETuple [] => return .VUnit
    | .ETuple es | .EArray es => return .VTuple (← eval_exprs k cx ext es)
    | .ERepeat (.mk (.EConst b) t) n => return .VTuple (← eval_exprs k cx ext (List.replicate n (.mk (.EConst b) t)))
    | .ERepeat a n => do
      let v ← value a
      if n = 0 then discard d v
      return .VTuple (List.replicate n v)
    | .ECtor p _ es => do construct (← require_v p.resolved_path) t (← eval_exprs k cx ext es)
    | .EStruct p _ fs => do
      let q ← require_v p.resolved_path
      let vs ← eval_exprs k cx ext (fs.map (·.2))
      if is_union ge q then make_union t (← require_v (fs.head?.bind (typeof_expr ·.2))) (vs.headD .VHole)
      else return .VStruct (← require_v (adt_of t)) q (← ordered_fields ge q ((fs.map (·.1)).zip vs))
    | .EBoxNew _ a => do
      let v ← value a
      return .VBox { root := .HeapCell (← alloc_heap (← type_of a) (.Alive v)) }
    | .ERcNew _ a => do
      let v ← value a
      return .VRc { root := .HeapCell (← alloc_counted (← type_of a) v) }
    | .EMethod a _ _ _ _ => do
      let p ← eval_place k cx .Shared false a
      let goal := canon_ty t
      let q ← follow_until ge .Shared (canon_ty · == goal) (← type_of a) p
      clone_at (cloner k cx.prog) k q (← read_place q)
    | .EClosure mv args rt body => make_closure cx mv args rt body
    | .ETraitCall tr a n ts es => do
      let vs ← eval_exprs k cx false es
      call_function k cx.prog (method_key tr a n ts) vs
    | .ECall f _ es => eval_call k cx ext f es
    | .EBuiltin f ts es => do
      match f, ← eval_exprs k cx false es with
      | .CatchUnwind, [g, r] => do
        let t ← type_of (← require_v es.head?)
        let ok ← local_scope d <| catch_panic do
          let callee ← callee_at k ge t (← alloc_slot t (.Alive g))
          let v ← call_callee k cx.prog callee []
          write_place ((← follow r).sub (.TupleIdx 0)) v
        return .VBool ok
      | _, vs => do
        let vs ← if f matches .MemTransmute then pure vs else library_arguments ge es vs
        retag ge none t (← call_builtin ge d (cloner k cx.prog) f ts vs)
    | .EPanic none => emit (.ResPanic .ExplicitPanic)
    | .EPanic (some s) => emit (.ResPanic (.Message s.bytes))
    | .EBlock b | .EUnsafe b | .EConst b => eval_block k cx ext b
    | .ELabeled l a => match a.kind with
      | .ELoop b => eval_loop k cx (some l) b
      | .EWhile c b => eval_while k cx (some l) c b
      | _ => catch_break l (eval_expr k cx ext a)
    | .EBreak l none => emit (.ResBreak l .VUnit)
    | .EBreak l (some a) => do emit (.ResBreak l (← value a))
    | .EContinue l => emit (.ResContinue l)
    | .EReturn none => emit (.ResReturn .VUnit)
    | .EReturn (some a) => do emit (.ResReturn (← value a))
    | .EIf c b alt => do
      if ← expect_bool (← local_scope d (value c)) then eval_block k cx ext b
      else eval_else k cx ext alt
    | .EIfLet p a b alt => do
      match ← local_scope d (eval_chain k cx ext [(some p, a)] b) with
      | some v => return v
      | none => eval_else k cx ext alt
    | .EIfLetChain cs b alt => do
      match ← local_scope d (eval_chain k cx ext cs b) with
      | some v => return v
      | none => eval_else k cx ext alt
    | .EMatch a arms => do
      let p ← eval_place k cx (scrutinee_mut (arms.map fun | .mk p _ _ => p)) false a
      eval_arms k cx ext p (← type_of a) (arm_cases arms)
    | .ELoop b => eval_loop k cx none b
    | .EWhile c b => eval_while k cx none c b
    | .EAssign a rhs => do
      let v ← value rhs
      let p ← holding d v (eval_place k cx .Mut false a)
      -- An array expression is written element by element.
      if rhs.kind matches .EArray [] then return .VUnit
      if behind_pointer a then holding d v (may_assign d (← type_of a) p)
      else modify_mem (·.forget_unowned p)
      assign_place d p v
      check_written ge (← type_of a) p v
      return .VUnit
    | .EAssignOp op a rhs => do
      let v ← value rhs
      let p ← eval_place k cx .Mut false a
      write_place p (← binary_value (← type_of a) op (← read_place p) v)
      return .VUnit
    -- A range is an index; the others do not come out of the elaboration.
    | .ERange _ _ _ | .EAssocPath _ _ _ | .EVar _ | .EField _ _ | .EIndex _ _ | .ERepeatOf _ _ | .EFor _ _ _ | .ETry _
    | .ETraitPath _ _ _ _ => stuck
    | .EOffsetOf t fs => return .VInt .Usize (← require_v (offset_of ge fs t))
termination_by structural fuel

/-- `RL_Execute.eval_place`: the place an expression stands for, which is used as `m` says. A
value gets a slot, which with `ext` is kept for the variables of the `let`. -/
def eval_place (fuel : Nat) (cx : Ctx) (m : Mut) (ext : Bool) (e : Expr) : Act Pointer :=
  match fuel with
  | 0 => emit .ResTimeout
  | k + 1 =>
    if let some p := static_path cx.prog e.kind then do lend_static cx.prog p (← static_place k cx.prog p)
    else if !is_place cx.prog e.kind then do temporary cx ext (← type_of e) (← eval_expr k cx ext e)
    else match e.kind with
    | .EVar x => require_v (cx.vars.lookup x)
    | .EField a f => do
      let p ← eval_place k cx m ext a
      let t ← type_of a
      field_place cx.ge (pointee_type t) (← follow_all cx.ge m t p) f (← type_of e)
    | .EUnOp _ a => do
      let p ← eval_place k cx m ext a
      match ← type_of a with
      | .TyPtr _ t => target_of t (← read_place p)
      | t => deref_as cx.ge m t p
    | .EIndex a i => do
      let p ← eval_place k cx m ext a
      let t ← type_of a
      match i.kind with
      | .ERange lo hi kind => do
        let vs ← eval_exprs k cx false (lo.toList ++ hi.toList)
        let q ← lend cx.ge m (pointee_type t) (← follow_all cx.ge m t p)
        range_place q kind (if lo.isSome then vs.head? else none) (if hi.isSome then vs.getLast? else none)
      | _ => do
        let v ← eval_expr k cx false i
        match range_type cx.ge (← type_of i), v with
        | some (kind, start, stop), .VStruct _ _ fs =>
          let q ← lend cx.ge m (pointee_type t) (← follow_all cx.ge m t p)
          let ends := fs.map (·.2)
          range_place q kind (if start then ends.head? else none) (if stop then ends.getLast? else none)
        | _, _ => checked_index_place (← follow_all cx.ge m t p) v
    | _ => stuck
termination_by structural fuel

/-- The cell of a static. The first use gives it its value; until then the value
may only refer to its address. -/
def static_place (fuel : Nat) (prog : Program) (p : PathId) : Act Pointer :=
  match fuel with
  | 0 => emit .ResTimeout
  | k + 1 => do
    match ← look (·.statics.lookup p) with
    | some n => return { root := .StaticCell n }
    | none => do
      let (m, t, e) ← require_v (prog.statics.lookup p)
      let n ← alloc_static t .VHole (m == .Mut || has_cell prog.ge (type_fuel prog.ge t) t)
      modify_mem fun mem => { mem with statics := (p, n) :: mem.statics }
      let place : Pointer := { root := .StaticCell n }
      let v ← local_scope (dropper k prog) <|
        eval_expr k { prog, ge := prog.ge, module := p.dropLast, static := true } true e
      modify_mem (·.write place v)
      return place
termination_by structural fuel

/-- Expressions from left to right. -/
def eval_exprs (fuel : Nat) (cx : Ctx) (ext : Bool) (es : List Expr) : Act (List Val) :=
  match fuel with
  | 0 => emit .ResTimeout
  | k + 1 => match es with
    | [] => return []
    | e :: es => do
      let v ← eval_expr k cx ext e
      return v :: (← holding (dropper k cx.prog) v (eval_exprs k cx ext es))
termination_by structural fuel

def eval_loop (fuel : Nat) (cx : Ctx) (here : Option SymId) (b : Blk) : Act Val :=
  match fuel with
  | 0 => emit .ResTimeout
  | k + 1 => do
    let first ← look (·.next_tag)
    iterate here first (do let _ ← eval_block k cx false b) k
termination_by structural fuel

def eval_while (fuel : Nat) (cx : Ctx) (here : Option SymId) (c : Expr) (b : Blk) : Act Val :=
  match fuel with
  | 0 => emit .ResTimeout
  | k + 1 => do
    let first ← look (·.next_tag)
    iterate here first (do
      if ← expect_bool (← local_scope (dropper k cx.prog) (eval_expr k cx false c)) then do
        let _ ← eval_block k cx false b
      else emit (.ResBreak here .VUnit)) k
termination_by structural fuel

def eval_else (fuel : Nat) (cx : Ctx) (ext : Bool) (alt : Option Expr) : Act Val :=
  match fuel with
  | 0 => emit .ResTimeout
  | k + 1 => match alt with
    | none => return .VUnit
    | some e => local_scope (dropper k cx.prog) (eval_expr k cx ext e)
termination_by structural fuel

/-- The conditions of a let chain and then the block; `none` if one does not
hold. -/
def eval_chain (fuel : Nat) (cx : Ctx) (ext : Bool) (cs : List (Option Pat × Expr)) (b : Blk) : Act (Option Val) :=
  match fuel with
  | 0 => emit .ResTimeout
  | k + 1 => match cs with
    | [] => return some (← eval_block k cx ext b)
    | (none, c) :: cs => do
      if ← expect_bool (← local_scope (dropper k cx.prog) (eval_expr k cx false c)) then eval_chain k cx ext cs b
      else return none
    | (some p, a) :: cs => do
      let place ← eval_place k cx (scrutinee_mut [p]) false a
      let t ← type_of a
      match ← match_pattern cx.ge (pat_fuel p t) none p t place with
      | none => return none
      | some plan => do eval_chain k (cx.bind (← commit_bindings cx.ge plan)) ext cs b
termination_by structural fuel

/-- `RL_Execute.eval_arms`: the first arm that fits the value of type `t` at `p`. -/
def eval_arms (fuel : Nat) (cx : Ctx) (ext : Bool) (p : Pointer) (t : Ty) (cases : List (Pat × Option Expr × Expr)) :
    Act Val :=
  match fuel with
  | 0 => emit .ResTimeout
  | k + 1 => match cases with
    | [] => stuck .Invalid
    | (pat, guard, body) :: cases => do
      let d := dropper k cx.prog
      let run := fun plan => local_scope d do
        eval_expr k (cx.bind (← commit_bindings cx.ge plan)) ext body
      match ← match_pattern cx.ge (pat_fuel pat t) none pat t p, guard with
      | none, _ => eval_arms k cx ext p t cases
      | some plan, none => run plan
      | some plan, some g => do
        let holds ← local_scope d do eval_expr k (cx.bind (← guard_env cx.ge plan)) false g
        if ← expect_bool holds then run plan else eval_arms k cx ext p t cases
termination_by structural fuel

/-- `RL_Execute.eval_block`. -/
def eval_block (fuel : Nat) (cx : Ctx) (ext : Bool) (b : Blk) : Act Val :=
  match fuel with
  | 0 => emit .ResTimeout
  | k + 1 =>
    let (ge, m) := enter_block cx.ge cx.module b
    local_scope (dropper k cx.prog) (eval_stmts k { cx with ge, module := m } ext b.stmts b.tail)
termination_by structural fuel

def eval_stmts (fuel : Nat) (cx : Ctx) (ext : Bool) (ss : List Stmt) (tail : Option Expr) : Act Val :=
  match fuel with
  | 0 => emit .ResTimeout
  | k + 1 =>
    let d := dropper k cx.prog
    match ss with
    | [] => match tail with
      | none => return .VUnit
      | some e => eval_expr k cx ext e
    | s :: ss => match s with
      | .SExpr e _ => do
        local_scope d do discard d (← eval_expr k cx false e)
        eval_stmts k cx ext ss tail
      | .SReturn none => emit (.ResReturn .VUnit)
      | .SReturn (some e) => do emit (.ResReturn (← eval_expr k cx false e))
      | .SBreak => emit (.ResBreak none .VUnit)
      | .SContinue => emit (.ResContinue none)
      | .SLocalFn _ | .SLocalItem _ => eval_stmts k cx ext ss tail
      | .SLetElse _ _ _ _ => stuck
      | .SLet p _ none => do
        let env ← (pat_bindings p).mapM fun x => return (x, ← alloc_slot ((type_of_use x ss tail).getD .TyUnit) .Moved)
        eval_stmts k (cx.bind env) ext ss tail
      | .SLet p _ (some e) => do
        let slots := fun (env : Venv) => env.filterMap fun (_, q) => match q.root with
          | .StackSlot n => some n
          | _ => none
        let env ← let_scope d slots do
          match p with
          | .PVar _ x => do
            let v ← eval_expr k cx true e
            return [(x, ← alloc_slot (← type_of e) (value_slot v))]
          | _ => do
            -- `let ref x = e;` keeps `e` like `let x = &e;`.
            let ext := !(ref_bindings p).isEmpty
            let place ← if is_place cx.prog e.kind then eval_place k cx (scrutinee_mut [p]) ext e
              else do alloc_temp ext (← type_of e) (← eval_expr k cx true e)
            bind_value cx.ge p (← type_of e) place
        eval_stmts k (cx.bind env) ext ss tail
termination_by structural fuel

/-- A call. The callable is taken before the arguments are evaluated. -/
def eval_call (fuel : Nat) (cx : Ctx) (ext : Bool) (f : Expr) (es : List Expr) : Act Val :=
  match fuel with
  | 0 => emit .ResTimeout
  | k + 1 => do
    let ge := cx.ge
    let through := do
      let t ← type_of f
      let p ← eval_place k cx .Mut false f
      let callee ← callee_at k ge (pointee_type t) (← follow_all ge .Mut t p)
      let held := match callee with
        | .Closure _ _ v => v
        | _ => .VUnit
      let vs ← holding (dropper k cx.prog) held (eval_exprs k cx false es)
      match callee, pointee_type t with
      | .Function key, .TyFn how ts u => match cx.prog.instances.lookup key with
        | some i =>
          let ps := i.params.map (·.2)
          if !same_calls how.abi i.abi then stuck .Contract
          else if same_tys ts ps && same_ty i.ret u then call_callee k cx.prog callee vs
          else if callable_as ge ps i.ret ts u then do
            transmute i.ret u (← call_callee k cx.prog callee (← pass_arguments ts ps vs))
          else stuck .Contract
        | none => call_callee k cx.prog callee vs
      | _, _ => call_callee k cx.prog callee vs
    -- `call_once`: the callable is moved into the call, and what is left of it ends there.
    let once := fun (t : Ty) (a : Expr) => do
      let d := dropper k cx.prog
      let v ← eval_expr k cx false a
      let vs ← holding d v (eval_exprs k cx false es)
      local_scope d do
        let p ← alloc_temp false t v
        call_callee k cx.prog (← callee_at k ge (pointee_type t) (← follow_all ge .Mut t p)) vs
    let through := match f.kind with
      | .EIdentity [] [t] a => once t a
      | _ => through
    let path := match f.kind with
      | .EPath p ts => p.resolved_path.map (·, ts)
      | .EVar (.Global _ p) => some (p, [])
      | _ => none
    match path with
    | some (p, ts) =>
      if cx.prog.is_function ge p then do
        let vs ← eval_exprs k cx false es
        call_function k cx.prog (function_key ge p ts) vs
      else if has_key ge.ctor_table p then do construct_applied ge p ts (← eval_exprs k cx ext es)
      else through
    | none => through
termination_by structural fuel

def call_function (fuel : Nat) (prog : Program) (key : FnKey) (vs : List Val) : Act Val :=
  match fuel with
  | 0 => emit .ResTimeout
  | k + 1 => match prog.instances.lookup key with
    | some i =>
      catch_return <| call_scope (dropper k prog) vs fun call => do
        let env ← bind_args i.scope call i.params vs
        eval_block k { prog, ge := i.scope, module := i.module, theta := i.theta, self := i.self, vars := env, static := i.is_value }
          i.is_value i.body
    | none => match key with
      | .Fn p ts _ => construct_applied prog.ge p ts vs
      | _ => stuck
termination_by structural fuel

/-- `RL_Execute.call_value`. The body of a closure finds the captures in the
closure, which is its first argument. -/
def call_callee (fuel : Nat) (prog : Program) (callee : Callee) (vs : List Val) : Act Val :=
  match fuel with
  | 0 => emit .ResTimeout
  | k + 1 => match callee with
    | .Function key => call_function k prog key vs
    | .Closure code captures self =>
      catch_return <| call_scope (dropper k prog) (self :: vs) fun call => do
        let ge := { prog.ge with block_functions := code.blocks }
        let t := Ty.TyDynFn [] .TyUnit
        let slot ← alloc_argument ge call (match code.mode with
          | some m => .TyRef none m t
          | none => t) self
        let place ← match code.mode with
          | some _ => deref_place slot
          | none => pure slot
        let caps ← capture_env code captures place
        let env ← bind_args ge call code.params vs
        eval_expr k { prog, ge, module := code.module, theta := code.theta, self := code.self, vars := env ++ caps }
          false code.body
termination_by structural fuel

end

end RustLight
