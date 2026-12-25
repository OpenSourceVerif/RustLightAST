import RustLight.Semantics.Capture
import RustLight.Semantics.Pattern
import RustLight.Semantics.Builtin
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

/-- A temporary. One that is kept in the value of a constant or a static gets a
cell of its own. -/
def temporary (cx : Ctx) (ext : Bool) (v : Val) : Act Pointer := do
  if ext && cx.static then return { root := .StaticCell (← alloc_static v true) } else alloc_temp ext v

/-! ## Closures -/

/-- `RL_Execute.capture_value`: the closure for an expression, with its captures
taken from the variables. -/
def make_closure (cx : Ctx) (moved : Bool) (args : List (Pat × Option Ty)) (rt : Option Ty) (body : Expr) :
    Act Val := do
  let ge := cx.ge
  let free := (fv_ekind (.EClosure moved args rt body)).eraseDups
  let first := first_capture free
  let paths := (capture_paths free body).zipIdx.map fun ((key, t), i) => (key, t, first + i)
  let inner := rename_captures (paths.map fun (key, _, i) => (key, .Gen i)) body
  let uses := capture_uses ge inner
  let uses_of := fun i => (uses.filter fun (x, _, _) => x == .Gen i).map (·.2.2)
  let captures ← paths.mapM fun ((x, fs), t, i) => do
    let p := fs.foldl Pointer.sub (← require_v (cx.vars.lookup x))
    let mode := capture_mode moved (uses_of i)
    let v ← match mode with
      | none => transfer ge t p
      | some m => make_ref ge m t p
    let copy := match mode, t with
      | some m, _ => m == .Shared
      | none, .TyDynFn _ _ => callable_copy v
      | none, _ => builtin_copy ge t
    return (i, v, mode.isSome, copy)
  -- A place that is captured by reference is only taken through the reference.
  let own := captures.flatMap fun (i, _, by_ref, _) =>
    if by_ref then (uses_of i).filter (· == .Write) else uses_of i
  let params ← args.mapM fun (p, t) => return (p, ← require_v t)
  let code : ClosureCode := {
    module := cx.module, theta := cx.theta, self := cx.self, blocks := ge.block_functions
    borrowed := (captures.filter (·.2.2.1)).map (·.1), mode := closure_mode own
    copy := captures.all (·.2.2.2), params, body := inner }
  return .VClosure code (captures.map fun (i, v, _, _) => (i, v))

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

/-- `&raw const` or `&raw mut` of a place of type `t`. A literal gets a cell. -/
def address_of (t : Ty) (p : Pointer) : Act Val := do
  match ← look (·.peek p), array_type t with
  | some (.VStr bs), true => return .VPtr { root := .StaticCell (← alloc_static (.VStr bs) false) }
  | _, _ => return .VPtr p

/-- `e as t` for a value of type `u`. -/
def cast_value (ge : Genv) (u t : Ty) (v : Val) : Act Val := do
  let pointer := fun (p : Pointer) (u : Ty) => match u, t with
    | .TyArray _ _, .TyPtr _ (.TyArray _ _) => Val.VPtr p
    -- From an array or a slice to its first element, and back.
    | .TyArray _ _, .TyPtr _ (.TySlice _) => .VPtr p
    | .TyArray _ _, _ => .VPtr (p.sub (.TupleIdx 0))
    | .TySlice _, .TyPtr _ (.TySlice _) => .VPtr p
    | .TySlice _, _ => .VPtr (({ p with elems := none } : Pointer).sub (.TupleIdx ((p.elems.map (·.1)).getD 0)))
    | _, .TyPtr _ (.TyArray _ n) => match p.path.getLast? with
      | some (.TupleIdx i) => .VPtr { p with path := p.path.dropLast, elems := if i = 0 then none else some (i, n) }
      | _ => .VPtr p
    | _, _ => .VPtr p
  match t, v, u with
  | .TyInt i, .VCtor c n _, _ => do
    let some (.IEnum _ _ _ _ _ vs) := ge.adt_table.lookup c.path | stuck
    match vs.findIdx? (·.1 == n) with
    | some j => return .VInt i (cast_int i j)
    | none => stuck
  | .TyInt .Usize, .VAddr n, _ => return .VInt .Usize n
  | .TyInt i, _, _ => emit (eval_cast i v)
  | .TyPtr _ _, .VPtr p, .TyPtr _ u | .TyPtr _ _, .VRef _ p, .TyRef _ _ u => return pointer p u
  | .TyPtr _ _, .VInt .Usize n, _ => return .VAddr n.toNat
  | _, _, _ => return v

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
    | .VRef _ _ => do callee_place k (← there (← deref_place p))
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
  | .VHole => stuck .Uninit
  | _ => stuck

/-- The value of an argument in its slot. The references in it are made again for the
call, and protected as long as the slot lives. -/
def alloc_argument (ge : Genv) (t : Ty) (v : Val) : Act Pointer := do
  if has_pointer v then do
    let i ← next_slot
    let slot ← alloc_slot .Moved
    write_place slot (← retag ge (some i) t v)
    return slot
  else alloc_slot (value_slot v)

/-- `RL_Execute.bind_args`: the parameters get the arguments. A parameter that is
a pattern has a slot for the argument, too. -/
def bind_args (ge : Genv) : List (Pat × Ty) → List Val → Act Venv
  | [], [] => return []
  | (p, t) :: ps, v :: vs => do
    let slot ← alloc_argument ge t v
    let env ← match p with
      | .PVar _ x => pure [(x, slot)]
      | .PWild => pure []
      | _ => bind_value ge p t slot
    return (← bind_args ge ps vs) ++ env
  | _, _ => stuck

/-! ## Evaluation -/

def type_of (e : Expr) : Act Ty := require_v (typeof_expr e)

mutual

/-- `Drop::drop` for the types that implement it. -/
def dropper (fuel : Nat) (prog : Program) : Dropper :=
  match fuel with
  | 0 => { fuel := 0, user := fun c => (prog.drops.lookup c).map fun _ _ => emit .ResTimeout }
  | k + 1 => { fuel := k, user := fun c => (prog.drops.lookup c).map fun key p => do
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
      if (function_context ge p).isSome then return .VFunction (function_key ge p ts)
      else match cx.prog.consts.lookup p with
        | some x => eval_expr k { prog := cx.prog, ge := cx.prog.ge, module := item_module cx.prog.ge p, static := true } true x
        | none => match ge.ctor_table.lookup p with
          | some (_, .FUnit) => construct p t []
          | some (_, .FTuple _) => return .VFunction (.Fn p (canon_tys ts) [])
          | _ => stuck
    if is_place cx.prog e.kind then do transfer ge t (← eval_place k cx false e)
    else match e.kind with
    | .ELit l => emit (literal_val t l)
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
      emit (eval_bop op v (← value b))
    | .ECast a _ => do
      let v ← eval_expr k cx ext a
      cast_value ge (← type_of a) t v
    | .EIdentity _ _ a => eval_expr k cx ext a
    | .EBorrow m a => do
      let u ← type_of a
      let p ← if is_place cx.prog a.kind then eval_place k cx ext a
        else if m == .Shared && promotable cx.prog a then do
          let v ← value a
          if needs_drop d v || has_cell ge (type_fuel ge u) u then temporary cx ext v
          else pure { root := .StaticCell (← alloc_static v false) }
        else eval_place k cx ext a
      match t with
      | .TyRef _ _ (.TySlice _) => do make_ref ge m (pointee_type u) (← follow_all u p)
      | _ => make_ref ge m u p
    | .EAddrOf _ a => match raw_target a with
      | some p => value p
      | none => do address_of (← type_of a) (← eval_place k cx ext a)
    | .ETuple [] => return .VUnit
    | .ETuple es | .EArray es => return .VTuple (← eval_exprs k cx ext es)
    | .ERepeat a n => do
      let v ← value a
      if n = 0 then discard d v
      return .VTuple (List.replicate n v)
    | .ECtor p _ es => do construct (← require_v p.resolved_path) t (← eval_exprs k cx ext es)
    | .EStruct p _ fs => do
      let q ← require_v p.resolved_path
      let vs ← eval_exprs k cx ext (fs.map (·.2))
      return .VStruct (← require_v (adt_of t)) q (← ordered_fields ge q ((fs.map (·.1)).zip vs))
    | .EBoxNew _ a => do
      let v ← value a
      return .VBox (← alloc_heap (.Alive v)) 0
    | .ERcNew _ a => do
      let v ← value a
      return .VRc (← alloc_heap (.Alive v))
    | .EMethod a _ _ _ _ => do
      let p ← eval_place k cx false a
      let goal := canon_ty t
      let q ← follow_until (canon_ty · == goal) (← type_of a) p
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
          let callee ← callee_at k ge t (← alloc_slot (.Alive g))
          let v ← call_callee k cx.prog callee []
          write_place ((← follow r).sub (.TupleIdx 0)) v
        return .VBool ok
      | _, vs => do retag ge none t (← eval_builtin ge d (cloner k cx.prog) f ts vs)
    | .EPanic none => emit (.ResPanic .ExplicitPanic)
    | .EPanic (some s) => emit (.ResPanic (.Message s.bytes))
    | .EBlock b | .EUnsafe b => eval_block k cx ext b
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
      let p ← eval_place k cx false a
      eval_arms k cx ext p (← type_of a) (arm_cases arms)
    | .ELoop b => eval_loop k cx none b
    | .EWhile c b => eval_while k cx none c b
    | .EAssign a rhs => do
      let v ← value rhs
      let p ← holding d v (eval_place k cx false a)
      assign_place d p v
      return .VUnit
    | .EAssignOp op a rhs => do
      let v ← value rhs
      let p ← eval_place k cx false a
      write_place p (← emit (eval_bop op (← read_place p) v))
      return .VUnit
    -- A range is an index; the others do not come out of the elaboration.
    | .ERange _ _ _ | .EAssocPath _ _ _ | .EVar _ | .EField _ _ | .EIndex _ _ | .ERepeatOf _ _ | .EFor _ _ _ => stuck
termination_by structural fuel

/-- `RL_Execute.eval_place`: the place an expression stands for. A value gets a
slot, which with `ext` is kept for the variables of the `let`. -/
def eval_place (fuel : Nat) (cx : Ctx) (ext : Bool) (e : Expr) : Act Pointer :=
  match fuel with
  | 0 => emit .ResTimeout
  | k + 1 =>
    if let some p := static_path cx.prog e.kind then static_place k cx.prog p
    else if !is_place cx.prog e.kind then do temporary cx ext (← eval_expr k cx ext e)
    else match e.kind with
    | .EVar x => require_v (cx.vars.lookup x)
    | .EField a f => do
      let p ← eval_place k cx ext a
      return (← there (← follow_all (← type_of a) p)).sub f
    | .EUnOp _ a => do
      let q ← deref_place (← eval_place k cx ext a)
      if is_pointer (← type_of a) then there q else return q
    | .EIndex a i => do
      let p ← eval_place k cx ext a
      let q ← follow_all (← type_of a) p
      match i.kind with
      | .ERange lo hi kind => do
        let vs ← eval_exprs k cx false (lo.toList ++ hi.toList)
        range_place q kind (if lo.isSome then vs.head? else none) (if hi.isSome then vs.getLast? else none)
      | _ => do checked_index_place q (← eval_expr k cx false i)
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
      let n ← alloc_static .VHole (m == .Mut || has_cell prog.ge (type_fuel prog.ge t) t)
      modify_mem fun mem => { mem with statics := (p, n) :: mem.statics }
      let place : Pointer := { root := .StaticCell n }
      let v ← local_scope (dropper k prog) <|
        eval_expr k { prog, ge := prog.ge, module := item_module prog.ge p, static := true } true e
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
      let place ← eval_place k cx false a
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
    local_scope (dropper k cx.prog)
      (eval_stmts k { cx with ge := enter_block cx.ge cx.module b } ext b.stmts b.tail)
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
      | .SLocalFn _ | .SLocalStatic _ _ _ _ | .SLocalConst _ _ _ => eval_stmts k cx ext ss tail
      | .SLetElse _ _ _ _ => stuck
      | .SLet p _ none => do
        let env ← (pat_bindings p).mapM fun x => return (x, ← alloc_slot .Moved)
        eval_stmts k (cx.bind env) ext ss tail
      | .SLet p _ (some e) => do
        let slots := fun (env : Venv) => env.filterMap fun (_, q) => match q.root with
          | .StackSlot n => some n
          | _ => none
        let env ← let_scope d slots do
          match p with
          | .PVar _ x => return [(x, ← alloc_slot (value_slot (← eval_expr k cx true e)))]
          | _ => do
            let place ← if is_place cx.prog e.kind then eval_place k cx false e
              else do alloc_temp false (← eval_expr k cx true e)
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
      let p ← eval_place k cx false f
      let callee ← callee_at k ge (pointee_type t) (← follow_all t p)
      let held := match callee with
        | .Closure _ _ v => v
        | _ => .VUnit
      let vs ← holding (dropper k cx.prog) held (eval_exprs k cx false es)
      call_callee k cx.prog callee vs
    let path := match f.kind with
      | .EPath p ts => p.resolved_path.map (·, ts)
      | .EVar (.Global _ p) => some (p, [])
      | _ => none
    match path with
    | some (p, ts) =>
      if (function_context ge p).isSome then do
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
      catch_return <| local_scope (dropper k prog) do
        let env ← bind_args i.scope i.params vs
        eval_block k { prog, ge := i.scope, module := i.module, theta := i.theta, self := i.self, vars := env } false i.body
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
      catch_return <| local_scope (dropper k prog) do
        let ge := { prog.ge with block_functions := code.blocks }
        let t := Ty.TyDynFn [] .TyUnit
        let slot ← alloc_argument ge (match code.mode with
          | some m => .TyRef none m t
          | none => t) self
        let place ← match code.mode with
          | some _ => deref_place slot
          | none => pure slot
        let caps ← capture_env code captures place
        let env ← bind_args ge code.params vs
        eval_expr k { prog, ge, module := code.module, theta := code.theta, self := code.self, vars := env ++ caps }
          false code.body
termination_by structural fuel

end

end RustLight
