import RustLight.WholeCrate.Resolve
import RustLight.Elab.Infer

/-!
# The types of a whole crate

The last part of `theories/elab/RL_Typing.thy`: inference for all items of a crate of the monomorphic
fragment, and a check that reads the types back and accepts or rejects the tree.

A run does not use this folder. It elaborates the functions that it needs, one instance after the
other (`Program/Collect.lean`). The tests compare the verdicts here with those of Isabelle.
-/

namespace RustLight

/-! ## Inference -/

def inference_fuel : Nat → Inference
  | 0 => no_inference
  | k + 1 =>
    let prev := inference_fuel k
    let norm := fun ge m t => lift_i (decl_type ge m t) "the type of a `let` is not supported"
    { norm_at := norm, infer_node_at := infer_node prev, infer_body_at := infer_body_with (fun _ _ _ x => pure x) prev }

def infer_fn (ge : Genv) (m : PathId) (f : FnDecl) : Elab FnDecl :=
  infer_decl_with (inference_fuel (body_fuel (blk_size f.body))) ge m f

def infer_leaf (ge : Genv) (m : PathId) : Item → Elab Item
  | .IFn f => return .IFn (← infer_fn ge m f)
  | .IConst v n t e => do
    let some u := decl_type ge m t | throw "the type of a constant is not supported"
    let (x, s) ← ((inference_fuel (body_fuel (expr_size e))).infer_node_at ge m [] u e (some u)).run {}
    let final ← finish_inference ge s
    let typed := map_expr (fill_annotation final) x
    if fold_expr concrete_slot typed then return .IConst v n t typed
    else throw "a type of the constant is not in the monomorphic fragment"
  | .IImpl a [] none t [] fs => return .IImpl a [] none t [] (← fs.mapM (infer_fn ge m))
  | i => if wf_mono_item i then return i else throw "the item is not in the monomorphic fragment"

mutual

def infer_item (ge : Genv) (m : PathId) : Item → Elab Item
  | .IMod v n (some xs) => return .IMod v n (some (← infer_items ge (m ++ [n]) xs))
  | .IAttributed attrs x => return .IAttributed attrs (← infer_item ge m x)
  | .IModuleLints lints xs => return .IModuleLints lints (← infer_items ge m xs)
  | i => infer_leaf ge m i

def infer_items (ge : Genv) (m : PathId) : List Item → Elab (List Item)
  | [] => return []
  | i :: is => return (← infer_item ge m i) :: (← infer_items ge m is)

end

def infer_crate (ge : Genv) (c : Crate) : Elab Crate := do
  let ms ← c.modules.mapM fun (md : Module) => do
    let items ← infer_items ge md.path md.items
    return ({ md with items := items } : Module)
  return { c with modules := ms }

/-! ## Checking

Every expression has a type; it is checked against those of its parts. -/

def accepts (expected actual : Ty) : Bool := actual == expected || actual == .TyNever

def has_type (e : Expr) (t : Ty) : Bool := match typeof_expr e with
  | some u => accepts t u
  | none => false

def call_types : List Expr → List Ty → Bool
  | [], [] => true
  | e :: es, t :: ts => has_type e t && call_types es ts
  | _, _ => false

def stmt_flow : Stmt → Bool
  | .SReturn _ => true
  | .SExpr e _ => typeof_expr e == some .TyNever
  | _ => false

def block_type : Blk → Option Ty
  | .mk ss tail =>
    if ss.any stmt_flow then some .TyNever
    else match tail with
      | none => some .TyUnit
      | some e => typeof_expr e

def block_accepts (b : Blk) (t : Ty) : Bool := match block_type b with
  | some u => accepts t u
  | none => false

def annotated_rule (ge : Genv) (m : PathId) (env : LocalTypes) (k : EKind) (t : Ty) : Bool :=
  let signed := fun u => match u with
    | Ty.TyInt i => signed_ty i
    | _ => false
  match k with
  | .ELit l => lit_type (some t) l == some t
  | .EVar x => var_type ge env x == some t
  | .EPath p ts => ts.isEmpty && p.resolved_path.bind (global_type ge) == some t
  | .ETuple xs => (xs.mapM typeof_expr).map .TyTuple == some t
  | .ECall f ts args => ts.isEmpty && match typeof_expr f with
      | some (.TyDynFn ps u) => t == u && call_types args ps
      | _ => false
  | .ECtor p ts xs => ts.isEmpty && match p.resolved_path.bind (ctor_sig ge) with
      | some (.FTuple _, us, u) => u == t && call_types xs us
      | some (.FUnit, [], u) => u == t && xs.isEmpty
      | _ => false
  | .EStruct p ts fs => ts.isEmpty && match p.resolved_path.bind (ctor_sig ge) with
      | some (.FNamed gs, us, u) => u == t && distinct (fs.map (·.1)) && fs.length == gs.length &&
          fs.all fun (n, e) => match ((gs.map (·.2.1)).zip us).lookup n with
            | none => false
            | some v => has_type e v
      | _ => false
  | .EField e f => (typeof_expr e).bind (project_ty ge · f) == some t
  | .EUnOp op e => match typeof_expr e with
      | some u => match op with
        | .OpDeref => deref_type u == some t
        | .OpNot => u == t && (integer_ty u || u == .TyBool)
        | .OpNeg => u == t && signed u
      | none => false
  | .EBinOp op l r => match typeof_expr l, typeof_expr r with
      | some a, some b => binary_type op a b == some t
      | _, _ => false
  | .ECast e u => decl_type ge m u == some t && integer_ty t && match typeof_expr e with
      | some a => integer_ty a || a == .TyBool
      | none => false
  | .EBorrow mode e => (typeof_expr e).map (.TyRef none mode) == some t
  | .EMethod e n ts args target => n == SYM_CLONE && ts.isEmpty && args.isEmpty && target == some [SYM_CLONE] &&
      (typeof_expr e).bind (clone_result ge) == some t
  | .EBoxNew path e => standard_new ge m path .CBox && (typeof_expr e).map .TyBox == some t
  | .ERcNew path e => standard_new ge m path .CRc && (typeof_expr e).map .TyRc == some t
  | .EIdentity p ts e => typeof_expr e == some t && standard_path ge m p ["std", "convert", "identity"] false &&
      match ts with
        | [] => true
        | [u] => decl_type ge m u == some t
        | _ => false
  | .EPanic _ => standard_panic_macro ge m && t == .TyNever
  | .EBlock b => block_type b == some t
  | .EIf c b alt => has_type c .TyBool && block_accepts b t && match alt with
      | none => t == .TyUnit
      | some e => has_type e t
  | .EIfLet _ _ b alt => block_accepts b t && match alt with
      | none => t == .TyUnit
      | some e => has_type e t
  | .EMatch _ arms => !arms.isEmpty && arms.all fun arm => match arm with
      | .mk _ _ body => has_type body t
  | .EAssign e rhs => t == .TyUnit && assign_writable env e && match typeof_expr e with
      | some u => has_type rhs u
      | none => false
  | .EAssignOp op e rhs => t == .TyUnit && compound_operator op && compound_writable env e &&
      match typeof_expr e, typeof_expr rhs with
        | some u, some v => binary_type op u v == some u
        | _, _ => false
  | _ => false

/-- The parameters and the type of the result of a function declaration, and
then its body. -/
def check_decl_with (test : Genv → PathId → LocalTypes → Ty → List Stmt → Option Expr → Bool) (ge : Genv)
    (m : PathId) (f : FnDecl) : Bool :=
  let sig := f.sig
  sig.gparams.isEmpty && sig.preds.isEmpty &&
    match sig.args.mapM (fun (p, t) => do pattern_types ge p (← decl_type ge m t)),
        decl_type ge m (sig.ret.getD .TyUnit) with
    | some bs, some ret =>
      let (ge, m) := enter_block ge m f.body
      test ge m bs.flatten ret f.body.stmts f.body.tail && block_accepts f.body ret
    | _, _ => false

mutual

def check_expr (fuel : Nat) (ge : Genv) (m : PathId) (env : LocalTypes) (ret : Ty) (e : Expr) : Bool :=
  match fuel with
  | 0 => false
  | k + 1 =>
    let check := fun e => check_expr k ge m env ret e
    let block := fun (bs : LocalTypes) (b : Blk) =>
      let (ge, m) := enter_block ge m b
      check_stmts k ge m (bs ++ env) ret b.stmts b.tail
    (match typeof_expr e with
      | none => false
      | some t => annotated_rule ge m env e.kind t) &&
    match e.kind with
    | .ETuple es | .ECtor _ _ es => es.all check
    | .EStruct _ _ fs => fs.all fun (_, e) => check e
    | .EUnOp .OpNeg (.mk (.ELit (.LInt n suffix)) inner_ann) => match typeof_expr e with
      | some (.TyInt i) => inner_ann == some (.TyInt i) && lit_in_range true (.TyInt i) (.LInt n suffix)
      | _ => false
    | .EField e _ | .EUnOp _ e | .ECast e _ | .EBorrow _ e | .EMethod e _ _ _ _ | .EBoxNew _ e | .ERcNew _ e
    | .EIdentity _ _ e => check e
    | .EBinOp _ a b | .EAssign a b | .EAssignOp _ a b => check a && check b
    | .ECall f _ args => check f && args.all check
    | .EBlock b => block [] b
    | .EIf e b alt => check e && block [] b && alt.all check
    | .EIfLet p e b alt => check e && alt.all check && match (typeof_expr e).bind (pattern_types ge p) with
      | none => false
      | some bs => block bs b
    | .EMatch e arms => check e && match typeof_expr e with
      | none => false
      | some u => arms.all fun arm => match arm with
        | .mk p g body => match pattern_types ge p u with
          | none => false
          | some bs =>
            let sub := fun e => check_expr k ge m (bs ++ env) ret e
            sub body && g.all fun c => sub c && has_type c .TyBool
    | _ => true
termination_by structural fuel

def check_stmts (fuel : Nat) (ge : Genv) (m : PathId) (env : LocalTypes) (ret : Ty) (ss : List Stmt)
    (tail : Option Expr) : Bool :=
  match fuel with
  | 0 => false
  | k + 1 =>
    let check := fun e => check_expr k ge m env ret e
    match ss with
    | [] => tail.all check
    | s :: ss =>
      let next := fun (bs : LocalTypes) => check_stmts k ge m (bs ++ env) ret ss tail
      match s with
      | .SLet p a init =>
        let expected := match a with
          | none => init.bind typeof_expr
          | some t => decl_type ge m t
        match expected with
        | none => false
        | some t => init.all (fun e => check e && has_type e t) && match pattern_types ge p t with
          | some bs => next (uninitialized_bindings init bs)
          | none => false
      | .SExpr e _ => check e && check_stmts k ge m (after_assignment e env) ret ss tail
      | .SReturn none => ret == .TyUnit && next []
      | .SReturn (some x) => check x && has_type x ret && next []
      | .SLocalFn f => check_decl_with (fun ge m env ret ss tail => check_stmts k ge m env ret ss tail) ge m f && next []
      | _ => false
termination_by structural fuel

end

def check_fn (ge : Genv) (m : PathId) (f : FnDecl) : Bool :=
  check_decl_with (check_stmts (body_fuel (blk_size f.body))) ge m f

def check_item (ge : Genv) (m : PathId) : Item → Bool
  | .IFn f => check_fn ge m f
  | .IConst _ _ t e => match decl_type ge m t with
    | none => false
    | some u => check_expr (body_fuel (expr_size e)) ge m [] u e && has_type e u
  | .IMod _ _ (some _) => false
  | .IImpl _ gs tr t ws fs => gs.isEmpty && tr.isNone && wf_mono_ty t && ws.isEmpty && fs.all (check_fn ge m)
  | i => wf_mono_item i

def check_module (ge : Genv) (md : Module) : Bool :=
  wf_mono_items md.items && (module_items md).all fun (q, i) => check_item ge q i

/-- Inference followed by the check: a crate of the monomorphic fragment, whose
names are resolved, with the type of every expression. -/
def elaborate_crate (ge : Genv) (c : Crate) : Elab Crate := do
  let c' ← infer_crate ge c
  if !same_source c c' then throw "inference has changed the source"
  if c'.modules.all (check_module ge) then return c' else throw "the result of inference does not check"

end RustLight
