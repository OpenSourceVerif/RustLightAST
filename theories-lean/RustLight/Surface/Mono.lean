import RustLight.Surface.Util

/-!
# The monomorphic fragment

The predicate `wf_mono` of `theories/syntax/RL_Syntax_Util.thy`: what the
elaboration of a whole crate (`Elab/Typing.lean`) accepts. No generics, traits,
closures, arrays or loops. The elaboration of one instance of a function
(`Elab/CheckInstance.lean`), which running a program uses, is not limited to it.
-/

namespace RustLight

mutual

def wf_mono_ty : Ty → Bool
  | .TyUnit | .TyBool | .TyInt _ | .TyNever => true
  | .TyTuple ts => wf_mono_tys ts
  | .TyRef _ _ t | .TyBox t | .TyRc t => wf_mono_ty t
  | .TyContainer _ k t => k != .CPhantom && wf_mono_ty t
  | .TyAdt _ ts => ts.isEmpty
  | _ => false

def wf_mono_tys : List Ty → Bool
  | [] => true
  | t :: ts => wf_mono_ty t && wf_mono_tys ts

end

def wf_mono_lit : Lit → Bool
  | .LUnit | .LBool _ | .LInt _ _ | .LByte _ => true
  | _ => false

mutual

def wf_mono_pat : Pat → Bool
  | .PWild | .PRawIdent _ | .PVar _ _ | .PCtor _ none => true
  | .PAt _ _ p | .PRef _ p => wf_mono_pat p
  | .PLit l => wf_mono_lit l
  | .PTuple ps | .PCtor _ (some ps) | .POr ps => wf_mono_pats ps
  | .PAssocUnit _ _ _ => false
  | .PStruct _ fs _ => wf_mono_field_pats fs
  | .PRange lo _ hi => lo.all wf_mono_lit && hi.all wf_mono_lit
  | .PSlice _ _ _ | .PByRef _ _ => false

def wf_mono_pats : List Pat → Bool
  | [] => true
  | p :: ps => wf_mono_pat p && wf_mono_pats ps

def wf_mono_field_pats : List (SymId × Pat) → Bool
  | [] => true
  | (_, p) :: fs => wf_mono_pat p && wf_mono_field_pats fs

end

def wf_mono_fields : Fields → Bool
  | .FUnit => true
  | .FTuple fs => fs.all fun (_, t) => wf_mono_ty t
  | .FNamed fs => fs.all fun (_, _, t) => wf_mono_ty t

def wf_mono_fn_sig (s : FnSig) : Bool :=
  s.gparams.isEmpty && s.args.all (fun (p, t) => wf_mono_pat p && wf_mono_ty t) && s.ret.all wf_mono_ty
    && s.preds.isEmpty && !s.is_unsafe && !s.is_const && !s.is_value

def wf_mono_lint (s : LintSettings) : Bool := !s.paths.contains ["overflowing_literals"]

def wf_mono_attr : Attr → Bool
  | .Allow spec => wf_mono_lint spec
  | .Unsafe | .NoMangle _ => false
  | _ => true

/-- A function name has a callable type; nothing else has. -/
def mono_annotation (k : EKind) : Ty → Bool
  | .TyDynFn args ret => (match k with
      | .EVar (.Global _ _) | .EPath _ [] => true
      | _ => false) && args.all wf_mono_ty && wf_mono_ty ret
  | t => wf_mono_ty t

mutual

def wf_mono_expr : Expr → Bool
  | .mk k ann => wf_mono_ekind k && ann.all (mono_annotation k)
termination_by structural e => e

def wf_mono_exprs : List Expr → Bool
  | [] => true
  | e :: es => wf_mono_expr e && wf_mono_exprs es
termination_by structural es => es

def wf_mono_field : SymId × Expr → Bool
  | (_, e) => wf_mono_expr e
termination_by structural x => x

def wf_mono_field_exprs : List (SymId × Expr) → Bool
  | [] => true
  | x :: xs => wf_mono_field x && wf_mono_field_exprs xs
termination_by structural xs => xs

def wf_mono_opt : Option Expr → Bool
  | none => true
  | some e => wf_mono_expr e
termination_by structural x => x

def wf_mono_ekind : EKind → Bool
  | .ELit l => wf_mono_lit l
  | .EVar _ | .EPanic _ => true
  | .EPath _ ts => ts.isEmpty
  | .ETuple es => wf_mono_exprs es
  | .ECtor _ ts es => ts.isEmpty && wf_mono_exprs es
  | .EStruct _ ts fs => ts.isEmpty && wf_mono_field_exprs fs
  | .EField e _ | .EUnOp _ e | .EBorrow _ e | .EBoxNew _ e | .ERcNew _ e => wf_mono_expr e
  | .EBinOp _ a b | .EAssign a b => wf_mono_expr a && wf_mono_expr b
  | .ECast e t => wf_mono_expr e && wf_mono_ty t
  | .ECall e ts args => wf_mono_expr e && ts.isEmpty && wf_mono_exprs args
  | .EMethod e s ts args _ => wf_mono_expr e && ts.isEmpty && s == SYM_CLONE && args.isEmpty
  | .EIdentity _ ts e => ts.length ≤ 1 && wf_mono_tys ts && wf_mono_expr e
  | .EBlock b => wf_mono_blk b
  | .EIf c b alt => wf_mono_expr c && wf_mono_blk b && wf_mono_opt alt
  | .EIfLet p c b alt => wf_mono_pat p && wf_mono_expr c && wf_mono_blk b && wf_mono_opt alt
  | .EMatch e arms => wf_mono_expr e && wf_mono_arms arms
  | .EAssignOp op a b => compound_operator op && wf_mono_expr a && wf_mono_expr b
  | .EAssocPath _ _ _ | .EArray _ | .EIndex _ _ | .ETraitCall _ _ _ _ _ | .EClosure _ _ _ _
  | .EIfLetChain _ _ _ | .ELoop _ | .EWhile _ _ => false
  | .EAddrOf _ _ | .EUnsafe _ | .EConst _ | .ERange _ _ _ | .ERepeat _ _ | .ERepeatOf _ _ | .EBuiltin _ _ _ | .EBreak _ _
  | .EContinue _ | .EReturn _ | .ELabeled _ _ | .EFor _ _ _ | .EOffsetOf _ _ | .ETry _
  | .ETraitPath _ _ _ _ => false
termination_by structural k => k

def wf_mono_arm : Arm → Bool
  | .mk p g e => wf_mono_pat p && wf_mono_opt g && wf_mono_expr e
termination_by structural a => a

def wf_mono_arms : List Arm → Bool
  | [] => true
  | a :: arms => wf_mono_arm a && wf_mono_arms arms
termination_by structural arms => arms

def wf_mono_blk : Blk → Bool
  | .mk ss tail => wf_mono_stmts ss && wf_mono_opt tail
termination_by structural b => b

def wf_mono_stmt : Stmt → Bool
  | .SLet p ann init => wf_mono_pat p && ann.all wf_mono_ty && wf_mono_opt init
  | .SExpr e _ => wf_mono_expr e
  | .SReturn e => wf_mono_opt e
  | .SBreak | .SContinue => false
  | .SLocalFn f => wf_mono_fn_decl f
  | .SLetElse _ _ _ _ | .SLocalItem _ => false
termination_by structural s => s

def wf_mono_stmts : List Stmt → Bool
  | [] => true
  | s :: ss => wf_mono_stmt s && wf_mono_stmts ss
termination_by structural ss => ss

def wf_mono_fn_decl : FnDecl → Bool
  | .mk attrs _ sig b => attrs.all wf_mono_attr && wf_mono_fn_sig sig && wf_mono_blk b
termination_by structural d => d

end

mutual

def wf_mono_item : Item → Bool
  | .IFn f => wf_mono_fn_decl f
  | .IStruct _ _ _ gs ws fs => gs.isEmpty && ws.isEmpty && wf_mono_fields fs
  | .IEnum _ _ _ gs ws vs => gs.isEmpty && ws.isEmpty && vs.all fun (_, fs) => wf_mono_fields fs
  | .ITrait _ _ _ _ _ _ _ _ | .IStatic _ _ _ _ _ _ | .IUnion _ _ _ _ _ _ => false
  | .IImpl attrs gs tr t ws fns => attrs.all wf_mono_attr && gs.isEmpty && tr.isNone && wf_mono_ty t &&
      ws.isEmpty && fns.all wf_mono_fn_decl
  | .IAlias _ _ gs ws t => gs.isEmpty && ws.isEmpty && wf_mono_ty t
  | .IConst _ _ t e => wf_mono_ty t && wf_mono_expr e
  | .IUse _ _ | .IMod _ _ none => true
  | .IMod _ _ (some items) => wf_mono_items items
  | .IAttributed attrs i => attrs.all wf_mono_attr && wf_mono_item i
  | .IDiscriminants _ _ => false
  | .IModuleLints lints xs => lints.all wf_mono_lint && wf_mono_items xs

def wf_mono_items : List Item → Bool
  | [] => true
  | i :: is => wf_mono_item i && wf_mono_items is

end

def wf_mono (c : Crate) : Bool := c.modules.all fun m => wf_mono_items m.items

/-- The declarations of the crate that are in the fragment. -/
def mono_items (c : Crate) : Crate :=
  { c with modules := c.modules.map fun m => { m with items := m.items.filter wf_mono_item } }

end RustLight
