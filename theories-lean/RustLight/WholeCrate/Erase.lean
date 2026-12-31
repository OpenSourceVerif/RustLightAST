import RustLight.Syntax.Traversal

/-!
# What elaboration must not change

`theories/elab/RL_Surface.thy`. `erase_crate` takes away what elaboration has added to the tree: the
resolved paths, the unique names and the types. The result of the elaboration of a crate is
accepted only if this gives the source again.
-/

namespace RustLight

def erase_ident : Name → Name
  | .Local s _ | .Global s _ => .Raw s
  | x => x

def erase_path (p : PathRef) : PathRef := source_path p.written_path

mutual

def erase_ty : Ty → Ty
  | .TyTuple ts => .TyTuple (erase_tys ts)
  | .TyRef l m t => .TyRef l m (erase_ty t)
  | .TyBox t => .TyBox (erase_ty t)
  | .TyRc t => .TyRc (erase_ty t)
  | .TyDynFn ts t => .TyDynFn (erase_tys ts) (erase_ty t)
  | .TyFn u ts t => .TyFn u (erase_tys ts) (erase_ty t)
  | .TyPhantom t => .TyPhantom (erase_ty t)
  | .TyContainer p k t => .TyContainer p k (erase_ty t)
  | .TyAdt p ts => .TyAdt (erase_path p) (erase_tys ts)
  | .TySlice t => .TySlice (erase_ty t)
  | .TyArray t n => .TyArray (erase_ty t) n
  | .TyPtr m t => .TyPtr m (erase_ty t)
  | .TyLib k t => .TyLib k (erase_ty t)
  | .TyArrayOf t n => .TyArrayOf (erase_ty t) (erase_ty n)
  | .TyCalc f ts => .TyCalc f (erase_tys ts)
  | .TyArrayVar t v => .TyArrayVar (erase_ty t) v
  | t => t

def erase_tys : List Ty → List Ty
  | [] => []
  | t :: ts => erase_ty t :: erase_tys ts

end

/-- A bare name in a pattern is a variable or a constructor; the projection
does not tell which. -/
def erase_binder : Mut → Name → Pat
  | .Shared, .Raw s => .PRawIdent s
  | m, x => .PVar m x

mutual

def erase_pat : Pat → Pat
  | .PVar m x => erase_binder m (erase_ident x)
  | .PAt m x p => .PAt m (erase_ident x) (erase_pat p)
  | .PRef m p => .PRef m (erase_pat p)
  | .PByRef m x => .PByRef m (erase_ident x)
  | .PTuple ps => .PTuple (erase_pats ps)
  | .PCtor p none => match p.written_path with
    | [n] => .PRawIdent n
    | _ => .PCtor (erase_path p) none
  | .PCtor p (some ps) => .PCtor (erase_path p) (some (erase_pats ps))
  | .PAssocUnit p ts n => .PAssocUnit (erase_path p) ts n
  | .PStruct p fs rest => .PStruct (erase_path p) (erase_field_pats fs) rest
  | .POr ps => .POr (erase_pats ps)
  | .PSlice before rest after =>
    .PSlice (erase_pats before) (rest.map fun (x, m) => (x.map erase_ident, m)) (erase_pats after)
  | p => p

def erase_pats : List Pat → List Pat
  | [] => []
  | p :: ps => erase_pat p :: erase_pats ps

def erase_field_pats : List (SymId × Pat) → List (SymId × Pat)
  | [] => []
  | (n, p) :: fs => (n, erase_pat p) :: erase_field_pats fs

end

def erase_fields : Fields → Fields
  | .FUnit => .FUnit
  | .FTuple fs => .FTuple (fs.map fun (v, t) => (v, erase_ty t))
  | .FNamed fs => .FNamed (fs.map fun (v, n, t) => (v, n, erase_ty t))

def erase_sig (s : FnSig) : FnSig :=
  { s with args := s.args.map fun (p, t) => (erase_pat p, erase_ty t), ret := s.ret.map erase_ty }

mutual

def erase_expr : Expr → Expr
  | .mk k _ => .mk (erase_ekind k) none
termination_by structural e => e

def erase_exprs : List Expr → List Expr
  | [] => []
  | e :: es => erase_expr e :: erase_exprs es
termination_by structural es => es

def erase_field : SymId × Expr → SymId × Expr
  | (n, e) => (n, erase_expr e)
termination_by structural x => x

def erase_field_exprs : List (SymId × Expr) → List (SymId × Expr)
  | [] => []
  | x :: xs => erase_field x :: erase_field_exprs xs
termination_by structural xs => xs

def erase_cond : Option Pat × Expr → Option Pat × Expr
  | (p, e) => (p.map erase_pat, erase_expr e)
termination_by structural x => x

def erase_conds : List (Option Pat × Expr) → List (Option Pat × Expr)
  | [] => []
  | x :: xs => erase_cond x :: erase_conds xs
termination_by structural xs => xs

def erase_opt : Option Expr → Option Expr
  | none => none
  | some e => some (erase_expr e)
termination_by structural x => x

def erase_ekind : EKind → EKind
  | .ELit l => .ELit l
  | .EVar x => .EVar (erase_ident x)
  | .EPath p ts => .EPath (erase_path p) ts
  | .EAssocPath p ts n => .EAssocPath (erase_path p) ts n
  | .ETraitPath tr t n ts => .ETraitPath tr t n ts
  | .ETuple es => .ETuple (erase_exprs es)
  | .EArray es => .EArray (erase_exprs es)
  | .ECtor p ts es => .ECtor (erase_path p) ts (erase_exprs es)
  | .EStruct p ts fs => .EStruct (erase_path p) ts (erase_field_exprs fs)
  | .EField e fld => .EField (erase_expr e) fld
  | .EIndex e i => .EIndex (erase_expr e) (erase_expr i)
  | .EUnOp op e => .EUnOp op (erase_expr e)
  | .EBinOp op a b => .EBinOp op (erase_expr a) (erase_expr b)
  | .ECast e t => .ECast (erase_expr e) (erase_ty t)
  | .EBorrow m e => .EBorrow m (erase_expr e)
  | .ECall e ts args => .ECall (erase_expr e) ts (erase_exprs args)
  | .EMethod e s ts args _ => .EMethod (erase_expr e) s ts (erase_exprs args) none
  | .ETraitCall tr t s ts args => .ETraitCall tr t s ts (erase_exprs args)
  | .EIdentity p ts e => .EIdentity p (erase_tys ts) (erase_expr e)
  | .EBoxNew p e => .EBoxNew p (erase_expr e)
  | .ERcNew p e => .ERcNew p (erase_expr e)
  | .EPanic msg => .EPanic msg
  | .EClosure mv args ret e => .EClosure mv args ret (erase_expr e)
  | .EBlock b => .EBlock (erase_blk b)
  | .EIf c b alt => .EIf (erase_expr c) (erase_blk b) (erase_opt alt)
  | .EIfLet p e b alt => .EIfLet (erase_pat p) (erase_expr e) (erase_blk b) (erase_opt alt)
  | .EIfLetChain cs b alt => .EIfLetChain (erase_conds cs) (erase_blk b) (erase_opt alt)
  | .EMatch e arms => .EMatch (erase_expr e) (erase_arms arms)
  | .ELoop b => .ELoop (erase_blk b)
  | .EWhile c b => .EWhile (erase_expr c) (erase_blk b)
  | .EAssign e rhs => .EAssign (erase_expr e) (erase_expr rhs)
  | .EAssignOp op e rhs => .EAssignOp op (erase_expr e) (erase_expr rhs)
  | .EAddrOf m e => .EAddrOf m (erase_expr e)
  | .EUnsafe b => .EUnsafe (erase_blk b)
  | .EConst b => .EConst (erase_blk b)
  | .ERange lo hi k => .ERange (erase_opt lo) (erase_opt hi) k
  | .ERepeat e n => .ERepeat (erase_expr e) n
  | .ERepeatOf e n => .ERepeatOf (erase_expr e) (erase_ty n)
  | .EBuiltin f ts args => .EBuiltin f ts (erase_exprs args)
  | .EBreak l e => .EBreak l (erase_opt e)
  | .EContinue l => .EContinue l
  | .EOffsetOf t fs => .EOffsetOf (erase_ty t) fs
  | .EReturn e => .EReturn (erase_opt e)
  | .ELabeled l e => .ELabeled l (erase_expr e)
  | .ETry e => .ETry (erase_expr e)
  | .EFor p e b => .EFor (erase_pat p) (erase_expr e) (erase_blk b)
termination_by structural k => k

def erase_arm : Arm → Arm
  | .mk p g e => .mk (erase_pat p) (erase_opt g) (erase_expr e)
termination_by structural a => a

def erase_arms : List Arm → List Arm
  | [] => []
  | a :: arms => erase_arm a :: erase_arms arms
termination_by structural arms => arms

def erase_blk : Blk → Blk
  | .mk ss tail => .mk (erase_stmts ss) (erase_opt tail)
termination_by structural b => b

def erase_stmt : Stmt → Stmt
  | .SLet p ann init => .SLet (erase_pat p) (ann.map erase_ty) (erase_opt init)
  | .SExpr e semi => .SExpr (erase_expr e) semi
  | .SReturn e => .SReturn (erase_opt e)
  | .SBreak => .SBreak
  | .SContinue => .SContinue
  | .SLocalFn f => .SLocalFn (erase_fn_decl f)
  | .SLetElse p ann init els =>
    .SLetElse (erase_pat p) (ann.map erase_ty) (erase_expr init) (erase_blk els)
  | .SLocalItem i => .SLocalItem i
termination_by structural s => s

def erase_stmts : List Stmt → List Stmt
  | [] => []
  | s :: ss => erase_stmt s :: erase_stmts ss
termination_by structural ss => ss

def erase_fn_decl : FnDecl → FnDecl
  | .mk attrs v sig b => .mk attrs v (erase_sig sig) (erase_blk b)
termination_by structural d => d

end

mutual

def erase_item : Item → Item
  | .IFn f => .IFn (erase_fn_decl f)
  | .IConst v n t e => .IConst v n (erase_ty t) (erase_expr e)
  | .IEnum a v n g w vs => .IEnum a v n g w (vs.map fun (k, fs) => (k, erase_fields fs))
  | .IStruct a v n g w fs => .IStruct a v n g w (erase_fields fs)
  | .IUnion a v n g w fs => .IUnion a v n g w (erase_fields fs)
  | .IAlias v n g w t => .IAlias v n g w (erase_ty t)
  | .IMod v n none => .IMod v n none
  | .IMod v n (some xs) => .IMod v n (some (erase_items xs))
  | .IAttributed attrs i => .IAttributed attrs (erase_item i)
  | .IDiscriminants values i => .IDiscriminants (values.map fun (n, e) => (n, erase_expr e)) (erase_item i)
  | .IModuleLints lints xs => .IModuleLints lints (erase_items xs)
  | .IImpl a g tr t w fs => .IImpl a g tr (erase_ty t) w (fs.map erase_fn_decl)
  | .ITrait a v tr g b w ss ds => .ITrait a v tr g b w ss ds
  | .IStatic a v m n t e => .IStatic a v m n (erase_ty t) (erase_expr e)
  | .IUse v u => .IUse v u
  | .IMacro m => .IMacro m

def erase_items : List Item → List Item
  | [] => []
  | i :: is => erase_item i :: erase_items is

end

def erase_crate (c : Crate) : Crate :=
  { c with modules := c.modules.map fun m => { m with items := erase_items m.items } }

/-- `certify_surface`: the elaborated crate, if it still is the source. -/
def same_source (source elaborated : Crate) : Bool := erase_crate elaborated == erase_crate source

end RustLight
