import RustLight.Surface.Util

/-!
# What elaboration must not change

`theories/elab/RL_Surface.thy`. The surface projection forgets the resolved
paths, the unique names and the types that elaboration has added. The result
of an elaboration is accepted only if its projection is that of the source.
-/

namespace RustLight

def surface_ident : Name → Name
  | .Local s _ | .Global s _ => .Raw s
  | x => x

def surface_path (p : PathRef) : PathRef := source_path p.written_path

mutual

def surface_ty : Ty → Ty
  | .TyTuple ts => .TyTuple (surface_tys ts)
  | .TyRef l m t => .TyRef l m (surface_ty t)
  | .TyBox t => .TyBox (surface_ty t)
  | .TyRc t => .TyRc (surface_ty t)
  | .TyDynFn ts t => .TyDynFn (surface_tys ts) (surface_ty t)
  | .TyFn u ts t => .TyFn u (surface_tys ts) (surface_ty t)
  | .TyPhantom t => .TyPhantom (surface_ty t)
  | .TyContainer p k t => .TyContainer p k (surface_ty t)
  | .TyAdt p ts => .TyAdt (surface_path p) (surface_tys ts)
  | .TySlice t => .TySlice (surface_ty t)
  | .TyArray t n => .TyArray (surface_ty t) n
  | .TyPtr m t => .TyPtr m (surface_ty t)
  | .TyLib k t => .TyLib k (surface_ty t)
  | .TyArrayOf t n => .TyArrayOf (surface_ty t) (surface_ty n)
  | .TyCalc f ts => .TyCalc f (surface_tys ts)
  | .TyArrayVar t v => .TyArrayVar (surface_ty t) v
  | t => t

def surface_tys : List Ty → List Ty
  | [] => []
  | t :: ts => surface_ty t :: surface_tys ts

end

/-- A bare name in a pattern is a variable or a constructor; the projection
does not tell which. -/
def surface_binder : Mut → Name → Pat
  | .Shared, .Raw s => .PRawIdent s
  | m, x => .PVar m x

mutual

def surface_pat : Pat → Pat
  | .PVar m x => surface_binder m (surface_ident x)
  | .PAt m x p => .PAt m (surface_ident x) (surface_pat p)
  | .PRef m p => .PRef m (surface_pat p)
  | .PByRef m x => .PByRef m (surface_ident x)
  | .PTuple ps => .PTuple (surface_pats ps)
  | .PCtor p none => match p.written_path with
    | [n] => .PRawIdent n
    | _ => .PCtor (surface_path p) none
  | .PCtor p (some ps) => .PCtor (surface_path p) (some (surface_pats ps))
  | .PAssocUnit p ts n => .PAssocUnit (surface_path p) ts n
  | .PStruct p fs rest => .PStruct (surface_path p) (surface_field_pats fs) rest
  | .POr ps => .POr (surface_pats ps)
  | .PSlice before rest after =>
    .PSlice (surface_pats before) (rest.map fun (x, m) => (x.map surface_ident, m)) (surface_pats after)
  | p => p

def surface_pats : List Pat → List Pat
  | [] => []
  | p :: ps => surface_pat p :: surface_pats ps

def surface_field_pats : List (SymId × Pat) → List (SymId × Pat)
  | [] => []
  | (n, p) :: fs => (n, surface_pat p) :: surface_field_pats fs

end

def surface_fields : Fields → Fields
  | .FUnit => .FUnit
  | .FTuple fs => .FTuple (fs.map fun (v, t) => (v, surface_ty t))
  | .FNamed fs => .FNamed (fs.map fun (v, n, t) => (v, n, surface_ty t))

def surface_sig (s : FnSig) : FnSig :=
  { s with args := s.args.map fun (p, t) => (surface_pat p, surface_ty t), ret := s.ret.map surface_ty }

mutual

def surface_expr : Expr → Expr
  | .mk k _ => .mk (surface_ekind k) none
termination_by structural e => e

def surface_exprs : List Expr → List Expr
  | [] => []
  | e :: es => surface_expr e :: surface_exprs es
termination_by structural es => es

def surface_field : SymId × Expr → SymId × Expr
  | (n, e) => (n, surface_expr e)
termination_by structural x => x

def surface_field_exprs : List (SymId × Expr) → List (SymId × Expr)
  | [] => []
  | x :: xs => surface_field x :: surface_field_exprs xs
termination_by structural xs => xs

def surface_cond : Option Pat × Expr → Option Pat × Expr
  | (p, e) => (p.map surface_pat, surface_expr e)
termination_by structural x => x

def surface_conds : List (Option Pat × Expr) → List (Option Pat × Expr)
  | [] => []
  | x :: xs => surface_cond x :: surface_conds xs
termination_by structural xs => xs

def surface_opt : Option Expr → Option Expr
  | none => none
  | some e => some (surface_expr e)
termination_by structural x => x

def surface_ekind : EKind → EKind
  | .ELit l => .ELit l
  | .EVar x => .EVar (surface_ident x)
  | .EPath p ts => .EPath (surface_path p) ts
  | .EAssocPath p ts n => .EAssocPath (surface_path p) ts n
  | .ETraitPath tr t n ts => .ETraitPath tr t n ts
  | .ETuple es => .ETuple (surface_exprs es)
  | .EArray es => .EArray (surface_exprs es)
  | .ECtor p ts es => .ECtor (surface_path p) ts (surface_exprs es)
  | .EStruct p ts fs => .EStruct (surface_path p) ts (surface_field_exprs fs)
  | .EField e fld => .EField (surface_expr e) fld
  | .EIndex e i => .EIndex (surface_expr e) (surface_expr i)
  | .EUnOp op e => .EUnOp op (surface_expr e)
  | .EBinOp op a b => .EBinOp op (surface_expr a) (surface_expr b)
  | .ECast e t => .ECast (surface_expr e) (surface_ty t)
  | .EBorrow m e => .EBorrow m (surface_expr e)
  | .ECall e ts args => .ECall (surface_expr e) ts (surface_exprs args)
  | .EMethod e s ts args _ => .EMethod (surface_expr e) s ts (surface_exprs args) none
  | .ETraitCall tr t s ts args => .ETraitCall tr t s ts (surface_exprs args)
  | .EIdentity p ts e => .EIdentity p (surface_tys ts) (surface_expr e)
  | .EBoxNew p e => .EBoxNew p (surface_expr e)
  | .ERcNew p e => .ERcNew p (surface_expr e)
  | .EPanic msg => .EPanic msg
  | .EClosure mv args ret e => .EClosure mv args ret (surface_expr e)
  | .EBlock b => .EBlock (surface_blk b)
  | .EIf c b alt => .EIf (surface_expr c) (surface_blk b) (surface_opt alt)
  | .EIfLet p e b alt => .EIfLet (surface_pat p) (surface_expr e) (surface_blk b) (surface_opt alt)
  | .EIfLetChain cs b alt => .EIfLetChain (surface_conds cs) (surface_blk b) (surface_opt alt)
  | .EMatch e arms => .EMatch (surface_expr e) (surface_arms arms)
  | .ELoop b => .ELoop (surface_blk b)
  | .EWhile c b => .EWhile (surface_expr c) (surface_blk b)
  | .EAssign e rhs => .EAssign (surface_expr e) (surface_expr rhs)
  | .EAssignOp op e rhs => .EAssignOp op (surface_expr e) (surface_expr rhs)
  | .EAddrOf m e => .EAddrOf m (surface_expr e)
  | .EUnsafe b => .EUnsafe (surface_blk b)
  | .EConst b => .EConst (surface_blk b)
  | .ERange lo hi k => .ERange (surface_opt lo) (surface_opt hi) k
  | .ERepeat e n => .ERepeat (surface_expr e) n
  | .ERepeatOf e n => .ERepeatOf (surface_expr e) (surface_ty n)
  | .EBuiltin f ts args => .EBuiltin f ts (surface_exprs args)
  | .EBreak l e => .EBreak l (surface_opt e)
  | .EContinue l => .EContinue l
  | .EOffsetOf t fs => .EOffsetOf (surface_ty t) fs
  | .EReturn e => .EReturn (surface_opt e)
  | .ELabeled l e => .ELabeled l (surface_expr e)
  | .ETry e => .ETry (surface_expr e)
  | .EFor p e b => .EFor (surface_pat p) (surface_expr e) (surface_blk b)
termination_by structural k => k

def surface_arm : Arm → Arm
  | .mk p g e => .mk (surface_pat p) (surface_opt g) (surface_expr e)
termination_by structural a => a

def surface_arms : List Arm → List Arm
  | [] => []
  | a :: arms => surface_arm a :: surface_arms arms
termination_by structural arms => arms

def surface_blk : Blk → Blk
  | .mk ss tail => .mk (surface_stmts ss) (surface_opt tail)
termination_by structural b => b

def surface_stmt : Stmt → Stmt
  | .SLet p ann init => .SLet (surface_pat p) (ann.map surface_ty) (surface_opt init)
  | .SExpr e semi => .SExpr (surface_expr e) semi
  | .SReturn e => .SReturn (surface_opt e)
  | .SBreak => .SBreak
  | .SContinue => .SContinue
  | .SLocalFn f => .SLocalFn (surface_fn_decl f)
  | .SLetElse p ann init els =>
    .SLetElse (surface_pat p) (ann.map surface_ty) (surface_expr init) (surface_blk els)
  | .SLocalItem i => .SLocalItem i
termination_by structural s => s

def surface_stmts : List Stmt → List Stmt
  | [] => []
  | s :: ss => surface_stmt s :: surface_stmts ss
termination_by structural ss => ss

def surface_fn_decl : FnDecl → FnDecl
  | .mk attrs v sig b => .mk attrs v (surface_sig sig) (surface_blk b)
termination_by structural d => d

end

mutual

def surface_item : Item → Item
  | .IFn f => .IFn (surface_fn_decl f)
  | .IConst v n t e => .IConst v n (surface_ty t) (surface_expr e)
  | .IEnum a v n g w vs => .IEnum a v n g w (vs.map fun (k, fs) => (k, surface_fields fs))
  | .IStruct a v n g w fs => .IStruct a v n g w (surface_fields fs)
  | .IUnion a v n g w fs => .IUnion a v n g w (surface_fields fs)
  | .IAlias v n g w t => .IAlias v n g w (surface_ty t)
  | .IMod v n none => .IMod v n none
  | .IMod v n (some xs) => .IMod v n (some (surface_items xs))
  | .IAttributed attrs i => .IAttributed attrs (surface_item i)
  | .IDiscriminants values i => .IDiscriminants (values.map fun (n, e) => (n, surface_expr e)) (surface_item i)
  | .IModuleLints lints xs => .IModuleLints lints (surface_items xs)
  | .IImpl a g tr t w fs => .IImpl a g tr (surface_ty t) w (fs.map surface_fn_decl)
  | .ITrait a v tr g b w ss ds => .ITrait a v tr g b w ss ds
  | .IStatic a v m n t e => .IStatic a v m n (surface_ty t) (surface_expr e)
  | .IUse v u => .IUse v u

def surface_items : List Item → List Item
  | [] => []
  | i :: is => surface_item i :: surface_items is

end

def surface_crate (c : Crate) : Crate :=
  { c with modules := c.modules.map fun m => { m with items := surface_items m.items } }

/-- `certify_surface`: the elaborated crate, if it still is the source. -/
def same_surface (source elaborated : Crate) : Bool := surface_crate elaborated == surface_crate source

end RustLight
