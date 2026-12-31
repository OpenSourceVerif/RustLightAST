import RustLight.Syntax.AST

/-!
# Traversals of the syntax tree

`theories/syntax/RL_Syntax_Util.thy`: rewriting and folding expressions, the
variables of a pattern, the free variables of an expression. `mk_while` is not
ported: nothing uses it. `wf_mono` is in `WholeCrate/Fragment.lean`.
-/

namespace RustLight

/-! ## Rewriting, from the leaves up -/

mutual

def map_expr (f : Expr → Expr) : Expr → Expr
  | .mk k ann => f (.mk (map_ekind f k) ann)
termination_by structural e => e

def map_exprs (f : Expr → Expr) : List Expr → List Expr
  | [] => []
  | e :: es => map_expr f e :: map_exprs f es
termination_by structural es => es

def map_field_expr (f : Expr → Expr) : SymId × Expr → SymId × Expr
  | (s, e) => (s, map_expr f e)
termination_by structural x => x

def map_field_exprs (f : Expr → Expr) : List (SymId × Expr) → List (SymId × Expr)
  | [] => []
  | x :: xs => map_field_expr f x :: map_field_exprs f xs
termination_by structural xs => xs

def map_cond (f : Expr → Expr) : Option Pat × Expr → Option Pat × Expr
  | (p, e) => (p, map_expr f e)
termination_by structural x => x

def map_conds (f : Expr → Expr) : List (Option Pat × Expr) → List (Option Pat × Expr)
  | [] => []
  | x :: xs => map_cond f x :: map_conds f xs
termination_by structural xs => xs

def map_opt (f : Expr → Expr) : Option Expr → Option Expr
  | none => none
  | some e => some (map_expr f e)
termination_by structural x => x

def map_ekind (f : Expr → Expr) : EKind → EKind
  | .ELit l => .ELit l
  | .EVar x => .EVar x
  | .EPath p ts => .EPath p ts
  | .EAssocPath p ts n => .EAssocPath p ts n
  | .ETraitPath tr t n ts => .ETraitPath tr t n ts
  | .ETuple es => .ETuple (map_exprs f es)
  | .EArray es => .EArray (map_exprs f es)
  | .ECtor p ts es => .ECtor p ts (map_exprs f es)
  | .EStruct p ts fs => .EStruct p ts (map_field_exprs f fs)
  | .EField e fld => .EField (map_expr f e) fld
  | .EIndex e i => .EIndex (map_expr f e) (map_expr f i)
  | .EUnOp op e => .EUnOp op (map_expr f e)
  | .EBinOp op a b => .EBinOp op (map_expr f a) (map_expr f b)
  | .ECast e t => .ECast (map_expr f e) t
  | .EBorrow m e => .EBorrow m (map_expr f e)
  | .ECall e ts args => .ECall (map_expr f e) ts (map_exprs f args)
  | .EMethod e s ts args target => .EMethod (map_expr f e) s ts (map_exprs f args) target
  | .ETraitCall tr t s ts args => .ETraitCall tr t s ts (map_exprs f args)
  | .EIdentity p ts e => .EIdentity p ts (map_expr f e)
  | .EBoxNew p e => .EBoxNew p (map_expr f e)
  | .ERcNew p e => .ERcNew p (map_expr f e)
  | .EPanic msg => .EPanic msg
  | .EClosure mv args ret e => .EClosure mv args ret (map_expr f e)
  | .EBlock b => .EBlock (map_blk f b)
  | .EIf c b alt => .EIf (map_expr f c) (map_blk f b) (map_opt f alt)
  | .EIfLet p e b alt => .EIfLet p (map_expr f e) (map_blk f b) (map_opt f alt)
  | .EIfLetChain cs b alt => .EIfLetChain (map_conds f cs) (map_blk f b) (map_opt f alt)
  | .EMatch e arms => .EMatch (map_expr f e) (map_arms f arms)
  | .ELoop b => .ELoop (map_blk f b)
  | .EWhile c b => .EWhile (map_expr f c) (map_blk f b)
  | .EAssign e rhs => .EAssign (map_expr f e) (map_expr f rhs)
  | .EAssignOp op e rhs => .EAssignOp op (map_expr f e) (map_expr f rhs)
  | .EAddrOf m e => .EAddrOf m (map_expr f e)
  | .EUnsafe b => .EUnsafe (map_blk f b)
  | .EConst b => .EConst (map_blk f b)
  | .ERange lo hi k => .ERange (map_opt f lo) (map_opt f hi) k
  | .ERepeat e n => .ERepeat (map_expr f e) n
  | .ERepeatOf e n => .ERepeatOf (map_expr f e) n
  | .EBuiltin g ts args => .EBuiltin g ts (map_exprs f args)
  | .EBreak l e => .EBreak l (map_opt f e)
  | .EContinue l => .EContinue l
  | .EOffsetOf t fs => .EOffsetOf t fs
  | .EReturn e => .EReturn (map_opt f e)
  | .ELabeled l e => .ELabeled l (map_expr f e)
  | .EFor p e b => .EFor p (map_expr f e) (map_blk f b)
  | .ETry e => .ETry (map_expr f e)
termination_by structural k => k

def map_arm (f : Expr → Expr) : Arm → Arm
  | .mk p g e => .mk p (map_opt f g) (map_expr f e)
termination_by structural a => a

def map_arms (f : Expr → Expr) : List Arm → List Arm
  | [] => []
  | a :: arms => map_arm f a :: map_arms f arms
termination_by structural arms => arms

def map_blk (f : Expr → Expr) : Blk → Blk
  | .mk ss tail => .mk (map_stmts f ss) (map_opt f tail)
termination_by structural b => b

def map_stmt (f : Expr → Expr) : Stmt → Stmt
  | .SLet p ann init => .SLet p ann (map_opt f init)
  | .SExpr e semi => .SExpr (map_expr f e) semi
  | .SReturn e => .SReturn (map_opt f e)
  | .SBreak => .SBreak
  | .SContinue => .SContinue
  | .SLocalFn decl => .SLocalFn (map_fn_decl f decl)
  | .SLetElse p ann init els => .SLetElse p ann (map_expr f init) (map_blk f els)
  | .SLocalItem i => .SLocalItem i
termination_by structural s => s

def map_stmts (f : Expr → Expr) : List Stmt → List Stmt
  | [] => []
  | s :: ss => map_stmt f s :: map_stmts f ss
termination_by structural ss => ss

def map_fn_decl (f : Expr → Expr) : FnDecl → FnDecl
  | .mk attrs v sig b => .mk attrs v sig (map_blk f b)
termination_by structural d => d

end

/-! ## Folding

`f` gets an expression and the results of its immediate subexpressions, in
the order in which they are written. -/

variable {α : Type}

mutual

def fold_expr (f : Expr → List α → α) : Expr → α
  | .mk k ann => f (.mk k ann) (fold_ekind f k)
termination_by structural e => e

def fold_exprs (f : Expr → List α → α) : List Expr → List α
  | [] => []
  | e :: es => fold_expr f e :: fold_exprs f es
termination_by structural es => es

def fold_field (f : Expr → List α → α) : SymId × Expr → α
  | (_, e) => fold_expr f e
termination_by structural x => x

def fold_fields (f : Expr → List α → α) : List (SymId × Expr) → List α
  | [] => []
  | x :: xs => fold_field f x :: fold_fields f xs
termination_by structural xs => xs

def fold_cond (f : Expr → List α → α) : Option Pat × Expr → α
  | (_, e) => fold_expr f e
termination_by structural x => x

def fold_conds (f : Expr → List α → α) : List (Option Pat × Expr) → List α
  | [] => []
  | x :: xs => fold_cond f x :: fold_conds f xs
termination_by structural xs => xs

def fold_opt (f : Expr → List α → α) : Option Expr → List α
  | none => []
  | some e => [fold_expr f e]
termination_by structural x => x

def fold_ekind (f : Expr → List α → α) : EKind → List α
  | .ELit _ | .EVar _ | .EPath _ _ | .EAssocPath _ _ _ | .ETraitPath _ _ _ _ | .EPanic _ => []
  | .ETuple es | .EArray es | .ECtor _ _ es | .ETraitCall _ _ _ _ es => fold_exprs f es
  | .EStruct _ _ fs => fold_fields f fs
  | .EField e _ | .EUnOp _ e | .ECast e _ | .EBorrow _ e | .EIdentity _ _ e | .EBoxNew _ e
  | .ERcNew _ e | .EClosure _ _ _ e => [fold_expr f e]
  | .EIndex a b | .EBinOp _ a b | .EAssign a b | .EAssignOp _ a b => [fold_expr f a, fold_expr f b]
  | .ECall e _ args | .EMethod e _ _ args _ => fold_expr f e :: fold_exprs f args
  | .EBlock b | .ELoop b => fold_blk f b
  | .EIf c b alt | .EIfLet _ c b alt => fold_expr f c :: (fold_blk f b ++ fold_opt f alt)
  | .EIfLetChain cs b alt => fold_conds f cs ++ (fold_blk f b ++ fold_opt f alt)
  | .EMatch e arms => fold_expr f e :: fold_arms f arms
  | .EWhile c b | .EFor _ c b => fold_expr f c :: fold_blk f b
  | .EContinue _ | .EOffsetOf _ _ => []
  | .EAddrOf _ e | .ERepeat e _ | .ERepeatOf e _ | .ELabeled _ e | .ETry e => [fold_expr f e]
  | .EUnsafe b | .EConst b => fold_blk f b
  | .ERange lo hi _ => fold_opt f lo ++ fold_opt f hi
  | .EBuiltin _ _ args => fold_exprs f args
  | .EBreak _ e | .EReturn e => fold_opt f e
termination_by structural k => k

def fold_arm (f : Expr → List α → α) : Arm → List α
  | .mk _ g e => fold_opt f g ++ [fold_expr f e]
termination_by structural a => a

def fold_arms (f : Expr → List α → α) : List Arm → List α
  | [] => []
  | a :: arms => fold_arm f a ++ fold_arms f arms
termination_by structural arms => arms

def fold_blk (f : Expr → List α → α) : Blk → List α
  | .mk ss tail => fold_stmts f ss ++ fold_opt f tail
termination_by structural b => b

def fold_stmt (f : Expr → List α → α) : Stmt → List α
  | .SLet _ _ init => fold_opt f init
  | .SExpr e _ => [fold_expr f e]
  | .SReturn e => fold_opt f e
  | .SBreak | .SContinue | .SLocalItem _ => []
  | .SLocalFn decl => fold_fn_decl f decl
  | .SLetElse _ _ init els => fold_expr f init :: fold_blk f els
termination_by structural s => s

def fold_stmts (f : Expr → List α → α) : List Stmt → List α
  | [] => []
  | s :: ss => fold_stmt f s ++ fold_stmts f ss
termination_by structural ss => ss

def fold_fn_decl (f : Expr → List α → α) : FnDecl → List α
  | .mk _ _ _ b => fold_blk f b
termination_by structural d => d

end

/-- The elaborated type of a variable, from its first use in the statements. -/
def type_of_use (x : Name) (ss : List Stmt) (tail : Option Expr) : Option Ty :=
  let find := fun (e : Expr) (found : List (Option Ty)) => match e.kind with
    | .EVar y => if x == y then typeof_expr e else none
    | _ => found.findSome? id
  (fold_stmts find ss ++ fold_opt find tail).findSome? id

/-! ## Sizes

The passes over a tree take a fuel computed from its size. -/

mutual

def ty_size : Ty → Nat
  | .TyTuple ts | .TyAdt _ ts | .TyCalc _ ts => tys_size ts + 1
  | .TyDynFn ts t | .TyFn _ ts t => tys_size ts + ty_size t + 1
  | .TyRef _ _ t | .TyBox t | .TyRc t | .TyPhantom t | .TySlice t | .TyArray t _ | .TyContainer _ _ t
  | .TyPtr _ t | .TyLib _ t | .TyArrayVar t _ | .TyCode t => ty_size t + 1
  | .TyArrayOf t n => ty_size t + ty_size n + 1
  | _ => 1

def tys_size : List Ty → Nat
  | [] => 0
  | t :: ts => ty_size t + tys_size ts + 1

end

mutual

def pat_size : Pat → Nat
  | .PAt _ _ p | .PRef _ p | .PTyped _ p => pat_size p + 1
  | .PTuple ps | .PCtor _ (some ps) | .POr ps => pats_size ps + 1
  | .PStruct _ fs _ => field_pats_size fs + 1
  | .PSlice before _ after => pats_size before + pats_size after + 1
  | _ => 1

def pats_size : List Pat → Nat
  | [] => 0
  | p :: ps => pat_size p + pats_size ps + 1

def field_pats_size : List (SymId × Pat) → Nat
  | [] => 0
  | (_, p) :: fs => pat_size p + field_pats_size fs + 1

end

mutual

/-- Expressions and statements, those of nested blocks and functions too. -/
def expr_size : Expr → Nat
  | .mk k _ => ekind_size k + 1
termination_by structural e => e

def exprs_size : List Expr → Nat
  | [] => 0
  | e :: es => expr_size e + exprs_size es
termination_by structural es => es

def field_size : SymId × Expr → Nat
  | (_, e) => expr_size e
termination_by structural x => x

def fields_size : List (SymId × Expr) → Nat
  | [] => 0
  | x :: xs => field_size x + fields_size xs
termination_by structural xs => xs

def cond_size : Option Pat × Expr → Nat
  | (_, e) => expr_size e + 1
termination_by structural x => x

def conds_size : List (Option Pat × Expr) → Nat
  | [] => 0
  | x :: xs => cond_size x + conds_size xs
termination_by structural xs => xs

def opt_size : Option Expr → Nat
  | none => 0
  | some e => expr_size e
termination_by structural x => x

def ekind_size : EKind → Nat
  | .ELit _ | .EVar _ | .EPath _ _ | .EAssocPath _ _ _ | .ETraitPath _ _ _ _ | .EPanic _ => 0
  | .ETuple es | .EArray es | .ECtor _ _ es | .ETraitCall _ _ _ _ es => exprs_size es
  | .EStruct _ _ fs => fields_size fs
  | .EField e _ | .EUnOp _ e | .ECast e _ | .EBorrow _ e | .EIdentity _ _ e | .EBoxNew _ e
  | .ERcNew _ e | .EClosure _ _ _ e => expr_size e
  | .EIndex a b | .EBinOp _ a b | .EAssign a b | .EAssignOp _ a b => expr_size a + expr_size b
  | .ECall e _ args | .EMethod e _ _ args _ => expr_size e + exprs_size args
  | .EBlock b | .ELoop b => blk_size b
  | .EIf c b alt | .EIfLet _ c b alt => expr_size c + blk_size b + opt_size alt
  | .EIfLetChain cs b alt => conds_size cs + blk_size b + opt_size alt
  | .EMatch e arms => expr_size e + arms_size arms
  | .EWhile c b | .EFor _ c b => expr_size c + blk_size b
  | .EContinue _ | .EOffsetOf _ _ => 0
  | .EAddrOf _ e | .ERepeat e _ | .ERepeatOf e _ | .ELabeled _ e | .ETry e => expr_size e
  | .EUnsafe b | .EConst b => blk_size b
  | .ERange lo hi _ => opt_size lo + opt_size hi
  | .EBuiltin _ _ args => exprs_size args
  | .EBreak _ e | .EReturn e => opt_size e
termination_by structural k => k

def arm_size : Arm → Nat
  | .mk _ g e => opt_size g + expr_size e + 1
termination_by structural a => a

def arms_size : List Arm → Nat
  | [] => 0
  | a :: arms => arm_size a + arms_size arms
termination_by structural arms => arms

def blk_size : Blk → Nat
  | .mk ss tail => stmts_size ss + opt_size tail + 1
termination_by structural b => b

def stmt_size : Stmt → Nat
  | .SLet _ _ init => opt_size init + 1
  | .SExpr e _ => expr_size e + 1
  | .SReturn e => opt_size e + 1
  | .SBreak | .SContinue | .SLocalItem _ => 1
  | .SLocalFn f => fn_decl_size f + 1
  | .SLetElse _ _ init els => expr_size init + blk_size els + 1
termination_by structural s => s

def stmts_size : List Stmt → Nat
  | [] => 0
  | s :: ss => stmt_size s + stmts_size ss
termination_by structural ss => ss

def fn_decl_size : FnDecl → Nat
  | .mk _ _ _ b => blk_size b + 1
termination_by structural d => d

end

/-- `Suc (2 * size b + 2)`, the fuel of the passes over a body. -/
def body_fuel (n : Nat) : Nat := 2 * n + 3

/-! ## Names -/

mutual

/-- The variables a pattern binds. A bare name counts as one before names are
resolved. -/
def pat_bindings : Pat → List Name
  | .PWild | .PLit _ | .PAssocUnit _ _ _ | .PRange _ _ _ | .PCtor _ none => []
  | .PRawIdent s => [.Raw s]
  | .PVar _ x | .PByRef _ x => [x]
  | .PAt _ x p => x :: pat_bindings p
  | .PRef _ p | .PTyped _ p => pat_bindings p
  | .PTuple ps | .PCtor _ (some ps) => pats_bindings ps
  | .PStruct _ fs _ => field_bindings fs
  | .POr ps => (pats_bindings ps).eraseDups
  | .PSlice before rest after => pats_bindings before ++ (rest.bind (·.1)).toList ++ pats_bindings after

def pats_bindings : List Pat → List Name
  | [] => []
  | p :: ps => pat_bindings p ++ pats_bindings ps

def field_bindings : List (SymId × Pat) → List Name
  | [] => []
  | (_, p) :: fs => pat_bindings p ++ field_bindings fs

end

mutual

/-- The variables that a pattern binds by `ref` and `ref mut`. -/
def ref_bindings : Pat → List (Name × Mut)
  | .PByRef m x => [(x, m)]
  | .PAt _ _ p | .PRef _ p | .PTyped _ p => ref_bindings p
  | .PTuple ps | .PCtor _ (some ps) | .POr ps => refs_bindings ps
  | .PStruct _ fs _ => field_ref_bindings fs
  | .PSlice before _ after => refs_bindings before ++ refs_bindings after
  | _ => []

def refs_bindings : List Pat → List (Name × Mut)
  | [] => []
  | p :: ps => ref_bindings p ++ refs_bindings ps

def field_ref_bindings : List (SymId × Pat) → List (Name × Mut)
  | [] => []
  | (_, p) :: fs => ref_bindings p ++ field_ref_bindings fs

end

/-- How a place is used that is matched against the patterns. -/
def scrutinee_mut (ps : List Pat) : Mut := if (refs_bindings ps).any (·.2 == .Mut) then .Mut else .Shared

def outside (bound_names : List Name) (xs : List Name) : List Name :=
  xs.filter (! bound_names.contains ·)

def arg_bindings (sig : FnSig) : List Name := sig.args.flatMap (pat_bindings ·.1)

def local_fn_names : Stmt → List Name
  | .SLocalFn (.mk _ _ sig _) => [.Raw sig.name]
  | _ => []

def bind_later (step : List Name × List Name) (later : List Name) : List Name :=
  step.2 ++ outside step.1 later

mutual

/-- The free variables of an expression, in the order of use, with
repetitions. -/
def fv_expr : Expr → List Name
  | .mk k _ => fv_ekind k
termination_by structural e => e

def fv_exprs : List Expr → List Name
  | [] => []
  | e :: es => fv_expr e ++ fv_exprs es
termination_by structural es => es

def fv_field : SymId × Expr → List Name
  | (_, e) => fv_expr e
termination_by structural x => x

def fv_fields : List (SymId × Expr) → List Name
  | [] => []
  | x :: xs => fv_field x ++ fv_fields xs
termination_by structural xs => xs

def fv_cond : Option Pat × Expr → List Name × List Name
  | (p, e) => ((p.map pat_bindings).getD [], fv_expr e)
termination_by structural x => x

def fv_conds : List (Option Pat × Expr) → List (List Name × List Name)
  | [] => []
  | x :: xs => fv_cond x :: fv_conds xs
termination_by structural xs => xs

def fv_opt : Option Expr → List Name
  | none => []
  | some e => fv_expr e
termination_by structural x => x

def fv_ekind : EKind → List Name
  | .ELit _ | .EPath _ _ | .EAssocPath _ _ _ | .ETraitPath _ _ _ _ | .EPanic _ | .EVar (.Global _ _) => []
  | .EVar x => [x]
  | .ETuple es | .EArray es | .ECtor _ _ es | .ETraitCall _ _ _ _ es => fv_exprs es
  | .EStruct _ _ fs => fv_fields fs
  | .EField e _ | .EUnOp _ e | .ECast e _ | .EBorrow _ e | .EIdentity _ _ e | .EBoxNew _ e
  | .ERcNew _ e => fv_expr e
  | .EIndex a b | .EBinOp _ a b | .EAssign a b | .EAssignOp _ a b => fv_expr a ++ fv_expr b
  | .ECall e _ args | .EMethod e _ _ args _ => fv_expr e ++ fv_exprs args
  | .EClosure _ args _ e => outside (args.flatMap (pat_bindings ·.1)) (fv_expr e)
  | .EBlock b | .ELoop b => fv_blk b
  | .EIf c b alt => fv_expr c ++ fv_blk b ++ fv_opt alt
  | .EIfLet p c b alt => fv_expr c ++ outside (pat_bindings p) (fv_blk b) ++ fv_opt alt
  | .EIfLetChain cs b alt => (fv_conds cs).foldr bind_later (fv_blk b) ++ fv_opt alt
  | .EMatch e arms => fv_expr e ++ fv_arms arms
  | .EWhile c b => fv_expr c ++ fv_blk b
  | .EFor p c b => fv_expr c ++ outside (pat_bindings p) (fv_blk b)
  | .EContinue _ | .EOffsetOf _ _ => []
  | .EAddrOf _ e | .ERepeat e _ | .ERepeatOf e _ | .ELabeled _ e | .ETry e => fv_expr e
  | .EUnsafe b | .EConst b => fv_blk b
  | .ERange lo hi _ => fv_opt lo ++ fv_opt hi
  | .EBuiltin _ _ args => fv_exprs args
  | .EBreak _ e | .EReturn e => fv_opt e
termination_by structural k => k

def fv_arm : Arm → List Name
  | .mk p g e => outside (pat_bindings p) (fv_opt g ++ fv_expr e)
termination_by structural a => a

def fv_arms : List Arm → List Name
  | [] => []
  | a :: arms => fv_arm a ++ fv_arms arms
termination_by structural arms => arms

def fv_blk : Blk → List Name
  | .mk ss tail => outside (ss.flatMap local_fn_names) ((fv_stmts ss).foldr bind_later (fv_opt tail))
termination_by structural b => b

def fv_stmt : Stmt → List Name × List Name
  | .SLet p _ init => (pat_bindings p, fv_opt init)
  | .SExpr e _ => ([], fv_expr e)
  | .SReturn e => ([], fv_opt e)
  | .SBreak | .SContinue | .SLocalItem _ => ([], [])
  | .SLocalFn f => ([], fv_fn_decl f)
  | .SLetElse p _ init els => (pat_bindings p, fv_expr init ++ fv_blk els)
termination_by structural s => s

def fv_stmts : List Stmt → List (List Name × List Name)
  | [] => []
  | s :: ss => fv_stmt s :: fv_stmts ss
termination_by structural ss => ss

def fv_fn_decl : FnDecl → List Name
  | .mk _ _ sig b => outside (arg_bindings sig) (fv_blk b)
termination_by structural d => d

end

def free_vars (e : Expr) : List Name := (fv_expr e).eraseDups

/-! ## Simple types

Without type parameters, arrays, functions and the types of the library. -/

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

/-- A function name has a callable type; nothing else has. -/
def mono_annotation (k : EKind) : Ty → Bool
  | .TyDynFn args ret => (match k with
      | .EVar (.Global _ _) | .EPath _ [] => true
      | _ => false) && args.all wf_mono_ty && wf_mono_ty ret
  | t => wf_mono_ty t

end RustLight
