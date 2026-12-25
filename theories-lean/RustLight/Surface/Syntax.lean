import RustLight.Surface.Ident
import RustLight.Surface.Library

/-!
# Surface syntax

`theories/base/RL_Ops.thy`, `theories/base/RL_Types.thy` and
`theories/syntax/RL_Syntax.thy`, with the names of the constructors kept.
The same tree is used before and after elaboration, which fills in the
resolved paths, the unique names and the type of every expression.

What Isabelle does not have is marked *Lean only*: raw pointers, `unsafe`,
statics, the types and functions of the standard library, ranges, slice
patterns, jumps as expressions, labels, `for`, `let else`, default methods.
Some of these forms are only written in the source, and elaboration replaces
them: `ERepeatOf`, `TyArrayOf`, `EFor`, `EAssocPath`, `SLetElse`, `TyLifetime`.
Others only appear after elaboration: `EBuiltin`, `TyLib`.
-/

namespace RustLight

/-! ## Literals, operators and types -/

inductive Lit
  | LUnit
  | LBool (b : Bool)
  | LInt (n : Int) (suffix : Option IntTy)
  | LChar (n : Nat)
  | LByte (b : UInt8)
  | LStr (bs : Bytes)
  | LByteStr (bs : Bytes)
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Uop
  | OpNeg | OpNot | OpDeref
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Bop
  | OpAdd | OpSub | OpMul | OpDiv | OpRem
  | OpBitAnd | OpBitOr | OpBitXor | OpShl | OpShr
  | OpEq | OpNe | OpLt | OpLe | OpGt | OpGe | OpAnd | OpOr
  deriving Repr, BEq, DecidableEq, Inhabited

inductive RangeK
  | HalfOpen
  | Closed
  deriving Repr, BEq, DecidableEq, Inhabited

def compound_operator (op : Bop) : Bool :=
  [.OpAdd, .OpSub, .OpMul, .OpDiv, .OpRem, .OpBitAnd, .OpBitOr, .OpBitXor, .OpShl, .OpShr].contains op

inductive ContainerKind
  | CBox | CRc | CPhantom
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `TyBigInt` is the type of an integer literal in a pattern of the source;
`TyInfer` is `_`. `TyContainer p k t` is `Box<T>`, `Rc<T>` or `PhantomData<T>`
written with the path `p`.

Lean only: `TyPtr m t` is `*const T` or `*mut T`; `TyLib k t` a type of the
standard library; `TyLifetime l` a lifetime among the arguments of a `TyAdt`,
in written types alone; `TyArrayOf t n` an array whose length is the constant
`n`, in written types alone; `TyChar` is `char`. -/
inductive Ty
  | TyUnit | TyBool | TyInt (i : IntTy) | TyBigInt | TyStr | TyNever
  | TyTuple (ts : List Ty)
  | TyRef (l : Option Lt) (m : Mut) (t : Ty)
  | TyBox (t : Ty)
  | TyRc (t : Ty)
  | TyDynFn (ts : List Ty) (t : Ty)
  | TyPhantom (t : Ty)
  | TyAdt (p : PathRef) (ts : List Ty)
  | TySlice (t : Ty)
  | TyArray (t : Ty) (n : Nat)
  | TyVar (v : TyvarId)
  | TySelf
  | TyInfer
  | TyContainer (p : PathId) (k : ContainerKind) (t : Ty)
  | TyPtr (m : Mut) (t : Ty)
  | TyLib (k : LibTy) (t : Ty)
  | TyLifetime (l : Lt)
  | TyArrayOf (t : Ty) (n : PathRef)
  | TyChar
  deriving Repr, BEq, Inhabited

def container_type : ContainerKind → Ty → Ty
  | .CBox, t => .TyBox t
  | .CRc, t => .TyRc t
  | .CPhantom, t => .TyPhantom t

/-! ## Patterns, bounds and signatures -/

/-- Lean only: `PSlice before rest after` is `[a, b, .., z]`; `rest` is the
variable of `rest @ ..`, if there is `..`, and if it has one. -/
inductive Pat
  | PWild
  | PRawIdent (s : SymId)
  | PVar (m : Mut) (x : Name)
  | PAt (m : Mut) (x : Name) (p : Pat)
  | PLit (l : Lit)
  | PRef (m : Mut) (p : Pat)
  | PTuple (ps : List Pat)
  | PCtor (path : PathRef) (ps : Option (List Pat))
  | PAssocUnit (path : PathRef) (ts : List Ty) (n : SymId)
  | PStruct (path : PathRef) (fs : List (SymId × Pat)) (rest : Bool)
  | POr (ps : List Pat)
  | PRange (lo : Option Lit) (k : RangeK) (hi : Option Lit)
  | PSlice (before : List Pat) (rest : Option (Option Name × Mut)) (after : List Pat)
  deriving Repr, BEq, Inhabited

inductive Bound
  | BTrait (tr : TraitId) (ts : List Ty)
  | BLifetime (l : Lt)
  deriving Repr, BEq, Inhabited

inductive Gparam
  | GPType (v : TyvarId) (bs : List Bound)
  | GPLifetime (l : Lt)
  deriving Repr, BEq, Inhabited

inductive Wpred
  | WType (t : Ty) (bs : List Bound)
  | WLifetime (l : Lt) (ls : List Lt)
  deriving Repr, BEq, Inhabited

/-- Lean only: `type n = t;` in an implementation is among its conditions, as this one,
which no `where` can say. -/
def assoc_type (n : SymId) (t : Ty) : Wpred := .WType (.TyDynFn [.TyAdt ⟨[n], none⟩ []] t) []

/-- The associated types of an implementation, and its conditions. -/
def split_assoc_types (ws : List Wpred) : List (SymId × Ty) × List Wpred :=
  let types := ws.map fun w => match w with
    | .WType (.TyDynFn [.TyAdt ⟨[n], none⟩ []] t) [] => Sum.inl (n, t)
    | w => .inr w
  (types.filterMap (·.getLeft?), types.filterMap (·.getRight?))

inductive Fields
  | FUnit
  | FTuple (fs : List (Vis × Ty))
  | FNamed (fs : List (Vis × SymId × Ty))
  deriving Repr, BEq, Inhabited

/-- A receiver is an ordinary first parameter, whose name is `self`. Lean only:
the flags for `unsafe fn` and `const fn`. -/
structure FnSig where
  name : SymId
  gparams : List Gparam
  args : List (Pat × Ty)
  ret : Option Ty
  preds : List Wpred
  is_unsafe : Bool := false
  is_const : Bool := false
  deriving Repr, BEq, Inhabited

/-- The argument of `panic!`: the literal as written, and its value. -/
structure MacroStringLiteral where
  spelling : Bytes
  bytes : Bytes
  deriving Repr, BEq, Inhabited

/-! ## Expressions -/

/-- Lean only: the name of the last field of a struct expression that ends with `..e`,
until elaboration. It is outside of every table of symbols. -/
def BASE_FIELD : SymId := 2 ^ 32

mutual

/-- An expression and, after elaboration, its type. -/
inductive Expr
  | mk (kind : EKind) (ann : Option Ty)

/-- Lean only, from `EAddrOf` on:

* `EAddrOf m e`: `&raw const e` and `&raw mut e`;
* `EUnsafe b`: `unsafe { .. }`;
* `ERange lo hi k`: a range, which is only supported as an index and in `for`;
* `ERepeat e n`: `[e; n]`; `ERepeatOf e n`: the same with a constant `n`, until
  elaboration;
* `EBuiltin f ts args`: a call of a function of the standard library, after
  elaboration;
* `EBreak l e`, `EContinue l`, `EReturn e`: jumps as expressions, with the label
  `l`. Without label and value, a jump that is a statement is a `Stmt`;
* `ELabeled l e`: a loop or a block with a label;
* `EFor p e b`: a `for` loop, until names are resolved. -/
inductive EKind
  | ELit (l : Lit)
  | EVar (x : Name)
  | EPath (p : PathRef) (ts : List Ty)
  | EAssocPath (p : PathRef) (ts : List Ty) (n : SymId)
  | ETuple (es : List Expr)
  | EArray (es : List Expr)
  | ECtor (p : PathRef) (ts : List Ty) (es : List Expr)
  | EStruct (p : PathRef) (ts : List Ty) (fs : List (SymId × Expr))
  | EField (e : Expr) (fld : Member)
  | EIndex (e i : Expr)
  | EUnOp (op : Uop) (e : Expr)
  | EBinOp (op : Bop) (a b : Expr)
  | ECast (e : Expr) (t : Ty)
  | EBorrow (m : Mut) (e : Expr)
  | ECall (f : Expr) (ts : List Ty) (args : List Expr)
  | EMethod (e : Expr) (s : SymId) (ts : List Ty) (args : List Expr) (target : Option PathId)
  | ETraitCall (tr : TraitId) (self : Ty) (s : SymId) (ts : List Ty) (args : List Expr)
  | EIdentity (p : PathId) (ts : List Ty) (e : Expr)
  | EBoxNew (p : Option PathId) (e : Expr)
  | ERcNew (p : Option PathId) (e : Expr)
  | EPanic (msg : Option MacroStringLiteral)
  | EClosure (moved : Bool) (args : List (Pat × Option Ty)) (ret : Option Ty) (body : Expr)
  | EBlock (b : Blk)
  | EIf (c : Expr) (b : Blk) (alt : Option Expr)
  | EIfLet (p : Pat) (e : Expr) (b : Blk) (alt : Option Expr)
  | EIfLetChain (cs : List (Option Pat × Expr)) (b : Blk) (alt : Option Expr)
  | EMatch (e : Expr) (arms : List Arm)
  | ELoop (b : Blk)
  | EWhile (c : Expr) (b : Blk)
  | EAssign (e rhs : Expr)
  | EAssignOp (op : Bop) (e rhs : Expr)
  | EAddrOf (m : Mut) (e : Expr)
  | EUnsafe (b : Blk)
  | ERange (lo hi : Option Expr) (k : RangeK)
  | ERepeat (e : Expr) (n : Nat)
  | ERepeatOf (e : Expr) (n : PathRef)
  | EBuiltin (f : Builtin) (ts : List Ty) (args : List Expr)
  | EBreak (l : Option SymId) (e : Option Expr)
  | EContinue (l : Option SymId)
  | EReturn (e : Option Expr)
  | ELabeled (l : SymId) (e : Expr)
  | EFor (p : Pat) (e : Expr) (b : Blk)

inductive Arm
  | mk (p : Pat) (guard : Option Expr) (e : Expr)

inductive Blk
  | mk (ss : List Stmt) (tail : Option Expr)

/-- Lean only: `SLetElse` is `let p = e else { .. }`, until names are resolved;
`SLocalStatic` and `SLocalConst` are a static and a constant in a block, which
do nothing when they are reached: they are in the tables of the crate. -/
inductive Stmt
  | SLet (p : Pat) (ann : Option Ty) (init : Option Expr)
  | SExpr (e : Expr) (semi : Bool)
  | SReturn (e : Option Expr)
  | SBreak
  | SContinue
  | SLocalFn (f : FnDecl)
  | SLetElse (p : Pat) (ann : Option Ty) (init : Expr) (els : Blk)
  | SLocalStatic (m : Mut) (n : SymId) (t : Ty) (e : Expr)
  | SLocalConst (n : SymId) (t : Ty) (e : Expr)

inductive FnDecl
  | mk (attrs : List Attr) (vis : Vis) (sig : FnSig) (body : Blk)

end

deriving instance Repr, BEq for Expr, EKind, Arm, Blk, Stmt, FnDecl

instance : Inhabited Expr := ⟨.mk (.EPanic none) none⟩
instance : Inhabited Blk := ⟨.mk [] none⟩
instance : Inhabited Stmt := ⟨.SBreak⟩
instance : Inhabited FnDecl := ⟨.mk [] .Priv default default⟩

def Expr.kind : Expr → EKind | .mk k _ => k
/-- `RL_Syntax_Util.typeof_expr`. -/
def typeof_expr : Expr → Option Ty | .mk _ ann => ann
def Blk.stmts : Blk → List Stmt | .mk ss _ => ss
def Blk.tail : Blk → Option Expr | .mk _ t => t
def FnDecl.sig : FnDecl → FnSig | .mk _ _ s _ => s
def FnDecl.vis : FnDecl → Vis | .mk _ v _ _ => v
def FnDecl.attrs : FnDecl → List Attr | .mk a _ _ _ => a
def FnDecl.body : FnDecl → Blk | .mk _ _ _ b => b

/-! ## Items -/

inductive UseTree
  | UName (s : SymId)
  | URename (s r : SymId)
  | UGlob
  | UPath (s : SymId) (t : UseTree)
  | UGroup (ts : List UseTree)
  deriving Repr, BEq, Inhabited

/-- Lean only: the methods with a default body of a trait, whose signatures are
in `sigs` too, and `IStatic`. An `unsafe` trait or implementation has the
attribute `Unsafe`. -/
inductive Item
  | IFn (f : FnDecl)
  | IStruct (attrs : List Attr) (vis : Vis) (n : SymId) (gs : List Gparam) (ws : List Wpred) (fs : Fields)
  | IEnum (attrs : List Attr) (vis : Vis) (n : SymId) (gs : List Gparam) (ws : List Wpred)
      (variants : List (SymId × Fields))
  | ITrait (attrs : List Attr) (vis : Vis) (tr : TraitId) (gs : List Gparam) (bs : List Bound)
      (ws : List Wpred) (sigs : List FnSig) (defaults : List FnDecl)
  | IImpl (attrs : List Attr) (gs : List Gparam) (tr : Option TraitId) (t : Ty) (ws : List Wpred)
      (fns : List FnDecl)
  | IAlias (vis : Vis) (n : SymId) (gs : List Gparam) (ws : List Wpred) (t : Ty)
  | IConst (vis : Vis) (n : SymId) (t : Ty) (e : Expr)
  | IStatic (attrs : List Attr) (vis : Vis) (m : Mut) (n : SymId) (t : Ty) (e : Expr)
  | IUse (vis : Vis) (t : UseTree)
  | IMod (vis : Vis) (n : SymId) (items : Option (List Item))
  | IAttributed (attrs : List Attr) (i : Item)
  | IModuleLints (lints : List LintSettings) (items : List Item)
  deriving Repr, BEq, Inhabited

structure Module where
  path : PathId
  items : List Item
  deriving Repr, BEq, Inhabited

structure Crate where
  symtab : Symtab
  modules : List Module
  deriving Repr, BEq, Inhabited

end RustLight
