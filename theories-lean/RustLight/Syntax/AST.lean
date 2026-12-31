import RustLight.Syntax.Ident
import RustLight.Syntax.Builtins

/-!
# The syntax tree

`theories/base/RL_Ops.thy`, `theories/base/RL_Types.thy` and
`theories/syntax/RL_Syntax.thy`, with the names of the constructors kept.
There is one tree. The parser makes it, elaboration fills in the resolved paths, the unique
names and the type of every expression, and the borrow checker and the evaluator work on it.

What Isabelle does not have is marked *Lean only*: raw pointers, `unsafe`,
statics, the types and functions of the standard library, ranges, slice
patterns, jumps as expressions, labels, `for`, `let else`, default methods.
Some of these forms are only written in the source, and elaboration replaces
them: `ERepeatOf`, `TyArrayOf`, `EFor`, `ETry`, `EAssocPath`, `ETraitPath`,
`SLetElse`, `TyLifetime`, `PTyped`.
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

/-- Lean only: how the length `TyCalc f ts` of an array is computed. `Op`: an operator between
two lengths; `Not`: `!a`; `Cast i`: `a as i`; `Of p`: `p::<T, ..>()` for the types `ts`;
`Call p`: `p(a, ..)`; `Method n`: `a.n(b, ..)`. -/
inductive LengthOp
  | Op (op : Bop)
  | Not
  | Cast (i : IntTy)
  | Of (p : PathId)
  | Call (p : PathId)
  | Method (n : SymId)
  deriving Repr, BEq, Inhabited

/-- The calling convention of a function: `extern "C"`, `extern "C-unwind"` and so on (Lean only). -/
inductive Abi
  | Rust | C | CUnwind | System | SystemUnwind
  deriving Repr, BEq, DecidableEq, Inhabited

/-- What the word `fn` has before it in the type of a function pointer. -/
structure FnKind where
  unsf : Bool := false
  abi : Abi := .Rust
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `TyBigInt` is the type of an integer literal in a pattern of the source;
`TyInfer` is `_`. `TyContainer p k t` is `Box<T>`, `Rc<T>` or `PhantomData<T>`
written with the path `p`.

Lean only: `TyPtr m t` is `*const T` or `*mut T`; `TyLib k t` a type of the
standard library; `TyLifetime l` a lifetime among the arguments of a `TyAdt`,
in written types alone; `TyArrayOf t n` an array whose length `n` is a constant
(`TyAdt p []`) or a `TyCalc`, in written types alone; `TyChar` is `char`; `TyFn k ts t` is the function pointer
`fn(..) -> t`, or `unsafe fn(..) -> t`, or `extern "C" fn(..) -> t`. `TyConst n` is the number `n` as a type argument,
for a parameter `const N: usize`; `TyArrayVar t v` an array whose length is the variable
`v`, during inference alone. `TyCalls m` is only the first argument of a `TyDynFn`: with
`some .Mut` that is a `dyn FnMut`, with `none` a `dyn FnOnce`. After it, in written types
alone, there may be a `TyLifetime l`, for `dyn Fn(..) + l`. `TyCode u` as the first argument
says that the `TyDynFn` is the type of a value that can be called, and which one: `u` is a tuple
of a number `TyConst n` and type arguments for the closure `n` of the program; the path of a
function with its type arguments; a function pointer or a reference to a callable; or a tuple
of one type for a closure that has captured a pointer to a callable, to call it. -/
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
  | TyArrayOf (t : Ty) (n : Ty)
  | TyChar
  | TyFn (k : FnKind) (ts : List Ty) (t : Ty)
  | TyConst (n : Nat)
  | TyArrayVar (t : Ty) (v : TyvarId)
  | TyCalc (f : LengthOp) (ts : List Ty)
  | TyCalls (m : Option Mut)
  | TyCode (t : Ty)
  deriving Repr, BEq, Inhabited

/-- How a `dyn Fn` or the like with these arguments calls the value: by `&`, by `&mut` or
by value. -/
def callable_mode : List Ty → Option Mut
  | .TyCalls m :: _ => m
  | _ => some .Shared

/-- The arguments of a `TyDynFn` that are types of parameters. -/
def callable_args : List Ty → List Ty
  | .TyCalls _ :: ts => callable_args ts
  | .TyLifetime _ :: ts => callable_args ts
  | .TyCode _ :: ts => callable_args ts
  | ts => ts

/-- What a `TyDynFn` with these arguments stands for, if it is no `dyn Fn`. -/
def callable_code : List Ty → Option Ty
  | .TyCode u :: _ => some u
  | _ => none

def abi_name : Abi → String
  | .Rust => "Rust"
  | .C => "C"
  | .CUnwind => "C-unwind"
  | .System => "system"
  | .SystemUnwind => "system-unwind"

/-- `fn` with the words before it. -/
def fn_words (k : FnKind) : String :=
  (if k.unsf then "unsafe " else "") ++ (if k.abi == .Rust then "" else s!"extern \"{abi_name k.abi}\" ") ++ "fn"

/-- The name of the trait for a mode. -/
def callable_trait : Option Mut → String
  | some .Shared => "Fn"
  | some .Mut => "FnMut"
  | none => "FnOnce"

/-- A callable that calls by `m` implements the trait for the mode `want`: `Fn` includes
`FnMut`, and that `FnOnce`. -/
def mode_serves (m want : Option Mut) : Bool := want.isNone || m == some .Shared || m == want

/-- The mode of a trait by its name. -/
def trait_mode (name : String) : Option Mut := if name == "FnOnce" then none else some (if name == "FnMut" then .Mut else .Shared)

/-- `dyn Fn(ts) -> t`, `dyn FnMut(ts) -> t` or `dyn FnOnce(ts) -> t` -/
def dyn_callable (m : Option Mut) (ts : List Ty) (t : Ty) : Ty :=
  .TyDynFn (if m == some .Shared then ts else .TyCalls m :: ts) t

/-- The type of the callable `code` with this signature. -/
def callable_type (code : Ty) (ts : List Ty) (t : Ty) : Ty := .TyDynFn (.TyCode code :: ts) t

/-- The function pointer or the reference that is a value of this callable type. -/
def carrier_type : Ty → Ty
  | .TyDynFn (.TyCode (.TyFn u ts t) :: _) _ => .TyFn u ts t
  | .TyDynFn (.TyCode (.TyRef l m t) :: _) _ => .TyRef l m t
  | t => t

/-- The closure with the number `n`, for the type arguments `us`. -/
def closure_type_code (n : Nat) (us : List Ty) : Ty := .TyTuple (.TyConst n :: us)

def container_type : ContainerKind → Ty → Ty
  | .CBox, t => .TyBox t
  | .CRc, t => .TyRc t
  | .CPhantom, t => .TyPhantom t

/-! ## Macros -/

inductive Delim
  | Round | Square | Curly
  deriving Repr, BEq, DecidableEq, Inhabited

inductive LexKind
  | NameTok | LiteralTok | PunctTok | CommentTok
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Lexeme
  | Atom (k : LexKind) (s : String)
  | Group (d : Delim) (ts : List Lexeme)
  deriving Repr, BEq, Inhabited

/-- A macro of the crate as its tokens: `macro_rules!` with one rule, and `name!(..);` as an
item. It is read and printed, and is not expanded. -/
inductive MacroItem
  | MacroRules (name : String) (lhs rhs : List Lexeme)
  | MacroInvocation (name : String) (args : List Lexeme)
  deriving Repr, BEq, Inhabited

/-! ## Patterns, bounds and signatures -/

/-- Lean only: `PSlice before rest after` is `[a, b, .., z]`; `rest` is the
variable of `rest @ ..`, if there is `..`, and if it has one. `PByRef m x` is `ref x`
or `ref mut x`. `PTyped t p` is `p` for a value of type `t`: in `E::<u8>::A(x)` that is
`E<u8>`. It is there until the types are inferred. -/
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
  | PByRef (m : Mut) (x : Name)
  | PTyped (t : Ty) (p : Pat)
  deriving Repr, BEq, Inhabited

/-- Lean only: `BMaybeSized` is `?Sized`. -/
inductive Bound
  | BTrait (tr : TraitId) (ts : List Ty)
  | BLifetime (l : Lt)
  | BMaybeSized
  deriving Repr, BEq, Inhabited

/-- Lean only: the type `impl B + C` of a parameter, as a type with the name `impl`, which no
type can have. Its arguments are the bounds. -/
def impl_type (word : SymId) (bs : List Bound) : Ty :=
  .TyAdt ⟨[word], none⟩ (bs.map fun b => match b with
    | .BTrait p ts => .TyAdt ⟨p, none⟩ ts
    | .BLifetime l => .TyLifetime l
    | .BMaybeSized => .TyInfer)

/-- The bounds that the arguments of `impl_type` are. -/
def impl_bounds (ts : List Ty) : List Bound :=
  ts.filterMap fun t => match t with
    | .TyAdt p ts => some (.BTrait p.written_path ts)
    | .TyLifetime l => some (.BLifetime l)
    | .TyInfer => some .BMaybeSized
    | _ => none

/-- Lean only: `GPConst n` is `const n: usize`. -/
inductive Gparam
  | GPType (v : TyvarId) (bs : List Bound)
  | GPLifetime (l : Lt)
  | GPConst (v : TyvarId)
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
the flags for `unsafe fn` and `const fn`, and `is_value` for an associated constant
`const n: t = e;`, which is a function without parameters: `t` is its result and `e` its
body, and to name it is to call it. -/
structure FnSig where
  name : SymId
  gparams : List Gparam
  args : List (Pat × Ty)
  ret : Option Ty
  preds : List Wpred
  is_unsafe : Bool := false
  is_const : Bool := false
  is_value : Bool := false
  abi : Abi := .Rust
  deriving Repr, BEq, Inhabited

/-- The argument of `panic!`: the literal as written, and its value. -/
structure MacroStringLiteral where
  spelling : Bytes
  bytes : Bytes
  deriving Repr, BEq, Inhabited

/-! ## Expressions and items -/

/-- Lean only: the name of the last field of a struct expression that ends with `..e`,
until elaboration. It is outside of every table of symbols. -/
def BASE_FIELD : SymId := 2 ^ 32

inductive UseTree
  | UName (s : SymId)
  | URename (s r : SymId)
  | UGlob
  | UPath (s : SymId) (t : UseTree)
  | UGroup (ts : List UseTree)
  deriving Repr, BEq, Inhabited

mutual

/-- An expression and, after elaboration, its type. -/
inductive Expr
  | mk (kind : EKind) (ann : Option Ty)

/-- Lean only, from `EAddrOf` on:

* `EAddrOf m e`: `&raw const e` and `&raw mut e`;
* `EUnsafe b`: `unsafe { .. }`; `EConst b`: `const { .. }`;
* `ERange lo hi k`: a range, which is an index, what a `for` goes over, or a struct of `std::ops`;
* `ERepeat e n`: `[e; n]`, where a constant `e` is an `EConst`, which is evaluated for each
  element; `ERepeatOf e n`: the same with a length `n` as in `TyArrayOf`, until elaboration;
* `EBuiltin f ts args`: a call of a function of the standard library, after
  elaboration;
* `EBreak l e`, `EContinue l`, `EReturn e`: jumps as expressions, with the label
  `l`. Without label and value, a jump that is a statement is a `Stmt`;
* `ELabeled l e`: a loop or a block with a label;
* `EOffsetOf t fs`: `offset_of!(t, a.b)`, where the field `b` of the field `a` begins in
  a value of type `t`;
* `EFor p e b`: a `for` loop, until names are resolved;
* `ETry e`: `e?`, until the type of `e` is known;
* `ETraitPath tr t n ts`: `<t as tr>::n::<ts>` without a call, until types are known. -/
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
  | EConst (b : Blk)
  | ERange (lo hi : Option Expr) (k : RangeK)
  | ERepeat (e : Expr) (n : Nat)
  | ERepeatOf (e : Expr) (n : Ty)
  | EBuiltin (f : Builtin) (ts : List Ty) (args : List Expr)
  | EBreak (l : Option SymId) (e : Option Expr)
  | EContinue (l : Option SymId)
  | EReturn (e : Option Expr)
  | ELabeled (l : SymId) (e : Expr)
  | EFor (p : Pat) (e : Expr) (b : Blk)
  | EOffsetOf (t : Ty) (fs : List Member)
  | ETry (e : Expr)
  | ETraitPath (tr : TraitId) (self : Ty) (s : SymId) (ts : List Ty)

inductive Arm
  | mk (p : Pat) (guard : Option Expr) (e : Expr)

inductive Blk
  | mk (ss : List Stmt) (tail : Option Expr)

/-- Lean only: `SLetElse` is `let p = e else { .. }`, until names are resolved;
`SLocalItem` is another item than a function in a block, until `Elab/Blocks.lean` moves
the items of the block to a module. It does nothing when it is reached. -/
inductive Stmt
  | SLet (p : Pat) (ann : Option Ty) (init : Option Expr)
  | SExpr (e : Expr) (semi : Bool)
  | SReturn (e : Option Expr)
  | SBreak
  | SContinue
  | SLocalFn (f : FnDecl)
  | SLetElse (p : Pat) (ann : Option Ty) (init : Expr) (els : Blk)
  | SLocalItem (i : Item)

inductive FnDecl
  | mk (attrs : List Attr) (vis : Vis) (sig : FnSig) (body : Blk)

/-- Lean only: the methods with a default body of a trait, whose signatures are
in `sigs` too, `IStatic`, and `IUnion`, whose fields have names. An `unsafe` trait
or implementation has the attribute `Unsafe`. `IDiscriminants` is around an enum some
variants of which have a number that is written, `A = 3`; it has these numbers. -/
inductive Item
  | IFn (f : FnDecl)
  | IStruct (attrs : List Attr) (vis : Vis) (n : SymId) (gs : List Gparam) (ws : List Wpred) (fs : Fields)
  | IUnion (attrs : List Attr) (vis : Vis) (n : SymId) (gs : List Gparam) (ws : List Wpred) (fs : Fields)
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
  | IMacro (m : MacroItem)
  | IMod (vis : Vis) (n : SymId) (items : Option (List Item))
  | IAttributed (attrs : List Attr) (i : Item)
  | IDiscriminants (values : List (SymId × Expr)) (i : Item)
  | IModuleLints (lints : List LintSettings) (items : List Item)

end

deriving instance Repr, BEq for Expr, EKind, Arm, Blk, Stmt, FnDecl, Item

instance : Inhabited Expr := ⟨.mk (.EPanic none) none⟩
instance : Inhabited Blk := ⟨.mk [] none⟩
instance : Inhabited Stmt := ⟨.SBreak⟩
instance : Inhabited FnDecl := ⟨.mk [] .Priv default default⟩
instance : Inhabited Item := ⟨.IFn default⟩

def Expr.kind : Expr → EKind | .mk k _ => k
/-- `RL_Syntax_Util.typeof_expr`. -/
def typeof_expr : Expr → Option Ty | .mk _ ann => ann
def Blk.stmts : Blk → List Stmt | .mk ss _ => ss
def Blk.tail : Blk → Option Expr | .mk _ t => t
def FnDecl.sig : FnDecl → FnSig | .mk _ _ s _ => s
def FnDecl.vis : FnDecl → Vis | .mk _ v _ _ => v
def FnDecl.attrs : FnDecl → List Attr | .mk a _ _ _ => a
def FnDecl.body : FnDecl → Blk | .mk _ _ _ b => b

structure Module where
  path : PathId
  items : List Item
  deriving Repr, BEq, Inhabited

structure Crate where
  symtab : Symtab
  modules : List Module
  deriving Repr, BEq, Inhabited

end RustLight
