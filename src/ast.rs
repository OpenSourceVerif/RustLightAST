use crate::Bytes::List;
use crate::RustLight::Option;
use std::rc::Rc;

#[derive(Clone)]
pub enum LexKind {
    NameTok,
    LiteralTok,
    PunctTok,
    CommentTok,
}

#[derive(Clone)]
pub enum Delim {
    Round,
    Square,
    Curly,
}

#[derive(Clone)]
pub enum Lexeme {
    Atom (LexKind, List<u8>),
    Group (Delim, Box<List<Lexeme>>),
}

#[derive(Clone)]
pub enum MacroStringLiteral {
    MacroStringLiteral (List<u8>, List<u8>),
}

#[derive(Clone)]
pub enum Pat {
    PWild,
    PRawIdent (u64),
    PVar (Mut, Ident),
    PAt (Mut, Ident, Box<Pat>),
    PLit (Lit),
    PRef (Mut, Box<Pat>),
    PTuple (Box<List<Pat>>),
    PCtor (PathRef, Box<Option<List<Pat>>>),
    PAssocUnit (PathRef, List<Ty>, u64),
    PStruct (PathRef, Box<List<(u64, Pat)>>, bool),
    POr (Box<List<Pat>>),
    PRange (Option<Lit>, RangeK, Option<Lit>),
}

#[derive(Clone)]
pub enum MacroItem {
    MacroRules (List<u8>, List<Lexeme>, List<Lexeme>),
    MacroInvocation (List<u8>, List<Lexeme>),
}

#[derive(Clone)]
pub enum Bound {
    BTrait (List<u64>, List<Ty>),
    BLifetime (Lt),
}

#[derive(Clone)]
pub enum Gparam {
    GPType (u64, List<Bound>),
    GPLifetime (Lt),
}

#[derive(Clone)]
pub enum Wpred {
    WType (Ty, List<Bound>),
    WLifetime (Lt, List<Lt>),
}

#[derive(Clone)]
pub enum FnSig {
    FnSig (u64, List<Gparam>, List<(Pat, Ty)>, Option<Ty>, List<Wpred>),
}

#[derive(Clone)]
pub enum FnDecl {
    FnDecl (List<Attr>, Vis, FnSig, Box<Blk>),
}

#[derive(Clone)]
pub enum Blk {
    Body (Box<List<Stmt>>, Box<Option<Expr>>),
}

#[derive(Clone)]
pub enum Stmt {
    SLet (Pat, Option<Ty>, Box<Option<Expr>>),
    SExpr (Box<Expr>, bool),
    SReturn (Box<Option<Expr>>),
    SBreak,
    SContinue,
    SLocalFn (Box<FnDecl>),
    SMacro (MacroItem),
}

#[derive(Clone)]
pub enum Expr {
    Expr (Box<Ekind>, Option<Ty>),
}

#[derive(Clone)]
pub enum Ekind {
    ELit (Lit),
    EVar (Ident),
    EPath (PathRef, List<Ty>),
    EAssocPath (PathRef, List<Ty>, u64),
    ETuple (Box<List<Expr>>),
    EArray (Box<List<Expr>>),
    ECtor (PathRef, List<Ty>, Box<List<Expr>>),
    EStruct (PathRef, List<Ty>, Box<List<(u64, Expr)>>),
    EField (Box<Expr>, Member),
    EIndex (Box<Expr>, Box<Expr>),
    EUnOp (Uop, Box<Expr>),
    EBinOp (Bop, Box<Expr>, Box<Expr>),
    ECast (Box<Expr>, Ty),
    EBorrow (Mut, Box<Expr>),
    ECall (Box<Expr>, List<Ty>, Box<List<Expr>>),
    EMethod (Box<Expr>, u64, List<Ty>, Box<List<Expr>>, Option<List<u64>>),
    ETraitCall (List<u64>, Ty, u64, List<Ty>, Box<List<Expr>>),
    EIdentity (List<u64>, List<Ty>, Box<Expr>),
    EBoxNew (Option<List<u64>>, Box<Expr>),
    ERcNew (Option<List<u64>>, Box<Expr>),
    EPanic (Option<MacroStringLiteral>),
    EClosure (bool, List<(Pat, Option<Ty>)>, Option<Ty>, Box<Expr>),
    EBlock (Box<Blk>),
    EIf (Box<Expr>, Box<Blk>, Box<Option<Expr>>),
    EIfLet (Pat, Box<Expr>, Box<Blk>, Box<Option<Expr>>),
    EIfLetChain (Box<List<(Option<Pat>, Expr)>>, Box<Blk>, Box<Option<Expr>>),
    EMatch (Box<Expr>, Box<List<Arm>>),
    ELoop (Box<Blk>),
    EWhile (Box<Expr>, Box<Blk>),
    EAssign (Box<Expr>, Box<Expr>),
    EAssignOp (Bop, Box<Expr>, Box<Expr>),
}

#[derive(Clone)]
pub enum Arm {
    Arm (Pat, Box<Option<Expr>>, Box<Expr>),
}

#[derive(Clone)]
pub enum UseTree {
    UName (u64),
    URename (u64, u64),
    UGlob,
    UPath (u64, Box<UseTree>),
    UGroup (Box<List<UseTree>>),
}

#[derive(Clone)]
pub enum Fields {
    FUnit,
    FTuple (List<(Vis, Ty)>),
    FNamed (List<(Vis, (u64, Ty))>),
}

#[derive(Clone)]
pub enum Item {
    IFn (FnDecl),
    IStruct (List<Attr>, Vis, u64, List<Gparam>, List<Wpred>, Fields),
    IEnum (List<Attr>, Vis, u64, List<Gparam>, List<Wpred>, List<(u64, Fields)>),
    ITrait (List<Attr>, Vis, List<u64>, List<Gparam>, List<Bound>, List<Wpred>, List<FnSig>),
    IImpl (List<Attr>, List<Gparam>, Option<Ty>, Ty, List<Wpred>, Box<List<Item>>),
    IAlias (Vis, u64, List<Gparam>, List<Wpred>, Ty),
    IConst (Vis, u64, Ty, Expr),
    IUse (Vis, UseTree),
    IMacro (MacroItem),
    IMod (Vis, u64, Box<Option<List<Item>>>),
    IAttributed (List<Attr>, Box<Item>),
    IModuleLints (List<LintSettings>, Box<List<Item>>),
}

#[derive(Clone)]
pub enum Module {
    Module (List<u64>, List<Item>),
}

#[derive(Clone)]
pub enum Crate {
    Crate (Symtab, List<Module>),
}

#[derive(Clone)]
pub enum Bop {
    OpAdd,
    OpSub,
    OpMul,
    OpDiv,
    OpRem,
    OpBitAnd,
    OpBitOr,
    OpBitXor,
    OpShl,
    OpShr,
    OpEq,
    OpNe,
    OpLt,
    OpLe,
    OpGt,
    OpGe,
    OpAnd,
    OpOr,
}

#[derive(Clone)]
pub enum Lit {
    LUnit,
    LBool (bool),
    LInt (num_bigint::BigInt, Option<IntTy>),
    LChar (num_bigint::BigInt),
    LByte (u8),
    LStr (List<u8>),
    LByteStr (List<u8>),
}

#[derive(Clone)]
pub enum Uop {
    OpNeg,
    OpNot,
    OpDeref,
}

#[derive(Clone)]
pub enum RangeK {
    HalfOpen,
    Closed,
}

#[derive(Clone)]
pub enum ContainerKind {
    CBox,
    CRc,
    CPhantom,
}

#[derive(Clone)]
pub enum IntTy {
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
}

#[derive(Clone)]
pub enum Ty {
    TyUnit,
    TyBool,
    TyInt (IntTy),
    TyBigInt,
    TyStr,
    TyNever,
    TyTuple (Box<List<Ty>>),
    TyRef (Option<Lt>, Mut, Box<Ty>),
    TyBox (Box<Ty>),
    TyRc (Box<Ty>),
    TyDynFn (Box<List<Ty>>, Box<Ty>),
    TyPhantom (Box<Ty>),
    TyAdt (PathRef, Box<List<Ty>>),
    TySlice (Box<Ty>),
    TyArray (Box<Ty>, num_bigint::BigInt),
    TyVar (u64),
    TySelf,
    TyInfer,
    TyContainer (List<u64>, ContainerKind, Box<Ty>),
}

#[derive(Clone)]
pub enum Ident {
    Raw (u64),
    Local (u64, u64),
    Global (u64, List<u64>),
    Gen (u64),
}

#[derive(Clone)]
pub enum LintPath {
    LintPath (List<List<u8>>),
}

#[derive(Clone)]
pub enum Lt {
    LtStatic,
    LtAnon,
    LtNamed (u64),
}

#[derive(Clone)]
pub enum Mut {
    Shared,
    Mut,
}

#[derive(Clone)]
pub enum Vis {
    Priv,
    Pub,
    PubCrate,
}

#[derive(Clone)]
pub enum LintSettings {
    LintSettings (List<LintPath>, Option<List<u8>>),
}

#[derive(Clone)]
pub enum Derive {
    DClone,
    DCopy,
    DPartialEq,
    DEq,
    DDebug,
    DPartialOrd,
    DOrd,
}

#[derive(Clone)]
pub enum Attr {
    Derive (List<Derive>),
    Inline,
    Allow (LintSettings),
    ReprTransparent,
    CfgTest,
    TestAttr,
}

#[derive(Clone)]
pub enum Member {
    NamedField (u64),
    TupleIdx (u64),
}

#[derive(Clone)]
pub enum Symtab {
    SymTab (List<List<u8>>),
}

#[derive(Clone)]
pub enum PathRef {
    PathRef (List<u64>, Option<List<u64>>),
}
