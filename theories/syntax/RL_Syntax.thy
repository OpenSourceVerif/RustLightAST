theory RL_Syntax
  imports RL_Ops
begin

datatype pat =
    PWild
  | PRawIdent sym_id
  | PVar mut ident
  | PAt mut ident pat
  | PLit lit
  | PRef mut pat
  | PTuple "pat list"
  | PCtor path_id "pat list"
  | PStruct path_id "(sym_id \<times> pat) list" bool
  | POr "pat list"
  | PRange "lit option" range_k "lit option"

datatype bound =
    BTrait trait_id "ty list"
  | BLifetime lt

datatype gparam =
    GPType tyvar_id "bound list"
  | GPLifetime lt

datatype wpred =
    WType ty "bound list"
  | WLifetime lt "lt list"

datatype fields =
    FUnit
  | FTuple "(vis \<times> ty) list"
  | FNamed "(vis \<times> sym_id \<times> ty) list"

datatype fn_sig =
    FnSig sym_id "gparam list" "(pat \<times> ty) list" "ty option" "wpred list"

datatype expr =
    Expr ekind "ty option"
and ekind =
    ELit lit
  | EVar ident
  | EPath path_id "ty list"
  | ETuple "expr list"
  | EArray "expr list"
  | ECtor path_id "ty list" "expr list"
  | EStruct path_id "ty list" "(sym_id \<times> expr) list"
  | EField expr member
  | EIndex expr expr
  | EUnOp uop expr
  | EBinOp bop expr expr
  | ECast expr ty
  | EBorrow mut expr
  | ECall expr "ty list" "expr list"
  | EMethod expr sym_id "ty list" "expr list" "path_id option"
  | ETraitCall trait_id ty sym_id "ty list" "expr list"
  | EBoxNew expr
  | ERcNew expr
  | EPanic "byte list option"
  | EClosure bool "(pat \<times> ty option) list" "ty option" expr
  | EBlock blk
  | EIf expr blk "expr option"
  | EMatch expr "arm list"
  | ELoop blk
  | EAssign expr expr
and arm =
    Arm pat "expr option" expr
and blk =
    Body "stmt list" "expr option"
and stmt =
    SLet pat "ty option" "expr option"
  | SExpr expr bool
  | SReturn "expr option"
  | SBreak
  | SContinue
  | SLocalFn fn_decl
and fn_decl =
    FnDecl "attr list" vis fn_sig blk

datatype use_tree =
    UName sym_id
  | URename sym_id sym_id
  | UGlob
  | UPath sym_id use_tree
  | UGroup "use_tree list"

datatype item =
    IFn fn_decl
  | IStruct "attr list" vis sym_id "gparam list" "wpred list" fields
  | IEnum "attr list" vis sym_id "gparam list" "wpred list" "(sym_id \<times> fields) list"
  | ITrait "attr list" vis trait_id "gparam list" "bound list" "wpred list" "fn_sig list"
  | IImpl "attr list" "gparam list" "trait_id option" ty "wpred list" "fn_decl list"
  | IAlias vis sym_id "gparam list" "wpred list" ty
  | IConst vis sym_id ty expr
  | IUse vis use_tree
  | IMod vis sym_id "item list option"

datatype module =
    Module path_id "item list"

datatype crate =
    Crate symtab "module list"

end
