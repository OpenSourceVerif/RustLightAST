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
  | PCtor path_ref "pat list option"
  | PAssocUnit path_ref "ty list" sym_id
  | PStruct path_ref "(sym_id \<times> pat) list" bool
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

text \<open>A macro can inspect the spelling of a literal token before decoding.
  Keep the token spelling alongside its decoded Rust string value.\<close>
datatype macro_string_literal =
  MacroStringLiteral (macro_literal_spelling: "byte list") (macro_literal_bytes: "byte list")

text \<open>Rust declarative macros match and emit token trees. Keep the three
  delimiters distinct and retain the spelling of each token. No macro
  expansion or type-checking of the expansion is implied by this syntax.\<close>
datatype delim = Round | Square | Curly
datatype lex_kind = NameTok | LiteralTok | PunctTok | CommentTok
datatype lexeme = Atom lex_kind string | Group delim "lexeme list"

datatype macro_item =
    MacroRules string "lexeme list" "lexeme list"
  | MacroInvocation string "lexeme list"

datatype expr =
    Expr ekind "ty option"
and ekind =
    ELit lit
  | EVar ident
  | EPath path_ref "ty list"
  | EAssocPath path_ref "ty list" sym_id
  | ETuple "expr list"
  | EArray "expr list"
  | ECtor path_ref "ty list" "expr list"
  | EStruct path_ref "ty list" "(sym_id \<times> expr) list"
  | EField expr member
  | EIndex expr expr
  | EUnOp uop expr
  | EBinOp bop expr expr
  | ECast expr ty
  | EBorrow mut expr
  | ECall expr "ty list" "expr list"
  | EMethod expr sym_id "ty list" "expr list" "path_id option"
  | ETraitCall trait_id ty sym_id "ty list" "expr list"
  | EIdentity path_id "ty list" expr
  | EBoxNew "path_id option" expr
  | ERcNew "path_id option" expr
  | EPanic "macro_string_literal option"
  | EClosure bool "(pat \<times> ty option) list" "ty option" expr
  | EBlock blk
  | EIf expr blk "expr option"
  | EIfLet pat expr blk "expr option"
  | EIfLetChain "(pat option \<times> expr) list" blk "expr option"
  | EMatch expr "arm list"
  | ELoop blk
  | EWhile expr blk
  | EAssign expr expr
  | EAssignOp bop expr expr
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
  | SMacro macro_item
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
  | IImpl "attr list" "gparam list" "ty option" ty "wpred list" "item list"
  | IAlias vis sym_id "gparam list" "wpred list" ty
  | IConst vis sym_id ty expr
  | IUse vis use_tree
  | IMacro macro_item
  | IMod vis sym_id "item list option"
  | IAttributed "attr list" item
  | IModuleLints "lint_settings list" "item list"

datatype module =
    Module path_id "item list"

datatype crate =
    Crate symtab "module list"

end
