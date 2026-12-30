theory RL_Surface
  imports RustLight_Syntax.Rust_Import
begin

text \<open>The surface projection forgets resolution metadata on the same AST. It
  retains literal suffixes, explicit type arguments, and every other source
  choice. A bare pattern may denote either a binder or a unit constructor.\<close>

fun surface_ident :: "ident \<Rightarrow> ident" where
  "surface_ident (Local s _) = Raw s"
| "surface_ident (Global s _) = Raw s"
| "surface_ident x = x"

definition surface_path :: "path_ref \<Rightarrow> path_ref" where
  "surface_path p = source_path (written_path p)"

primrec surface_ty :: "ty \<Rightarrow> ty" where
  "surface_ty TyUnit = TyUnit"
| "surface_ty TyBool = TyBool"
| "surface_ty (TyInt i) = TyInt i"
| "surface_ty TyBigInt = TyBigInt"
| "surface_ty TyStr = TyStr"
| "surface_ty TyNever = TyNever"
| "surface_ty (TyTuple ts) = TyTuple (map surface_ty ts)"
| "surface_ty (TyRef l m t) = TyRef l m (surface_ty t)"
| "surface_ty (TyBox t) = TyBox (surface_ty t)"
| "surface_ty (TyRc t) = TyRc (surface_ty t)"
| "surface_ty (TyDynFn ts t) = TyDynFn (map surface_ty ts) (surface_ty t)"
| "surface_ty (TyPhantom t) = TyPhantom (surface_ty t)"
| "surface_ty (TyContainer p k t) = TyContainer p k (surface_ty t)"
| "surface_ty (TyAdt p ts) = TyAdt (surface_path p) (map surface_ty ts)"
| "surface_ty (TySlice t) = TySlice (surface_ty t)"
| "surface_ty (TyArray t n) = TyArray (surface_ty t) n"
| "surface_ty (TyVar v) = TyVar v"
| "surface_ty TySelf = TySelf"
| "surface_ty TyInfer = TyInfer"

fun surface_binder :: "mut \<Rightarrow> ident \<Rightarrow> pat" where
  "surface_binder Shared (Raw s) = PRawIdent s"
| "surface_binder m x = PVar m x"

definition surface_ctor :: "path_ref \<Rightarrow> pat list option \<Rightarrow> pat" where
  "surface_ctor p ps = (case (written_path p,ps) of ([n],None) \<Rightarrow> PRawIdent n
     | _ \<Rightarrow> PCtor (surface_path p) ps)"

primrec surface_pat :: "pat \<Rightarrow> pat" where
  "surface_pat PWild = PWild"
| "surface_pat (PRawIdent s) = PRawIdent s"
| "surface_pat (PVar m x) = surface_binder m (surface_ident x)"
| "surface_pat (PAt m x p) = PAt m (surface_ident x) (surface_pat p)"
| "surface_pat (PLit l) = PLit l"
| "surface_pat (PRef m p) = PRef m (surface_pat p)"
| "surface_pat (PTuple ps) = PTuple (map surface_pat ps)"
| "surface_pat (PCtor p ps) = surface_ctor p (map_option (map surface_pat) ps)"
| "surface_pat (PAssocUnit p ts n) = PAssocUnit (surface_path p) ts n"
| "surface_pat (PStruct p fs rest) = PStruct (surface_path p) (map (map_prod id surface_pat) fs) rest"
| "surface_pat (POr ps) = POr (map surface_pat ps)"
| "surface_pat (PRange lo k hi) = PRange lo k hi"

primrec surface_fields :: "fields \<Rightarrow> fields" where
  "surface_fields FUnit = FUnit"
| "surface_fields (FTuple fs) = FTuple (map (map_prod id surface_ty) fs)"
| "surface_fields (FNamed fs) = FNamed (map (map_prod id (map_prod id surface_ty)) fs)"

fun surface_sig :: "fn_sig \<Rightarrow> fn_sig" where
  "surface_sig (FnSig n gs args ret ws) = FnSig n gs (map (map_prod surface_pat surface_ty) args)
      (map_option surface_ty ret) ws"

primrec surface_expr :: "expr \<Rightarrow> expr"
and surface_ekind :: "ekind \<Rightarrow> ekind"
and surface_arm :: "arm \<Rightarrow> arm"
and surface_blk :: "blk \<Rightarrow> blk"
and surface_stmt :: "stmt \<Rightarrow> stmt"
and surface_fn_decl :: "fn_decl \<Rightarrow> fn_decl" where
  "surface_expr (Expr k ann) = Expr (surface_ekind k) None"
| "surface_ekind (ELit l) = ELit l"
| "surface_ekind (EVar x) = EVar (surface_ident x)"
| "surface_ekind (EPath path ts) = EPath (surface_path path) ts"
| "surface_ekind (EAssocPath p ts n) = EAssocPath (surface_path p) ts n"
| "surface_ekind (ETuple es) = ETuple (map (surface_expr) es)"
| "surface_ekind (EArray es) = EArray (map (surface_expr) es)"
| "surface_ekind (ECtor path ts es) = ECtor (surface_path path) ts (map (surface_expr) es)"
| "surface_ekind (EStruct path ts fs) = EStruct (surface_path path) ts (map (map_prod id (surface_expr)) fs)"
| "surface_ekind (EField e fld) = EField (surface_expr e) fld"
| "surface_ekind (EIndex e i) = EIndex (surface_expr e) (surface_expr i)"
| "surface_ekind (EUnOp opr e) = EUnOp opr (surface_expr e)"
| "surface_ekind (EBinOp opr e e') = EBinOp opr (surface_expr e) (surface_expr e')"
| "surface_ekind (ECast e t) = ECast (surface_expr e) (surface_ty t)"
| "surface_ekind (EBorrow m e) = EBorrow m (surface_expr e)"
| "surface_ekind (ECall e ts args) = ECall (surface_expr e) ts (map (surface_expr) args)"
| "surface_ekind (EMethod e s ts args target) = EMethod (surface_expr e) s ts (map (surface_expr) args) None"
| "surface_ekind (ETraitCall tr t s ts args) = ETraitCall tr t s ts (map (surface_expr) args)"
| "surface_ekind (EIdentity p ts e) = EIdentity p (map surface_ty ts) (surface_expr e)"
| "surface_ekind (EBoxNew p e) = EBoxNew p (surface_expr e)"
| "surface_ekind (ERcNew p e) = ERcNew p (surface_expr e)"
| "surface_ekind (EPanic msg) = EPanic msg"
| "surface_ekind (EClosure mv args ret e) = EClosure mv args ret (surface_expr e)"
| "surface_ekind (EBlock b) = EBlock (surface_blk b)"
| "surface_ekind (EIf c b alt) = EIf (surface_expr c) (surface_blk b) (map_option (surface_expr) alt)"
| "surface_ekind (EIfLet p e b alt) = EIfLet (surface_pat p) (surface_expr e)
      (surface_blk b) (map_option (surface_expr) alt)"
| "surface_ekind (EIfLetChain cs b alt) =
      EIfLetChain (map (map_prod (map_option surface_pat) surface_expr) cs)
        (surface_blk b) (map_option (surface_expr) alt)"
| "surface_ekind (EMatch e arms) = EMatch (surface_expr e) (map (surface_arm) arms)"
| "surface_ekind (ELoop b) = ELoop (surface_blk b)"
| "surface_ekind (EWhile c b) = EWhile (surface_expr c) (surface_blk b)"
| "surface_ekind (EAssign e rhs) = EAssign (surface_expr e) (surface_expr rhs)"
| "surface_ekind (EAssignOp op e rhs) = EAssignOp op (surface_expr e) (surface_expr rhs)"
| "surface_arm (Arm p guard e) = Arm (surface_pat p) (map_option (surface_expr) guard) (surface_expr e)"
| "surface_blk (Body ss tail) = Body (map (surface_stmt) ss) (map_option (surface_expr) tail)"
| "surface_stmt (SLet p ann init) = SLet (surface_pat p) (map_option surface_ty ann) (map_option (surface_expr) init)"
| "surface_stmt (SExpr e semi) = SExpr (surface_expr e) semi"
| "surface_stmt (SReturn e) = SReturn (map_option (surface_expr) e)"
| "surface_stmt SBreak = SBreak"
| "surface_stmt SContinue = SContinue"
| "surface_stmt (SMacro m) = SMacro m"
| "surface_stmt (SLocalFn decl) = SLocalFn (surface_fn_decl decl)"
| "surface_fn_decl (FnDecl attrs v sig b) = FnDecl attrs v (surface_sig sig) (surface_blk b)"

fun surface_item :: "item \<Rightarrow> item" where
  "surface_item (IFn f) = IFn (surface_fn_decl f)"
| "surface_item (IConst v n t e) = IConst v n (surface_ty t) (surface_expr e)"
| "surface_item (IEnum a v n g w vs) = IEnum a v n g w (map (map_prod id surface_fields) vs)"
| "surface_item (IStruct a v n g w fs) = IStruct a v n g w (surface_fields fs)"
| "surface_item (IAlias v n g w t) = IAlias v n g w (surface_ty t)"
| "surface_item (IMod v n xs) = IMod v n (map_option (map surface_item) xs)"
| "surface_item (IAttributed attrs i) = IAttributed attrs (surface_item i)"
| "surface_item (IModuleLints lints xs) = IModuleLints lints (map surface_item xs)"
| "surface_item (IImpl a g tr t w fs) = IImpl a g (map_option surface_ty tr) (surface_ty t) w (map surface_item fs)"
| "surface_item i = i"

fun surface_module :: "module \<Rightarrow> module" where
  "surface_module (Module m xs) = Module m (map surface_item xs)"

fun surface_crate :: "crate \<Rightarrow> crate" where
  "surface_crate (Crate tab ms) = Crate tab (map surface_module ms)"

definition certify_surface :: "crate \<Rightarrow> crate option \<Rightarrow> crate option" where
  "certify_surface source candidate = Option.bind candidate
     (\<lambda>c. if surface_crate c = surface_crate source then Some c else None)"

end
