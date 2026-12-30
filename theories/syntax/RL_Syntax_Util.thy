theory RL_Syntax_Util
  imports RL_Syntax
begin

fun typeof_expr :: "expr \<Rightarrow> ty option" where
  "typeof_expr (Expr k ann) = ann"

definition mk_add_assign :: "ident \<Rightarrow> expr \<Rightarrow> expr" where
  "mk_add_assign x rhs = Expr (EAssignOp OpAdd (Expr (EVar x) None) rhs) None"

fun mk_while :: "expr \<Rightarrow> blk \<Rightarrow> expr" where
  "mk_while c (Body ss tail) =
    (let stop = Expr (EBlock (Body [SBreak] None)) None;
         test = Expr (EIf c (Body [] None) (Some stop)) None
     in Expr (ELoop (Body (SExpr test True # ss) tail)) None)"

text \<open>This syntactic gate can run both before and after elaboration. Empty
  annotation slots are allowed. A filled slot must use a supported type.
  TyNever admits the result of a diverging expression such as panic.\<close>

fun wf_mono_ty :: "ty \<Rightarrow> bool" where
  "wf_mono_ty TyUnit = True"
| "wf_mono_ty TyBool = True"
| "wf_mono_ty (TyInt i) = True"
| "wf_mono_ty TyNever = True"
| "wf_mono_ty (TyTuple ts) = list_all wf_mono_ty ts"
| "wf_mono_ty (TyRef l m t) = wf_mono_ty t"
| "wf_mono_ty (TyBox t) = wf_mono_ty t"
| "wf_mono_ty (TyRc t) = wf_mono_ty t"
| "wf_mono_ty (TyContainer p k t) = (k \<noteq> CPhantom \<and> wf_mono_ty t)"
| "wf_mono_ty (TyAdt path ts) = (ts = [])"
| "wf_mono_ty _ = False"

fun wf_mono_lit :: "lit \<Rightarrow> bool" where
  "wf_mono_lit LUnit = True"
| "wf_mono_lit (LBool b) = True"
| "wf_mono_lit (LInt n suffix) = True"
| "wf_mono_lit (LByte b) = True"
| "wf_mono_lit _ = False"

definition all_opt :: "('a \<Rightarrow> bool) \<Rightarrow> 'a option \<Rightarrow> bool" where
  "all_opt f x = (case x of None \<Rightarrow> True | Some y \<Rightarrow> f y)"

lemma all_opt_cong [fundef_cong]:
  "xs = ys \<Longrightarrow> (\<And>x. x \<in> set_option ys \<Longrightarrow> f x = g x) \<Longrightarrow> all_opt f xs = all_opt g ys"
  by (cases ys) (simp_all add: all_opt_def)

fun wf_mono_pat :: "pat \<Rightarrow> bool" where
  "wf_mono_pat PWild = (True)"
| "wf_mono_pat (PRawIdent s) = (True)"
| "wf_mono_pat (PVar m x) = (True)"
| "wf_mono_pat (PAt m x p) = (wf_mono_pat p)"
| "wf_mono_pat (PLit l) = (wf_mono_lit l)"
| "wf_mono_pat (PRef m p) = (wf_mono_pat p)"
| "wf_mono_pat (PTuple ps) = (list_all wf_mono_pat ps)"
| "wf_mono_pat (PCtor path ps) = all_opt (list_all wf_mono_pat) ps"
| "wf_mono_pat (PAssocUnit p ts n) = False"
| "wf_mono_pat (PStruct path fs rest) = (list_all (\<lambda>(s,x). wf_mono_pat x) fs)"
| "wf_mono_pat (POr ps) = (list_all wf_mono_pat ps)"
| "wf_mono_pat (PRange lo k hi) = (all_opt wf_mono_lit lo \<and> all_opt wf_mono_lit hi)"

primrec wf_mono_fields :: "fields \<Rightarrow> bool" where
  "wf_mono_fields FUnit = (True)"
| "wf_mono_fields (FTuple fs) = (list_all (\<lambda>(v,t). wf_mono_ty t) fs)"
| "wf_mono_fields (FNamed fs) = (list_all (\<lambda>(v,s,t). wf_mono_ty t) fs)"

primrec wf_mono_fn_sig :: "fn_sig \<Rightarrow> bool" where
  "wf_mono_fn_sig (FnSig s gs args ret ws) = (gs = [] \<and> list_all (\<lambda>(p,t). wf_mono_pat p \<and> wf_mono_ty t) args \<and> all_opt wf_mono_ty ret \<and> ws = [])"

text \<open>A resolved function or tuple constructor has a callable signature
  in its expression annotation. Source-level dynamic function types remain
  outside the monomorphic declaration fragment.\<close>

fun wf_mono_lint :: "lint_settings \<Rightarrow> bool" where
  "wf_mono_lint (LintSettings ps _) = (LintPath [''overflowing_literals''] \<notin> set ps)"

fun wf_mono_attr :: "attr \<Rightarrow> bool" where
  "wf_mono_attr (Allow spec) = wf_mono_lint spec"
| "wf_mono_attr _ = True"

definition mono_annotation :: "ekind \<Rightarrow> ty \<Rightarrow> bool" where
  "mono_annotation k t = (case t of TyDynFn args ret \<Rightarrow>
    (case k of EVar (Global _ _) \<Rightarrow> True | EPath _ [] \<Rightarrow> True | _ \<Rightarrow> False)
     \<and> list_all wf_mono_ty args \<and> wf_mono_ty ret
   | _ \<Rightarrow> wf_mono_ty t)"

fun wf_mono_expr :: "expr \<Rightarrow> bool"
and wf_mono_ekind :: "ekind \<Rightarrow> bool"
and wf_mono_arm :: "arm \<Rightarrow> bool"
and wf_mono_blk :: "blk \<Rightarrow> bool"
and wf_mono_stmt :: "stmt \<Rightarrow> bool"
and wf_mono_fn_decl :: "fn_decl \<Rightarrow> bool" where
  "wf_mono_expr (Expr k ann) = (wf_mono_ekind k \<and> all_opt (mono_annotation k) ann)"
| "wf_mono_ekind (ELit l) = (wf_mono_lit l)"
| "wf_mono_ekind (EVar x) = (True)"
| "wf_mono_ekind (EPath path ts) = (ts = [])"
| "wf_mono_ekind (EAssocPath p ts n) = False"
| "wf_mono_ekind (ETuple es) = (list_all wf_mono_expr es)"
| "wf_mono_ekind (EArray es) = (False)"
| "wf_mono_ekind (ECtor path ts es) = (ts = [] \<and> list_all wf_mono_expr es)"
| "wf_mono_ekind (EStruct path ts fs) = (ts = [] \<and> list_all (\<lambda>(s,x). wf_mono_expr x) fs)"
| "wf_mono_ekind (EField e fld) = (wf_mono_expr e)"
| "wf_mono_ekind (EIndex e i) = (False)"
| "wf_mono_ekind (EUnOp opr e) = (wf_mono_expr e)"
| "wf_mono_ekind (EBinOp opr e e') = (wf_mono_expr e \<and> wf_mono_expr e')"
| "wf_mono_ekind (ECast e t) = (wf_mono_expr e \<and> wf_mono_ty t)"
| "wf_mono_ekind (EBorrow m e) = (wf_mono_expr e)"
| "wf_mono_ekind (ECall e ts args) = (wf_mono_expr e \<and> ts = [] \<and> list_all wf_mono_expr args)"
| "wf_mono_ekind (EMethod e s ts args target) = (wf_mono_expr e \<and> ts = [] \<and> s = SYM_CLONE \<and> args = [])"
| "wf_mono_ekind (ETraitCall tr t s ts args) = (False)"
| "wf_mono_ekind (EIdentity p ts e) = (length ts \<le> 1 \<and> list_all wf_mono_ty ts \<and> wf_mono_expr e)"
| "wf_mono_ekind (EBoxNew p e) = (wf_mono_expr e)"
| "wf_mono_ekind (ERcNew p e) = (wf_mono_expr e)"
| "wf_mono_ekind (EPanic msg) = (True)"
| "wf_mono_ekind (EClosure mv args ret e) = (False)"
| "wf_mono_ekind (EBlock b) = (wf_mono_blk b)"
| "wf_mono_ekind (EIf c b alt) = (wf_mono_expr c \<and> wf_mono_blk b \<and> all_opt wf_mono_expr alt)"
| "wf_mono_ekind (EIfLet p c b alt) =
     (wf_mono_pat p \<and> wf_mono_expr c \<and> wf_mono_blk b \<and> all_opt wf_mono_expr alt)"
| "wf_mono_ekind (EIfLetChain cs b alt) = False"
| "wf_mono_ekind (EMatch e arms) = (wf_mono_expr e \<and> list_all wf_mono_arm arms)"
| "wf_mono_ekind (ELoop b) = (False)"
| "wf_mono_ekind (EWhile c b) = False"
| "wf_mono_ekind (EAssign e rhs) = (wf_mono_expr e \<and> wf_mono_expr rhs)"
| "wf_mono_ekind (EAssignOp op e rhs) = (compound_operator op \<and> wf_mono_expr e \<and> wf_mono_expr rhs)"
| "wf_mono_arm (Arm p guard e) = (wf_mono_pat p \<and> all_opt wf_mono_expr guard \<and> wf_mono_expr e)"
| "wf_mono_blk (Body ss tail) = (list_all wf_mono_stmt ss \<and> all_opt wf_mono_expr tail)"
| "wf_mono_stmt (SLet p ann init) = (wf_mono_pat p \<and> all_opt wf_mono_ty ann \<and> all_opt wf_mono_expr init)"
| "wf_mono_stmt (SExpr e semi) = (wf_mono_expr e)"
| "wf_mono_stmt (SReturn e) = (all_opt wf_mono_expr e)"
| "wf_mono_stmt SBreak = (False)"
| "wf_mono_stmt SContinue = (False)"
| "wf_mono_stmt (SLocalFn f) = (wf_mono_fn_decl f)"
| "wf_mono_stmt (SMacro m) = False"
| "wf_mono_fn_decl (FnDecl attrs v sig b) = (list_all wf_mono_attr attrs \<and> wf_mono_fn_sig sig \<and> wf_mono_blk b)"

fun is_method :: "item \<Rightarrow> bool" where
  "is_method (IFn _) = True"
| "is_method _ = False"

fun method_decl :: "item \<Rightarrow> fn_decl option" where
  "method_decl (IFn d) = Some d"
| "method_decl _ = None"

definition impl_functions :: "item list \<Rightarrow> fn_decl list" where
  "impl_functions xs = List.map_filter method_decl xs"

fun wf_mono_item :: "item \<Rightarrow> bool" where
  "wf_mono_item (IFn f) = (wf_mono_fn_decl f)"
| "wf_mono_item (IStruct attrs v s gs ws fs) = (gs = [] \<and> ws = [] \<and> wf_mono_fields fs)"
| "wf_mono_item (IEnum attrs v s gs ws variants) = (gs = [] \<and> ws = [] \<and> list_all (\<lambda>(s,fs). wf_mono_fields fs) variants)"
| "wf_mono_item (ITrait attrs v tr gs bs ws sigs) = (False)"
| "wf_mono_item (IImpl attrs gs tr t ws fns) = (list_all wf_mono_attr attrs \<and>
     gs = [] \<and> tr = None \<and> wf_mono_ty t \<and> ws = [] \<and> list_all is_method fns \<and> list_all wf_mono_item fns)"
| "wf_mono_item (IAlias v s gs ws t) = (gs = [] \<and> ws = [] \<and> wf_mono_ty t)"
| "wf_mono_item (IConst v s t e) = (wf_mono_ty t \<and> wf_mono_expr e)"
| "wf_mono_item (IUse v tree) = (True)"
| "wf_mono_item (IMod v s items) = (all_opt (list_all wf_mono_item) items)"
| "wf_mono_item (IMacro _) = False"
| "wf_mono_item (IAttributed attrs i) = (list_all wf_mono_attr attrs \<and> wf_mono_item i)"
| "wf_mono_item (IModuleLints lints xs) = (list_all wf_mono_lint lints \<and> list_all wf_mono_item xs)"

primrec wf_mono_module :: "module \<Rightarrow> bool" where
  "wf_mono_module (Module path items) = (list_all wf_mono_item items)"

primrec wf_mono_crate :: "crate \<Rightarrow> bool" where
  "wf_mono_crate (Crate names modules) = (list_all wf_mono_module modules)"

abbreviation wf_mono :: "crate \<Rightarrow> bool" where "wf_mono \<equiv> wf_mono_crate"

text \<open>Bottom-up rewriting visits each expression once, including local
  function bodies. The fold supplies each node with the ordered results
  of its immediate expression children, across intervening blocks and arms.\<close>

primrec map_expr :: "(expr \<Rightarrow> expr) \<Rightarrow> expr \<Rightarrow> expr"
and map_ekind :: "(expr \<Rightarrow> expr) \<Rightarrow> ekind \<Rightarrow> ekind"
and map_arm :: "(expr \<Rightarrow> expr) \<Rightarrow> arm \<Rightarrow> arm"
and map_blk :: "(expr \<Rightarrow> expr) \<Rightarrow> blk \<Rightarrow> blk"
and map_stmt :: "(expr \<Rightarrow> expr) \<Rightarrow> stmt \<Rightarrow> stmt"
and map_fn_decl :: "(expr \<Rightarrow> expr) \<Rightarrow> fn_decl \<Rightarrow> fn_decl" where
  "map_expr f (Expr k ann) = f (Expr (map_ekind f k) ann)"
| "map_ekind f (ELit l) = ELit l"
| "map_ekind f (EVar x) = EVar x"
| "map_ekind f (EPath path ts) = EPath path ts"
| "map_ekind f (EAssocPath p ts n) = EAssocPath p ts n"
| "map_ekind f (ETuple es) = ETuple (map (map_expr f) es)"
| "map_ekind f (EArray es) = EArray (map (map_expr f) es)"
| "map_ekind f (ECtor path ts es) = ECtor path ts (map (map_expr f) es)"
| "map_ekind f (EStruct path ts fs) = EStruct path ts (map (map_prod id (map_expr f)) fs)"
| "map_ekind f (EField e fld) = EField (map_expr f e) fld"
| "map_ekind f (EIndex e i) = EIndex (map_expr f e) (map_expr f i)"
| "map_ekind f (EUnOp opr e) = EUnOp opr (map_expr f e)"
| "map_ekind f (EBinOp opr e e') = EBinOp opr (map_expr f e) (map_expr f e')"
| "map_ekind f (ECast e t) = ECast (map_expr f e) t"
| "map_ekind f (EBorrow m e) = EBorrow m (map_expr f e)"
| "map_ekind f (ECall e ts args) = ECall (map_expr f e) ts (map (map_expr f) args)"
| "map_ekind f (EMethod e s ts args target) = EMethod (map_expr f e) s ts (map (map_expr f) args) target"
| "map_ekind f (ETraitCall tr t s ts args) = ETraitCall tr t s ts (map (map_expr f) args)"
| "map_ekind f (EIdentity p ts e) = EIdentity p ts (map_expr f e)"
| "map_ekind f (EBoxNew p e) = EBoxNew p (map_expr f e)"
| "map_ekind f (ERcNew p e) = ERcNew p (map_expr f e)"
| "map_ekind f (EPanic msg) = EPanic msg"
| "map_ekind f (EClosure mv args ret e) = EClosure mv args ret (map_expr f e)"
| "map_ekind f (EBlock b) = EBlock (map_blk f b)"
| "map_ekind f (EIf c b alt) = EIf (map_expr f c) (map_blk f b) (map_option (map_expr f) alt)"
| "map_ekind f (EIfLet p c b alt) = EIfLet p (map_expr f c) (map_blk f b) (map_option (map_expr f) alt)"
| "map_ekind f (EIfLetChain cs b alt) =
     EIfLetChain (map (map_prod id (map_expr f)) cs) (map_blk f b) (map_option (map_expr f) alt)"
| "map_ekind f (EMatch e arms) = EMatch (map_expr f e) (map (map_arm f) arms)"
| "map_ekind f (ELoop b) = ELoop (map_blk f b)"
| "map_ekind f (EWhile c b) = EWhile (map_expr f c) (map_blk f b)"
| "map_ekind f (EAssign e rhs) = EAssign (map_expr f e) (map_expr f rhs)"
| "map_ekind f (EAssignOp op e rhs) = EAssignOp op (map_expr f e) (map_expr f rhs)"
| "map_arm f (Arm p guard e) = Arm p (map_option (map_expr f) guard) (map_expr f e)"
| "map_blk f (Body ss tail) = Body (map (map_stmt f) ss) (map_option (map_expr f) tail)"
| "map_stmt f (SLet p ann init) = SLet p ann (map_option (map_expr f) init)"
| "map_stmt f (SExpr e semi) = SExpr (map_expr f e) semi"
| "map_stmt f (SReturn e) = SReturn (map_option (map_expr f) e)"
| "map_stmt f SBreak = SBreak"
| "map_stmt f SContinue = SContinue"
| "map_stmt f (SLocalFn decl) = SLocalFn (map_fn_decl f decl)"
| "map_stmt f (SMacro m) = SMacro m"
| "map_fn_decl f (FnDecl attrs v sig b) = FnDecl attrs v sig (map_blk f b)"

fun option_list :: "'a option \<Rightarrow> 'a list" where
  "option_list None = []"
| "option_list (Some x) = [x]"

primrec fold_expr :: "(expr \<Rightarrow> 'a list \<Rightarrow> 'a) \<Rightarrow> expr \<Rightarrow> 'a"
and fold_ekind :: "(expr \<Rightarrow> 'a list \<Rightarrow> 'a) \<Rightarrow> ekind \<Rightarrow> 'a list"
and fold_arm :: "(expr \<Rightarrow> 'a list \<Rightarrow> 'a) \<Rightarrow> arm \<Rightarrow> 'a list"
and fold_blk :: "(expr \<Rightarrow> 'a list \<Rightarrow> 'a) \<Rightarrow> blk \<Rightarrow> 'a list"
and fold_stmt :: "(expr \<Rightarrow> 'a list \<Rightarrow> 'a) \<Rightarrow> stmt \<Rightarrow> 'a list"
and fold_fn_decl :: "(expr \<Rightarrow> 'a list \<Rightarrow> 'a) \<Rightarrow> fn_decl \<Rightarrow> 'a list" where
  "fold_expr f (Expr k ann) = f (Expr k ann) (fold_ekind f k)"
| "fold_ekind f (ELit l) = []"
| "fold_ekind f (EVar x) = []"
| "fold_ekind f (EPath path ts) = []"
| "fold_ekind f (EAssocPath p ts n) = []"
| "fold_ekind f (ETuple es) = map (fold_expr f) es"
| "fold_ekind f (EArray es) = map (fold_expr f) es"
| "fold_ekind f (ECtor path ts es) = map (fold_expr f) es"
| "fold_ekind f (EStruct path ts fs) = map snd (map (map_prod id (fold_expr f)) fs)"
| "fold_ekind f (EField e fld) = [fold_expr f e]"
| "fold_ekind f (EIndex e i) = [fold_expr f e, fold_expr f i]"
| "fold_ekind f (EUnOp opr e) = [fold_expr f e]"
| "fold_ekind f (EBinOp opr e e') = [fold_expr f e, fold_expr f e']"
| "fold_ekind f (ECast e t) = [fold_expr f e]"
| "fold_ekind f (EBorrow m e) = [fold_expr f e]"
| "fold_ekind f (ECall e ts args) = fold_expr f e # map (fold_expr f) args"
| "fold_ekind f (EMethod e s ts args target) = fold_expr f e # map (fold_expr f) args"
| "fold_ekind f (ETraitCall tr t s ts args) = map (fold_expr f) args"
| "fold_ekind f (EIdentity p ts e) = [fold_expr f e]"
| "fold_ekind f (EBoxNew p e) = [fold_expr f e]"
| "fold_ekind f (ERcNew p e) = [fold_expr f e]"
| "fold_ekind f (EPanic msg) = []"
| "fold_ekind f (EClosure mv args ret e) = [fold_expr f e]"
| "fold_ekind f (EBlock b) = fold_blk f b"
| "fold_ekind f (EIf c b alt) = fold_expr f c # fold_blk f b @ option_list (map_option (fold_expr f) alt)"
| "fold_ekind f (EIfLet p c b alt) = fold_expr f c # fold_blk f b @ option_list (map_option (fold_expr f) alt)"
| "fold_ekind f (EIfLetChain cs b alt) =
     map snd (map (map_prod id (fold_expr f)) cs) @ fold_blk f b @ option_list (map_option (fold_expr f) alt)"
| "fold_ekind f (EMatch e arms) = fold_expr f e # concat (map (fold_arm f) arms)"
| "fold_ekind f (ELoop b) = fold_blk f b"
| "fold_ekind f (EWhile c b) = fold_expr f c # fold_blk f b"
| "fold_ekind f (EAssign e rhs) = [fold_expr f e, fold_expr f rhs]"
| "fold_ekind f (EAssignOp op e rhs) = [fold_expr f e, fold_expr f rhs]"
| "fold_arm f (Arm p guard e) = option_list (map_option (fold_expr f) guard) @ [fold_expr f e]"
| "fold_blk f (Body ss tail) = concat (map (fold_stmt f) ss) @ option_list (map_option (fold_expr f) tail)"
| "fold_stmt f (SLet p ann init) = option_list (map_option (fold_expr f) init)"
| "fold_stmt f (SExpr e semi) = [fold_expr f e]"
| "fold_stmt f (SReturn e) = option_list (map_option (fold_expr f) e)"
| "fold_stmt f SBreak = []"
| "fold_stmt f SContinue = []"
| "fold_stmt f (SLocalFn decl) = fold_fn_decl f decl"
| "fold_stmt f (SMacro m) = []"
| "fold_fn_decl f (FnDecl attrs v sig b) = fold_blk f b"

text \<open>Free local names are computed with lexical binders. Before resolution,
  a bare pattern name is provisionally treated as a binding. Global paths and
  explicitly global identifiers contribute no local names.\<close>

primrec pat_bindings :: "pat \<Rightarrow> ident list" where
  "pat_bindings PWild = []"
| "pat_bindings (PRawIdent s) = [Raw s]"
| "pat_bindings (PVar m x) = [x]"
| "pat_bindings (PAt m x p) = x # pat_bindings p"
| "pat_bindings (PLit l) = []"
| "pat_bindings (PRef m p) = pat_bindings p"
| "pat_bindings (PTuple ps) = concat (map pat_bindings ps)"
| "pat_bindings (PCtor path ps) = case_option [] concat (map_option (map pat_bindings) ps)"
| "pat_bindings (PAssocUnit p ts n) = []"
| "pat_bindings (PStruct path fs rest) = concat (map snd (map (map_prod id pat_bindings) fs))"
| "pat_bindings (POr ps) = remdups (concat (map pat_bindings ps))"
| "pat_bindings (PRange lo k hi) = []"

definition outside :: "ident list \<Rightarrow> ident list \<Rightarrow> ident list" where
  "outside bound_names = filter (\<lambda>x. x \<notin> set bound_names)"

fun arg_bindings :: "fn_sig \<Rightarrow> ident list" where
  "arg_bindings (FnSig s gs args ret ws) = concat (map (pat_bindings \<circ> fst) args)"

fun local_fn_names :: "stmt \<Rightarrow> ident list" where
  "local_fn_names (SLocalFn (FnDecl attrs v (FnSig s gs args ret ws) b)) = [Raw s]"
| "local_fn_names _ = []"

primrec fv_expr :: "expr \<Rightarrow> ident list"
and fv_ekind :: "ekind \<Rightarrow> ident list"
and fv_arm :: "arm \<Rightarrow> ident list"
and fv_blk :: "blk \<Rightarrow> ident list"
and fv_stmt :: "stmt \<Rightarrow> ident list \<times> ident list"
and fv_fn_decl :: "fn_decl \<Rightarrow> ident list" where
  "fv_expr (Expr k ann) = fv_ekind k"
| "fv_ekind (ELit l) = []"
| "fv_ekind (EVar x) = (case x of Global _ _ \<Rightarrow> [] | _ \<Rightarrow> [x])"
| "fv_ekind (EPath path ts) = []"
| "fv_ekind (EAssocPath p ts n) = []"
| "fv_ekind (ETuple es) = concat (map fv_expr es)"
| "fv_ekind (EArray es) = concat (map fv_expr es)"
| "fv_ekind (ECtor path ts es) = concat (map fv_expr es)"
| "fv_ekind (EStruct path ts fs) = concat (map snd (map (map_prod id fv_expr) fs))"
| "fv_ekind (EField e fld) = fv_expr e"
| "fv_ekind (EIndex e i) = fv_expr e @ fv_expr i"
| "fv_ekind (EUnOp opr e) = fv_expr e"
| "fv_ekind (EBinOp opr e e') = fv_expr e @ fv_expr e'"
| "fv_ekind (ECast e t) = fv_expr e"
| "fv_ekind (EBorrow m e) = fv_expr e"
| "fv_ekind (ECall e ts args) = fv_expr e @ concat (map fv_expr args)"
| "fv_ekind (EMethod e s ts args target) = fv_expr e @ concat (map fv_expr args)"
| "fv_ekind (ETraitCall tr t s ts args) = concat (map fv_expr args)"
| "fv_ekind (EIdentity p ts e) = fv_expr e"
| "fv_ekind (EBoxNew p e) = fv_expr e"
| "fv_ekind (ERcNew p e) = fv_expr e"
| "fv_ekind (EPanic msg) = []"
| "fv_ekind (EClosure mv args ret e) = outside (concat (map (pat_bindings \<circ> fst) args)) (fv_expr e)"
| "fv_ekind (EBlock b) = fv_blk b"
| "fv_ekind (EIf c b alt) = fv_expr c @ fv_blk b @ concat (option_list (map_option fv_expr alt))"
| "fv_ekind (EIfLet p c b alt) =
     fv_expr c @ outside (pat_bindings p) (fv_blk b) @ concat (option_list (map_option fv_expr alt))"
| "fv_ekind (EIfLetChain cs b alt) =
     foldr (\<lambda>(bound_names, refs) later. refs @ outside bound_names later)
       (map (map_prod (case_option [] pat_bindings) fv_expr) cs) (fv_blk b) @
       concat (option_list (map_option fv_expr alt))"
| "fv_ekind (EMatch e arms) = fv_expr e @ concat (map fv_arm arms)"
| "fv_ekind (ELoop b) = fv_blk b"
| "fv_ekind (EWhile c b) = fv_expr c @ fv_blk b"
| "fv_ekind (EAssign e rhs) = fv_expr e @ fv_expr rhs"
| "fv_ekind (EAssignOp op e rhs) = fv_expr e @ fv_expr rhs"
| "fv_arm (Arm p guard e) = outside (pat_bindings p) (concat (option_list (map_option fv_expr guard)) @ fv_expr e)"
| "fv_blk (Body ss tail) = outside (concat (map local_fn_names ss))
    (foldr (\<lambda>(bound_names, refs) later. refs @ outside bound_names later)
      (map fv_stmt ss) (concat (option_list (map_option fv_expr tail))))"
| "fv_stmt (SLet p ann init) = (pat_bindings p, concat (option_list (map_option fv_expr init)))"
| "fv_stmt (SExpr e semi) = ([], fv_expr e)"
| "fv_stmt (SReturn e) = ([], concat (option_list (map_option fv_expr e)))"
| "fv_stmt SBreak = ([], [])"
| "fv_stmt SContinue = ([], [])"
| "fv_stmt (SLocalFn f) = ([], fv_fn_decl f)"
| "fv_stmt (SMacro m) = ([], [])"
| "fv_fn_decl (FnDecl attrs v sig b) = outside (arg_bindings sig) (fv_blk b)"

definition free_vars :: "expr \<Rightarrow> ident list" where
  "free_vars e = remdups (fv_expr e)"

end
