theory RL_Diff_Export
  imports RL_Semantics "HOL-Library.Code_Target_Numeral" "HOL-Library.Simps_Case_Conv"
begin

text \<open>Compile recursive fuel patterns to executable case expressions before
  selecting the arbitrary-precision integer representation of natural numbers.\<close>

case_of_simps read_attrs_code: read_attrs.simps
declare read_attrs_code[code]

case_of_simps resolve_expr_code: resolve_expr.simps
declare resolve_expr_code[code]

case_of_simps resolve_block_code: resolve_block.simps
declare resolve_block_code[code]

case_of_simps check_expr_code: check_expr.simps
declare check_expr_code[code]

case_of_simps check_stmts_code: check_stmts.simps
declare check_stmts_code[code]

definition observe :: "eval_res \<Rightarrow> integer \<times> integer" where
  "observe result = (case result of ResPanic \<Rightarrow> (0,0) | ResVal (VBool b) \<Rightarrow> (1,if b then 1 else 0)
    | ResVal (VInt t i) \<Rightarrow> (case t of U8 \<Rightarrow> 2 | U16 \<Rightarrow> 3 | U32 \<Rightarrow> 4 | U64 \<Rightarrow> 5 | U128 \<Rightarrow> 6 | Usize \<Rightarrow> 7
                     | I8 \<Rightarrow> 8 | I16 \<Rightarrow> 9 | I32 \<Rightarrow> 10 | I64 \<Rightarrow> 11 | I128 \<Rightarrow> 12 | Isize \<Rightarrow> 13, integer_of_int i)
    | ResTimeout \<Rightarrow> (14,0) | ResStuck \<Rightarrow> (15,0) | _ \<Rightarrow> (16,0))"

definition diff_results :: "integer list \<Rightarrow> integer list list \<Rightarrow> (integer \<times> integer) list option" where
  "diff_results source names = do {
     c \<leftarrow> parse_crate [([],import_octets source)];
     let ge = build_genv c;
     resolved \<leftarrow> resolve_crate ge c;
     typed \<leftarrow> elaborate_crate ge resolved;
     let runtime = linked_genv typed;
     ty_map_options (\<lambda>name. do { n \<leftarrow> lookup_symbol (symbols runtime) (import_octets name);
       Some (observe (fst (run (eval_call 2048 runtime [n] []) empty_memory))) }) names }"

text \<open>The white-box interface reports expression types in source preorder,
  alongside let binders and explicit function boundaries.\<close>

type_synonym elab_row = "String.literal \<times> String.literal"

definition typed_row :: "symtab \<Rightarrow> string \<Rightarrow> ty \<Rightarrow> elab_row" where
  "typed_row tab label t = (String.implode label, String.implode (type_text tab t))"

fun elab_expr_rows :: "nat \<Rightarrow> symtab \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> expr \<Rightarrow> elab_row list"
and elab_blk_rows :: "nat \<Rightarrow> symtab \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> blk \<Rightarrow> elab_row list"
and elab_fn_rows :: "nat \<Rightarrow> symtab \<Rightarrow> genv \<Rightarrow> path_id \<Rightarrow> fn_decl \<Rightarrow> elab_row list" where
  "elab_expr_rows fuel tab ge m (Expr node ann) = (case fuel of 0 \<Rightarrow> [] | Suc k \<Rightarrow>
     (let sub = elab_expr_rows k tab ge m; block = elab_blk_rows k tab ge m;
          opt = (\<lambda>e. concat (map sub (option_list e)))
      in map (typed_row tab ''expr'') (option_list ann) @ (case node of
         ETuple es \<Rightarrow> concat (map sub es)
       | ECall f _ args \<Rightarrow> sub f @ concat (map sub args)
       | ECtor _ _ args \<Rightarrow> concat (map sub args)
       | EStruct _ _ fs \<Rightarrow> concat (map (sub \<circ> snd) fs)
       | EMethod e _ _ _ _ \<Rightarrow> sub e | EField e _ \<Rightarrow> sub e
       | EBoxNew _ e \<Rightarrow> sub e | ERcNew _ e \<Rightarrow> sub e | EIdentity _ _ e \<Rightarrow> sub e
       | EUnOp _ e \<Rightarrow> sub e | ECast e _ \<Rightarrow> sub e | EBorrow _ e \<Rightarrow> sub e
       | EBinOp _ l r \<Rightarrow> sub l @ sub r | EAssign l r \<Rightarrow> sub l @ sub r | EAssignOp _ l r \<Rightarrow> sub l @ sub r
       | EBlock b \<Rightarrow> block b | EIf c b alt \<Rightarrow> sub c @ block b @ opt alt
       | EIfLet _ e b alt \<Rightarrow> sub e @ block b @ opt alt
       | EMatch e arms \<Rightarrow> sub e @ concat (map (\<lambda>arm. case arm of Arm _ g rhs \<Rightarrow> opt g @ sub rhs) arms)
       | _ \<Rightarrow> [])))"
| "elab_blk_rows fuel tab ge m (Body ss tail) = (case fuel of 0 \<Rightarrow> [] | Suc k \<Rightarrow>
     (let sub = elab_expr_rows k tab ge m;
          opt = (\<lambda>e. concat (map sub (option_list e)));
          bindings = (\<lambda>p ann init. case (case ann of None \<Rightarrow> Option.bind init typeof_expr
                                                     | Some t \<Rightarrow> decl_type ge m t) of
            None \<Rightarrow> [] | Some t \<Rightarrow> (case pattern_types ge p t of None \<Rightarrow> [] | Some bs \<Rightarrow>
              map (\<lambda>(x,(_,u)). case x of Local n _ \<Rightarrow> typed_row tab (''let:'' @ name_text tab n) u
                      | _ \<Rightarrow> typed_row tab ''let:?'' u) bs))
      in concat (map (\<lambda>s. case s of
          SLet p ann init \<Rightarrow> bindings p ann init @ opt init
        | SExpr e _ \<Rightarrow> sub e | SReturn e \<Rightarrow> opt e
        | SLocalFn f \<Rightarrow> elab_fn_rows k tab ge m f | _ \<Rightarrow> []) ss) @ opt tail))"
| "elab_fn_rows fuel tab ge m (FnDecl attrs v sig b) = (case fuel of 0 \<Rightarrow> [] | Suc k \<Rightarrow>
     [(STR ''fn'', String.implode (name_text tab (function_name (FnDecl attrs v sig b))))] @
     elab_blk_rows k tab (enter_block ge m b) m b @ [(STR ''end'', STR '''')])"

definition elab_types :: "integer list \<Rightarrow> elab_row list option" where
  "elab_types source = do {
     c \<leftarrow> parse_crate [([],import_octets source)];
     let ge = build_genv c;
     resolved \<leftarrow> resolve_crate ge c;
     typed \<leftarrow> elaborate_crate ge resolved;
     case typed of Crate tab ms \<Rightarrow> Some (concat (map (\<lambda>md. concat (map (\<lambda>(m,i).
       case i of IFn f \<Rightarrow> elab_fn_rows (Suc (2 * size f)) tab ge m f
       | IImpl _ _ _ _ _ fs \<Rightarrow> concat (map (\<lambda>f. elab_fn_rows (Suc (2 * size f)) tab ge m f) (impl_functions fs))
       | _ \<Rightarrow> []) (module_items md))) ms)) }"

definition name_row :: "string \<Rightarrow> string \<Rightarrow> elab_row" where
  "name_row label value = (String.implode label, String.implode value)"

definition path_rows :: "symtab \<Rightarrow> string \<Rightarrow> path_ref \<Rightarrow> elab_row list" where
  "path_rows tab label p = map (name_row label \<circ> path_text tab) (option_list (resolved_path p))"

fun binding_rows :: "symtab \<Rightarrow> string \<Rightarrow> ident \<Rightarrow> elab_row list" where
  "binding_rows tab label (Local n uid) =
     [name_row label (name_text tab n @ ''#'' @ decimal_text (index_value uid))]"
| "binding_rows tab label _ = []"

primrec resolve_pat_rows :: "symtab \<Rightarrow> pat \<Rightarrow> elab_row list" where
  "resolve_pat_rows tab PWild = []"
| "resolve_pat_rows tab (PRawIdent _) = []"
| "resolve_pat_rows tab (PVar _ x) = binding_rows tab ''bind'' x"
| "resolve_pat_rows tab (PAt _ x p) = binding_rows tab ''bind'' x @ resolve_pat_rows tab p"
| "resolve_pat_rows tab (PLit _) = []"
| "resolve_pat_rows tab (PRef _ p) = resolve_pat_rows tab p"
| "resolve_pat_rows tab (PTuple ps) = concat (map (resolve_pat_rows tab) ps)"
| "resolve_pat_rows tab (PCtor p ps) = path_rows tab ''ctor_pat'' p @
     case_option [] concat (map_option (map (resolve_pat_rows tab)) ps)"
| "resolve_pat_rows tab (PAssocUnit _ _ _) = []"
| "resolve_pat_rows tab (PStruct p ps _) = path_rows tab ''ctor_pat'' p @
     concat (map snd (map (map_prod id (resolve_pat_rows tab)) ps))"
| "resolve_pat_rows tab (POr ps) = concat (map (resolve_pat_rows tab) ps)"
| "resolve_pat_rows tab (PRange _ _ _) = []"

fun resolve_ty_rows :: "symtab \<Rightarrow> ty \<Rightarrow> elab_row list" where
  "resolve_ty_rows tab (TyAdt p ts) = path_rows tab ''path'' p @ concat (map (resolve_ty_rows tab) ts)"
| "resolve_ty_rows tab (TyRef _ _ t) = resolve_ty_rows tab t"
| "resolve_ty_rows tab (TyTuple ts) = concat (map (resolve_ty_rows tab) ts)"
| "resolve_ty_rows tab (TyBox t) = resolve_ty_rows tab t"
| "resolve_ty_rows tab (TyRc t) = resolve_ty_rows tab t"
| "resolve_ty_rows tab (TyContainer _ _ t) = resolve_ty_rows tab t"
| "resolve_ty_rows tab _ = []"

definition indexed_rows :: "(nat \<Rightarrow> 'a \<Rightarrow> elab_row list) \<Rightarrow> 'a list \<Rightarrow> elab_row list" where
  "indexed_rows f xs = concat (map (\<lambda>(i,x). f i x) (zip [0..<length xs] xs))"

definition row_site :: "string \<Rightarrow> nat \<Rightarrow> string" where
  "row_site base n = base @ ''.'' @ decimal_text n"

definition block_binding :: "symtab \<Rightarrow> string \<Rightarrow> sym_id \<Rightarrow> string" where
  "block_binding tab site n = name_text tab n @ ''#'' @ site"

fun resolve_ident_rows :: "genv \<Rightarrow> string list \<Rightarrow> ident \<Rightarrow> elab_row list" where
  "resolve_ident_rows ge frames (Global n p) =
     (if is_block_path ge p then
       (let depth = index_value (p ! 1) in
        if depth < length frames then [name_row ''local_fn_ref'' (block_binding (symbols ge) (frames ! depth) n)]
        else [name_row ''invalid_block_ref'' (name_text (symbols ge) n)])
      else [name_row ''global'' (path_text (symbols ge) p)])"
| "resolve_ident_rows ge frames x = binding_rows (symbols ge) ''local'' x"

record resolve_traversal =
  resolve_expr_at :: "genv \<Rightarrow> string list \<Rightarrow> string \<Rightarrow> expr \<Rightarrow> elab_row list"
  resolve_blk_at :: "genv \<Rightarrow> string list \<Rightarrow> string \<Rightarrow> blk \<Rightarrow> elab_row list"

fun resolve_fn_rows :: "resolve_traversal \<Rightarrow> genv \<Rightarrow> string list \<Rightarrow> string \<Rightarrow> fn_decl \<Rightarrow> elab_row list" where
  "resolve_fn_rows prev ge frames site (FnDecl _ _ (FnSig _ _ args ret _) b) =
     (let tab = symbols ge; typ = resolve_ty_rows tab
      in concat (map (\<lambda>(p,t). resolve_pat_rows tab p @ typ t) args) @
        concat (map typ (option_list ret)) @ resolve_blk_at prev ge frames site b)"

fun resolve_expr_rows :: "resolve_traversal \<Rightarrow> genv \<Rightarrow> string list \<Rightarrow> string \<Rightarrow> expr \<Rightarrow> elab_row list" where
  "resolve_expr_rows prev ge frames site (Expr node ann) = (let tab = symbols ge; sub = resolve_expr_at prev ge frames \<circ> row_site site;
          block = resolve_blk_at prev ge frames \<circ> row_site site;
          opt = (\<lambda>i e. concat (map (sub i) (option_list e)));
          pat = resolve_pat_rows tab; typ = resolve_ty_rows tab
      in case node of EVar x \<Rightarrow> resolve_ident_rows ge frames x
       | EPath p ts \<Rightarrow> path_rows tab ''path'' p @ concat (map typ ts)
       | ECtor p ts es \<Rightarrow> path_rows tab ''path'' p @ concat (map typ ts) @ indexed_rows sub es
       | EStruct p ts fs \<Rightarrow> path_rows tab ''path'' p @ concat (map typ ts) @ indexed_rows sub (map snd fs)
       | ETuple es \<Rightarrow> indexed_rows sub es
       | ECall f ts es \<Rightarrow> sub 0 f @ concat (map typ ts) @ indexed_rows (\<lambda>i. sub (Suc i)) es
       | EMethod e _ ts es _ \<Rightarrow> sub 0 e @ concat (map typ ts) @ indexed_rows (\<lambda>i. sub (Suc i)) es
       | EField e _ \<Rightarrow> sub 0 e | EUnOp _ e \<Rightarrow> sub 0 e | EBorrow _ e \<Rightarrow> sub 0 e
       | EBinOp _ l r \<Rightarrow> sub 0 l @ sub 1 r | EAssign l r \<Rightarrow> sub 0 l @ sub 1 r
       | EAssignOp _ l r \<Rightarrow> sub 0 l @ sub 1 r | ECast e t \<Rightarrow> sub 0 e @ typ t
       | EIdentity _ ts e \<Rightarrow> concat (map typ ts) @ sub 0 e
       | EBoxNew _ e \<Rightarrow> sub 0 e | ERcNew _ e \<Rightarrow> sub 0 e
       | EBlock b \<Rightarrow> block 0 b | EIf c b alt \<Rightarrow> sub 0 c @ block 1 b @ opt 2 alt
       | EIfLet p e b alt \<Rightarrow> pat p @ sub 0 e @ block 1 b @ opt 2 alt
       | EMatch e arms \<Rightarrow> sub 0 e @ indexed_rows (\<lambda>i arm. case arm of Arm p g rhs \<Rightarrow>
            pat p @ opt (2*i + 1) g @ sub (2*i + 2) rhs) arms
       | _ \<Rightarrow> [])"

fun resolve_blk_rows :: "resolve_traversal \<Rightarrow> genv \<Rightarrow> string list \<Rightarrow> string \<Rightarrow> blk \<Rightarrow> elab_row list" where
  "resolve_blk_rows prev ge frames site (Body ss tail) = (let tab = symbols ge;
          frames' = (if list_ex (\<lambda>s. case s of SLocalFn _ \<Rightarrow> True | _ \<Rightarrow> False) ss then site # frames else frames);
          sub = resolve_expr_at prev ge frames' \<circ> row_site site;
          opt = (\<lambda>i e. concat (map (sub i) (option_list e)))
      in indexed_rows (\<lambda>i s. case s of
          SLet p t e \<Rightarrow> resolve_pat_rows tab p @ concat (map (resolve_ty_rows tab) (option_list t)) @ opt i e
        | SExpr e _ \<Rightarrow> sub i e | SReturn e \<Rightarrow> opt i e
        | SLocalFn f \<Rightarrow> name_row ''local_fn'' (block_binding tab site (function_name f)) #
            resolve_fn_rows prev ge frames' (row_site site i) f
        | _ \<Rightarrow> []) ss @ opt (length ss) tail)"

primrec resolve_traversal_fuel :: "nat \<Rightarrow> resolve_traversal" where
  "resolve_traversal_fuel 0 = \<lparr>resolve_expr_at = (\<lambda>_ _ _ _. []), resolve_blk_at = (\<lambda>_ _ _ _. [])\<rparr>"
| "resolve_traversal_fuel (Suc k) = (let prev = resolve_traversal_fuel k in
     \<lparr>resolve_expr_at = resolve_expr_rows prev, resolve_blk_at = resolve_blk_rows prev\<rparr>)"

fun resolve_item_rows :: "genv \<Rightarrow> string \<Rightarrow> (path_id \<times> item) \<Rightarrow> elab_row list" where
  "resolve_item_rows ge site (m,IFn f) = resolve_fn_rows (resolve_traversal_fuel (Suc (2 * size f))) ge [] site f"
| "resolve_item_rows ge site (m,IConst _ _ t e) =
     resolve_ty_rows (symbols ge) t @ resolve_expr_at (resolve_traversal_fuel (Suc (2 * size e))) ge [] site e"
| "resolve_item_rows ge site (m,IAlias _ _ _ _ t) = resolve_ty_rows (symbols ge) t"
| "resolve_item_rows ge site (m,IStruct _ _ _ _ _ fs) =
     concat (map (resolve_ty_rows (symbols ge)) (field_types fs))"
| "resolve_item_rows ge site (m,IEnum _ _ _ _ _ vs) =
     concat (map (concat \<circ> map (resolve_ty_rows (symbols ge)) \<circ> field_types \<circ> snd) vs)"
| "resolve_item_rows ge site (m,IImpl _ _ _ t _ fs) = resolve_ty_rows (symbols ge) t @
     indexed_rows (\<lambda>i f. resolve_fn_rows (resolve_traversal_fuel (Suc (2 * size f))) ge [] (row_site site i) f) (impl_functions fs)"
| "resolve_item_rows ge site _ = []"

definition resolve_dump :: "integer list \<Rightarrow> elab_row list option" where
  "resolve_dump source = do {
     c \<leftarrow> parse_crate [([],import_octets source)];
     let ge = build_genv c;
     resolved \<leftarrow> resolve_crate ge c;
     case resolved of Crate tab ms \<Rightarrow> Some
       (indexed_rows (resolve_item_rows ge \<circ> decimal_text) (concat (map module_items ms))) }"

export_code diff_results elab_types resolve_dump in SML module_name RustLight file_prefix rustlight_eval

end
