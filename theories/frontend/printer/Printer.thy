theory Printer
  imports Expr_Precedence
begin

fun text_join :: "string \<Rightarrow> string list \<Rightarrow> string" where
  "text_join sep [] = []"
| "text_join sep (s # ss) = (if ss = [] then s else s @ sep @ text_join sep ss)"

definition comma_join :: "string list \<Rightarrow> string" where
  "comma_join = text_join '', ''"

definition enclosure :: "string \<Rightarrow> string \<Rightarrow> string \<Rightarrow> string" where
  "enclosure left right text = left @ text @ right"

definition parens :: "string \<Rightarrow> string" where "parens = enclosure ''('' '')''"

fun tuple_text :: "string list \<Rightarrow> string" where
  "tuple_text [s] = parens (s @ '','')"
| "tuple_text ss = parens (comma_join ss)"

definition braces :: "string \<Rightarrow> string" where
  "braces s = (if s = [] then ''{}'' else ''{ '' @ s @ '' }'')"

definition newline :: string where "newline = [CHR 0x0A]"

definition name_text :: "symtab \<Rightarrow> sym_id \<Rightarrow> string" where
  "name_text tab n = source_chars (case_option [] id (spelling tab n))"

definition path_text :: "symtab \<Rightarrow> path_id \<Rightarrow> string" where
  "path_text tab p = text_join ''::'' (map (name_text tab) p)"

definition optional_text :: "string \<Rightarrow> ('a \<Rightarrow> string) \<Rightarrow> 'a option \<Rightarrow> string" where
  "optional_text prefix f x = case_option [] (\<lambda>y. prefix @ f y) x"

function decimal_text :: "nat \<Rightarrow> string" where
  "decimal_text n = (let digit = ''0123456789'' ! (n mod 10)
     in if n < 10 then [digit] else decimal_text (n div 10) @ [digit])"
  by pat_completeness auto
termination by (relation "measure id") auto

definition integer_text :: "int \<Rightarrow> string" where
  "integer_text i = (if i < 0 then ''-'' else []) @ decimal_text (nat (abs i))"

definition integer_type_text :: "int_ty \<Rightarrow> string" where
  "integer_type_text t = (case find (\<lambda>(s,u). u = t) int_types of
      Some (s,_) \<Rightarrow> s | None \<Rightarrow> [])"

fun vis_text :: "vis \<Rightarrow> string" where
  "vis_text Priv = []" | "vis_text Pub = ''pub ''" | "vis_text PubCrate = ''pub(crate) ''"

fun mut_text :: "mut \<Rightarrow> string" where "mut_text Shared = []" | "mut_text Mut = ''mut ''"

fun lifetime_text :: "symtab \<Rightarrow> lt \<Rightarrow> string" where
  "lifetime_text tab LtStatic = CHR 0x27 # ''static''"
| "lifetime_text tab LtAnon = [CHR 0x27, CHR ''_'']"
| "lifetime_text tab (LtNamed n) = CHR 0x27 # name_text tab n"

fun ident_text :: "symtab \<Rightarrow> ident \<Rightarrow> string" where
  "ident_text tab (Raw s) = name_text tab s"
| "ident_text tab (Local s _) = name_text tab s"
| "ident_text tab (Global s target) = name_text tab s"
| "ident_text tab (Gen n) = ''__rustlight_gen_'' @ decimal_text (index_value n)"

definition angles :: "string list \<Rightarrow> string" where
  "angles xs = (if xs = [] then [] else enclosure ''<'' ''>'' (comma_join xs))"

primrec type_text :: "symtab \<Rightarrow> ty \<Rightarrow> string" where
  "type_text tab TyUnit = ''()''"
| "type_text tab TyBool = ''bool''"
| "type_text tab (TyInt t) = integer_type_text t"
| "type_text tab TyBigInt = ''BigInt''"
| "type_text tab TyStr = ''str''"
| "type_text tab TyNever = ''!''"
| "type_text tab (TyTuple ts) = tuple_text (map (type_text tab) ts)"
| "type_text tab (TyRef l m t) = ''&'' @
     case_option [] (\<lambda>l. lifetime_text tab l @ '' '') l @ mut_text m @ type_text tab t"
| "type_text tab (TyBox t) = ''::std::boxed::Box'' @ angles [type_text tab t]"
| "type_text tab (TyRc t) = ''::std::rc::Rc'' @ angles [type_text tab t]"
| "type_text tab (TyDynFn args ret) = ''dyn Fn'' @ parens (comma_join (map (type_text tab) args)) @ '' -> '' @ type_text tab ret"
| "type_text tab (TyPhantom t) = ''::std::marker::PhantomData'' @ angles [type_text tab t]"
| "type_text tab (TyContainer p k t) = path_text tab p @ angles [type_text tab t]"
| "type_text tab (TyAdt p ts) = path_text tab (written_path p) @ angles (map (type_text tab) ts)"
| "type_text tab (TySlice t) = enclosure ''['' '']'' (type_text tab t)"
| "type_text tab (TyArray t n) = enclosure ''['' '']'' (type_text tab t @ ''; '' @ decimal_text n)"
| "type_text tab (TyVar v) = name_text tab v"
| "type_text tab TySelf = ''Self''"
| "type_text tab TyInfer = ''_''"

definition escaped_char :: "bool \<Rightarrow> char \<Rightarrow> char \<Rightarrow> string" where
  "escaped_char bytes quote c =
    (let esc = CHR 0x5C; n = of_char c; hex = ''0123456789abcdef''
     in if c = quote \<or> c = esc then [esc,c]
        else if n = 10 then [esc, CHR ''n''] else if n = 13 then [esc, CHR ''r'']
        else if n = 9 then [esc, CHR ''t''] else if n = 0 then [esc, CHR ''0'']
        else if n < 32 \<or> n = 127 \<or> (bytes \<and> n \<ge> 128)
           then [esc, CHR ''x'', hex ! (n div 16), hex ! (n mod 16)]
        else [c])"

definition quoted_bytes :: "bool \<Rightarrow> char \<Rightarrow> byte list \<Rightarrow> string" where
  "quoted_bytes bytes q bs = q # concat (map (escaped_char bytes q) (source_chars bs)) @ [q]"

text \<open>These UTF-8 sequences need an escape in a Rust string literal
  under the default text_direction_codepoint_in_literal lint. The first
  byte is E2 in every case.\<close>
definition text_direction_escapes :: "((char \<times> char) \<times> string) list" where
  "text_direction_escapes =
    [((CHR 0x80, CHR 0xAA), ''202a''), ((CHR 0x80, CHR 0xAB), ''202b''),
     ((CHR 0x80, CHR 0xAC), ''202c''), ((CHR 0x80, CHR 0xAD), ''202d''),
     ((CHR 0x80, CHR 0xAE), ''202e''), ((CHR 0x81, CHR 0xA6), ''2066''),
     ((CHR 0x81, CHR 0xA7), ''2067''), ((CHR 0x81, CHR 0xA8), ''2068''),
     ((CHR 0x81, CHR 0xA9), ''2069'')]"

fun escaped_string_content :: "string \<Rightarrow> string" where
  "escaped_string_content (a # b # c # rest) =
    (case (if a = CHR 0xE2 then map_of text_direction_escapes (b,c) else None) of
       Some digits \<Rightarrow> CHR 0x5C # ''u{'' @ digits @ ''}'' @ escaped_string_content rest
     | None \<Rightarrow> escaped_char False (CHR 0x22) a @ escaped_string_content (b # c # rest))"
| "escaped_string_content s = concat (map (escaped_char False (CHR 0x22)) s)"

definition quoted_string :: "byte list \<Rightarrow> string" where
  "quoted_string bs = CHR 0x22 # escaped_string_content (source_chars bs) @ [CHR 0x22]"

fun literal_text :: "lit \<Rightarrow> string" where
  "literal_text LUnit = ''()''"
| "literal_text (LBool b) = (if b then ''true'' else ''false'')"
| "literal_text (LInt n t) = integer_text n @ optional_text [] integer_type_text t"
| "literal_text (LChar n) =
    (if n < 128 then quoted_bytes False (CHR 0x27) [byte_of_char (char_of n)]
     else [CHR 0x27, CHR 0x5C] @ ''u{'' @
       (let hex = ''0123456789abcdef'' in
          dropWhile ((=) (CHR ''0'')) (map (\<lambda>i. hex ! (n div (16 ^ i) mod 16)) [5,4,3,2,1,0]))
       @ [CHR ''}'', CHR 0x27])"
| "literal_text (LByte b) = CHR ''b'' # quoted_bytes True (CHR 0x27) [b]"
| "literal_text (LStr bs) = quoted_string bs"
| "literal_text (LByteStr bs) = CHR ''b'' # quoted_bytes True (CHR 0x22) bs"

definition turbofish :: "symtab \<Rightarrow> ty list \<Rightarrow> string" where
  "turbofish tab ts = (if ts = [] then [] else ''::'' @ angles (map (type_text tab) ts))"

definition assoc_path_text :: "symtab \<Rightarrow> path_ref \<Rightarrow> ty list \<Rightarrow> sym_id \<Rightarrow> string" where
  "assoc_path_text tab p ts n = path_text tab (written_path p) @ turbofish tab ts @ ''::'' @ name_text tab n"

primrec pattern_text_in :: "symtab \<Rightarrow> bool \<Rightarrow> pat \<Rightarrow> string" where
  "pattern_text_in tab nested PWild = ''_''"
| "pattern_text_in tab nested (PRawIdent n) = name_text tab n"
| "pattern_text_in tab nested (PVar m x) = mut_text m @ ident_text tab x"
| "pattern_text_in tab nested (PAt m x p) = mut_text m @ ident_text tab x @ '' @ '' @ parens (pattern_text_in tab False p)"
| "pattern_text_in tab nested (PLit l) = literal_text l"
| "pattern_text_in tab nested (PRef m p) = ''&'' @ mut_text m @ parens (pattern_text_in tab False p)"
| "pattern_text_in tab nested (PTuple ps) = tuple_text (map (pattern_text_in tab False) ps)"
| "pattern_text_in tab nested (PAssocUnit p ts n) = assoc_path_text tab p ts n"
| "pattern_text_in tab nested (PCtor p ps) = path_text tab (written_path p) @
      case_option [] (parens \<circ> comma_join) (map_option (map (pattern_text_in tab False)) ps)"
| "pattern_text_in tab nested (PStruct p fs rest) = path_text tab (written_path p) @ '' '' @ braces
      (comma_join (map (\<lambda>(n,s). name_text tab n @ '': '' @ s)
         (map (map_prod id (pattern_text_in tab False)) fs) @ (if rest then [''..''] else [])))"
| "pattern_text_in tab nested (POr ps) = (let alternatives = text_join '' | '' (map (pattern_text_in tab True) ps)
      in if nested then parens alternatives else alternatives)"
| "pattern_text_in tab nested (PRange lo kind hi) = optional_text [] literal_text lo @
    (case kind of HalfOpen \<Rightarrow> ''..'' | Closed \<Rightarrow> ''..='') @ optional_text [] literal_text hi"

definition pattern_text :: "symtab \<Rightarrow> pat \<Rightarrow> string" where
  "pattern_text tab p = pattern_text_in tab False p"

fun derive_text :: "derive \<Rightarrow> string" where
  "derive_text DClone = ''Clone''" | "derive_text DCopy = ''Copy''"
| "derive_text DPartialEq = ''PartialEq''" | "derive_text DEq = ''Eq''" | "derive_text DDebug = ''Debug''"
| "derive_text DPartialOrd = ''PartialOrd''" | "derive_text DOrd = ''Ord''"

fun lint_path_text :: "lint_path \<Rightarrow> string" where
  "lint_path_text (LintPath ps) = text_join ''::'' ps"

fun lint_text :: "lint_settings \<Rightarrow> string" where
  "lint_text (LintSettings ps reason) = ''allow'' @ parens
    (comma_join (map lint_path_text ps @ case_option [] (\<lambda>s.
       [''reason = '' @ quoted_string s]) reason))"

fun attr_text :: "attr \<Rightarrow> string" where
  "attr_text Inline = ''#[inline]'' @ newline"
| "attr_text ReprTransparent = ''#[repr(transparent)]'' @ newline"
| "attr_text CfgTest = ''#[cfg(test)]'' @ newline"
| "attr_text TestAttr = ''#[test]'' @ newline"
| "attr_text (Derive ds) = ''#[derive'' @ parens (comma_join (map derive_text ds)) @ '']'' @ newline"
| "attr_text (Allow spec) = ''#['' @ lint_text spec @ '']'' @ newline"

fun bound_text :: "symtab \<Rightarrow> bound \<Rightarrow> string" where
  "bound_text tab (BTrait p ts) = path_text tab p @ angles (map (type_text tab) ts)"
| "bound_text tab (BLifetime l) = lifetime_text tab l"

definition bounds_text :: "symtab \<Rightarrow> bound list \<Rightarrow> string" where
  "bounds_text tab bs = text_join '' + '' (map (bound_text tab) bs)"

fun gparam_text :: "symtab \<Rightarrow> gparam \<Rightarrow> string" where
  "gparam_text tab (GPType n bs) = name_text tab n @ (if bs = [] then [] else '': '' @ bounds_text tab bs)"
| "gparam_text tab (GPLifetime l) = lifetime_text tab l"

fun predicate_text :: "symtab \<Rightarrow> wpred \<Rightarrow> string" where
  "predicate_text tab (WType t bs) = type_text tab t @ '': '' @ bounds_text tab bs"
| "predicate_text tab (WLifetime l ls) = lifetime_text tab l @ '': '' @ text_join '' + '' (map (lifetime_text tab) ls)"

definition where_text :: "symtab \<Rightarrow> wpred list \<Rightarrow> string" where
  "where_text tab ws = (if ws = [] then [] else '' where '' @ comma_join (map (predicate_text tab) ws))"

fun signature_text :: "symtab \<Rightarrow> fn_sig \<Rightarrow> string" where
  "signature_text tab (FnSig n gs args ret ws) = ''fn '' @ name_text tab n @ angles (map (gparam_text tab) gs) @
    parens (comma_join (map (\<lambda>(p,t). pattern_text_in tab True p @ '': '' @ type_text tab t) args)) @
    optional_text '' -> '' (type_text tab) ret @ where_text tab ws"

fun member_text :: "symtab \<Rightarrow> member \<Rightarrow> string" where
  "member_text tab (NamedField n) = name_text tab n"
| "member_text tab (TupleIdx n) = decimal_text (index_value n)"

fun unary_text :: "uop \<Rightarrow> string" where
  "unary_text OpNeg = ''-''" | "unary_text OpNot = ''!''" | "unary_text OpDeref = ''*''"

definition parenthesize :: "nat \<Rightarrow> nat \<Rightarrow> string \<Rightarrow> string" where
  "parenthesize context_prec prec s = (if context_prec > prec then parens s else s)"

definition else_text :: "expr option \<Rightarrow> string option \<Rightarrow> string" where
  "else_text alt printed = (case printed of None \<Rightarrow> []
    | Some s \<Rightarrow> '' else '' @
        (case alt of Some (Expr (EIf _ _ _) _) \<Rightarrow> s
         | Some (Expr (EIfLet _ _ _ _) _) \<Rightarrow> s
         | Some (Expr (EIfLetChain _ _ _) _) \<Rightarrow> s
         | Some (Expr (EBlock _) _) \<Rightarrow> s | _ \<Rightarrow> braces s))"

definition if_clause_text :: "symtab \<Rightarrow> pat option \<times> string \<Rightarrow> string" where
  "if_clause_text tab clause = (case clause of (p,s) \<Rightarrow>
     case_option [] (\<lambda>p. ''let '' @ pattern_text tab p @ '' = '') p @ parens s)"

text \<open>A cast at the right edge of the left operand can make Rust read
  a following less-than or left-shift token as generic arguments.\<close>
fun ends_in_cast :: "expr \<Rightarrow> bool" where
  "ends_in_cast (Expr (ECast _ _) _) = True"
| "ends_in_cast (Expr (EBinOp _ _ r) _) = ends_in_cast r"
| "ends_in_cast _ = False"

primrec macro_tree_text :: "lexeme \<Rightarrow> string" where
  "macro_tree_text (Atom k s) = s @ '' ''"
| "macro_tree_text (Group d ts) =
    (case d of Round \<Rightarrow> ''( '' | Curly \<Rightarrow> ''{ '' | Square \<Rightarrow> ''[ '') @
      concat (map macro_tree_text ts) @ lx_close d @ '' ''"

fun macro_item_text :: "macro_item \<Rightarrow> string" where
  "macro_item_text (MacroRules name lhs rhs) =
     ''macro_rules ! '' @ name @ '' { '' @ macro_tree_text (Group Round lhs) @
        ''=> '' @ macro_tree_text (Group Curly rhs) @ ''}''"
| "macro_item_text (MacroInvocation name args) = name @ '' ! '' @ macro_tree_text (Group Round args) @ '';''"

primrec expression_text :: "symtab \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> string"
and expression_kind_text :: "symtab \<Rightarrow> nat \<Rightarrow> ekind \<Rightarrow> string"
and arm_text :: "symtab \<Rightarrow> arm \<Rightarrow> string"
and block_text :: "symtab \<Rightarrow> blk \<Rightarrow> string"
and statement_text :: "symtab \<Rightarrow> stmt \<Rightarrow> string"
and function_text :: "symtab \<Rightarrow> fn_decl \<Rightarrow> string" where
  "expression_text tab context_prec (Expr k annotation) = expression_kind_text tab context_prec k"
| "expression_kind_text tab context_prec (ELit l) = literal_text l"
| "expression_kind_text tab context_prec (EVar x) = ident_text tab x"
| "expression_kind_text tab context_prec (EPath p ts) = path_text tab (written_path p) @ turbofish tab ts"
| "expression_kind_text tab context_prec (EAssocPath p ts n) = assoc_path_text tab p ts n"
| "expression_kind_text tab context_prec (ETuple es) = tuple_text (map (expression_text tab 0) es)"
| "expression_kind_text tab context_prec (EArray es) = enclosure ''['' '']'' (comma_join (map (expression_text tab 0) es))"
| "expression_kind_text tab context_prec (ECtor p ts es) = path_text tab (written_path p) @ turbofish tab ts @
    (if es = [] then [] else parens (comma_join (map (expression_text tab 0) es)))"
| "expression_kind_text tab context_prec (EStruct p ts fs) = parenthesize context_prec 0 (path_text tab (written_path p) @ turbofish tab ts @
    '' '' @ braces (comma_join (map (\<lambda>(n,s). name_text tab n @ '': '' @ s)
       (map (map_prod id (expression_text tab 0)) fs))))"
| "expression_kind_text tab context_prec (EField e f) = parenthesize context_prec postfix_precedence
    (expression_text tab postfix_precedence e @ ''.'' @ member_text tab f)"
| "expression_kind_text tab context_prec (EIndex a i) = parenthesize context_prec postfix_precedence
    (expression_text tab postfix_precedence a @ enclosure ''['' '']'' (expression_text tab 0 i))"
| "expression_kind_text tab context_prec (EUnOp op e) = parenthesize context_prec unary_precedence
    (unary_text op @ expression_text tab unary_precedence e)"
| "expression_kind_text tab context_prec (EBinOp op l r) =
    (let (token, p) = write_operator op;
         protect_cast = ((op = OpLt \<or> op = OpShl) \<and> ends_in_cast l);
         lhs = expression_text tab (if protect_cast then Suc cast_precedence
                                    else if p = 4 then Suc p else p) l
     in parenthesize context_prec p (lhs @ '' '' @ token @ '' '' @ expression_text tab (Suc p) r))"
| "expression_kind_text tab context_prec (ECast e t) = parenthesize context_prec cast_precedence
    (expression_text tab cast_precedence e @ '' as '' @ type_text tab t)"
| "expression_kind_text tab context_prec (EBorrow m e) = parenthesize context_prec unary_precedence
    (''&'' @ mut_text m @ expression_text tab (Suc unary_precedence) e)"
| "expression_kind_text tab context_prec (ECall e ts args) = parenthesize context_prec postfix_precedence
    ((case e of Expr (EField _ (NamedField _)) _ \<Rightarrow> parens (expression_text tab 0 e)
       | _ \<Rightarrow> expression_text tab postfix_precedence e) @ turbofish tab ts @
      parens (comma_join (map (expression_text tab 0) args)))"
| "expression_kind_text tab context_prec (EMethod e s ts args target) = parenthesize context_prec postfix_precedence
    (expression_text tab postfix_precedence e @ ''.'' @ name_text tab s @ turbofish tab ts @
       parens (comma_join (map (expression_text tab 0) args)))"
| "expression_kind_text tab context_prec (ETraitCall tr t s ts args) = parenthesize context_prec postfix_precedence
    (enclosure ''<'' ''>'' (type_text tab t @ '' as '' @ path_text tab tr) @ ''::'' @
       name_text tab s @ turbofish tab ts @ parens (comma_join (map (expression_text tab 0) args)))"
| "expression_kind_text tab context_prec (EIdentity p ts e) = parenthesize context_prec postfix_precedence
    (path_text tab p @ turbofish tab ts @ parens (expression_text tab 0 e))"
| "expression_kind_text tab context_prec (EBoxNew p e) =
    case_option ''::std::boxed::Box::new'' (path_text tab) p @ parens (expression_text tab 0 e)"
| "expression_kind_text tab context_prec (ERcNew p e) =
    case_option ''::std::rc::Rc::new'' (path_text tab) p @ parens (expression_text tab 0 e)"
| "expression_kind_text tab context_prec (EPanic msg) = ''panic!'' @
    parens (optional_text [] (source_chars \<circ> macro_literal_spelling) msg)"
| "expression_kind_text tab context_prec (EClosure moved args ret body) = parenthesize context_prec 0
    ((if moved then ''move '' else []) @ ''|'' @ comma_join
      (map (\<lambda>(p,t). pattern_text_in tab True p @ optional_text '': '' (type_text tab) t) args) @ ''|'' @
      optional_text '' -> '' (type_text tab) ret @ '' '' @ expression_text tab 0 body)"
| "expression_kind_text tab context_prec (EBlock b) = parenthesize context_prec 0 (block_text tab b)"
| "expression_kind_text tab context_prec (EIf c yes alt) = parenthesize context_prec 0
    (''if '' @ parens (expression_text tab 0 c) @ '' '' @ block_text tab yes @
      else_text alt (map_option (expression_text tab 0) alt))"
| "expression_kind_text tab context_prec (EIfLet p e yes alt) = parenthesize context_prec 0
    (''if let '' @ pattern_text tab p @ '' = '' @ parens (expression_text tab 0 e) @ '' '' @ block_text tab yes @
      else_text alt (map_option (expression_text tab 0) alt))"
| "expression_kind_text tab context_prec (EIfLetChain cs yes alt) = parenthesize context_prec 0
    (''if '' @ text_join '' && '' (map (if_clause_text tab) (map (map_prod id (expression_text tab 0)) cs)) @
      '' '' @ block_text tab yes @ else_text alt (map_option (expression_text tab 0) alt))"
| "expression_kind_text tab context_prec (EMatch e arms) = parenthesize context_prec 0
    (''match '' @ parens (expression_text tab 0 e) @ '' '' @ braces (comma_join (map (arm_text tab) arms)))"
| "expression_kind_text tab context_prec (ELoop b) = parenthesize context_prec 0 (''loop '' @ block_text tab b)"
| "expression_kind_text tab context_prec (EWhile c b) = parenthesize context_prec 0
    (''while '' @ parens (expression_text tab 0 c) @ '' '' @ block_text tab b)"
| "expression_kind_text tab context_prec (EAssign l r) = parenthesize context_prec 1
    (expression_text tab 2 l @ '' = '' @ expression_text tab 1 r)"
| "expression_kind_text tab context_prec (EAssignOp op l r) = parenthesize context_prec 1
    (expression_text tab 2 l @ '' '' @ fst (write_operator op) @ ''= '' @ expression_text tab 1 r)"
| "arm_text tab (Arm p g body) = pattern_text tab p @ case_option [] (append '' if '') (map_option (expression_text tab 0) g) @
    '' => '' @ expression_text tab 0 body"
| "block_text tab (Body ss tail) = braces (text_join '' '' (map (statement_text tab) ss @
     case_option [] (\<lambda>x. [x]) (map_option (expression_text tab 0) tail)))"
| "statement_text tab (SLet p t init) = ''let '' @ pattern_text_in tab True p @
    optional_text '': '' (type_text tab) t @ case_option [] (append '' = '') (map_option (expression_text tab 0) init) @ '';''"
| "statement_text tab (SExpr e semi) = expression_text tab 0 e @ (if semi then '';'' else [])"
| "statement_text tab (SReturn e) = ''return'' @ case_option [] (append '' '') (map_option (expression_text tab 0) e) @ '';''"
| "statement_text tab SBreak = ''break;''"
| "statement_text tab SContinue = ''continue;''"
| "statement_text tab (SMacro m) = macro_item_text m"
| "statement_text tab (SLocalFn f) = function_text tab f"
| "function_text tab (FnDecl attrs v sig b) =
    concat (map attr_text attrs) @ vis_text v @ signature_text tab sig @ '' '' @ block_text tab b"

fun fields_text :: "symtab \<Rightarrow> fields \<Rightarrow> string" where
  "fields_text tab FUnit = []"
| "fields_text tab (FTuple fs) = parens (comma_join (map (\<lambda>(v,t). vis_text v @ type_text tab t) fs))"
| "fields_text tab (FNamed fs) = '' '' @ braces
    (comma_join (map (\<lambda>(v,n,t). vis_text v @ name_text tab n @ '': '' @ type_text tab t) fs))"

primrec use_text :: "symtab \<Rightarrow> use_tree \<Rightarrow> string" where
  "use_text tab (UName n) = name_text tab n"
| "use_text tab (URename n alias) = name_text tab n @ '' as '' @ name_text tab alias"
| "use_text tab UGlob = ''*''"
| "use_text tab (UPath n next) = name_text tab n @ ''::'' @ use_text tab next"
| "use_text tab (UGroup xs) = braces (comma_join (map (use_text tab) xs))"

primrec item_text :: "symtab \<Rightarrow> item \<Rightarrow> string" where
  "item_text tab (IFn f) = function_text tab f"
| "item_text tab (IStruct attrs v n gs ws fields) = concat (map attr_text attrs) @ vis_text v @
       ''struct '' @ name_text tab n @ angles (map (gparam_text tab) gs) @
       (case fields of FNamed _ \<Rightarrow> where_text tab ws @ fields_text tab fields
        | _ \<Rightarrow> fields_text tab fields @ where_text tab ws @ '';'')"
| "item_text tab (IEnum attrs v n gs ws variants) = concat (map attr_text attrs) @ vis_text v @
    ''enum '' @ name_text tab n @ angles (map (gparam_text tab) gs) @ where_text tab ws @ '' '' @
    braces (comma_join (map (\<lambda>(n,fs). name_text tab n @ fields_text tab fs) variants))"
| "item_text tab (ITrait attrs v tr gs bounds ws sigs) = concat (map attr_text attrs) @ vis_text v @
    ''trait '' @ path_text tab tr @ angles (map (gparam_text tab) gs) @
    (if bounds = [] then [] else '': '' @ bounds_text tab bounds) @ where_text tab ws @ '' '' @
    braces (text_join '' '' (map (\<lambda>s. signature_text tab s @ '';'') sigs))"
| "item_text tab (IImpl attrs gs tr t ws fns) = concat (map attr_text attrs) @
    ''impl'' @ angles (map (gparam_text tab) gs) @ '' '' @
    case_option [] (\<lambda>p. type_text tab p @ '' for '') tr @ type_text tab t @ where_text tab ws @
    '' '' @ braces (text_join newline (map (item_text tab) fns))"
| "item_text tab (IAlias v n gs ws t) = vis_text v @ ''type '' @ name_text tab n @
    angles (map (gparam_text tab) gs) @ where_text tab ws @ '' = '' @ type_text tab t @ '';''
"
| "item_text tab (IConst v n t e) = vis_text v @ ''const '' @ name_text tab n @ '': '' @ type_text tab t @
    '' = '' @ expression_text tab 0 e @ '';''"
| "item_text tab (IMacro m) = macro_item_text m"
| "item_text tab (IUse v tree) = vis_text v @ ''use '' @ use_text tab tree @ '';''"
| "item_text tab (IMod v n xs) = vis_text v @ ''mod '' @ name_text tab n @
    case_option '';'' (\<lambda>items. '' '' @ braces (text_join newline items)) (map_option (map (item_text tab)) xs)"
| "item_text tab (IAttributed attrs i) = concat (map attr_text attrs) @ item_text tab i"
| "item_text tab (IModuleLints lints xs) =
    text_join (newline @ newline) (map (\<lambda>spec. ''#!['' @ lint_text spec @ '']'') lints @ map (item_text tab) xs)"

fun print_module :: "symtab \<Rightarrow> module \<Rightarrow> byte list" where
  "print_module tab (Module p xs) = source_bytes (text_join (newline @ newline) (map (item_text tab) xs) @ newline)"

fun print_crate :: "crate \<Rightarrow> (path_id \<times> byte list) list" where
  "print_crate (Crate tab modules) =
    map (\<lambda>m. case m of Module p _ \<Rightarrow> (p, print_module tab m)) modules"

end
