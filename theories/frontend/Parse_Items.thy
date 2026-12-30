theory Parse_Items
  imports Parse_Expr
begin

definition read_vis :: "vis reader" where
  "read_vis ts = (if ty_starts (token_name ''pub'') ts then
    (case tl ts of [] \<Rightarrow> Some (Pub, [])
     | head # rest \<Rightarrow>
       (if head = Group Round [token_name ''crate''] then Some (PubCrate, rest)
        else Some (Pub, head # rest)))
    else Some (Priv, ts))"

definition read_derive :: "lexeme list \<Rightarrow> derive option" where
  "read_derive ts = (case ts of [Atom NameTok s] \<Rightarrow>
     map_of [(''Clone'', DClone), (''Copy'', DCopy), (''PartialEq'', DPartialEq),
             (''Eq'', DEq), (''Debug'', DDebug), (''PartialOrd'', DPartialOrd), (''Ord'', DOrd)] s | _ \<Rightarrow> None)"

fun read_lint_path :: "lexeme list \<Rightarrow> string list option" where
  "read_lint_path [Atom NameTok n] = (if ty_ident n then Some [n] else None)"
| "read_lint_path (Atom NameTok n # Atom PunctTok sep # more) =
     (if ty_ident n \<and> sep = ''::'' then map_option ((#) n) (read_lint_path more) else None)"
| "read_lint_path _ = None"

definition read_lint_settings :: "lexeme list \<Rightarrow> lint_settings option" where
  "read_lint_settings tokens =
     (let paths = (\<lambda>args. ty_map_options (map_option LintPath \<circ> read_lint_path) args);
          args = ty_csv tokens
      in case rev args of [Atom NameTok n, Atom PunctTok sep, s] # rest \<Rightarrow>
           (if n = ''reason'' \<and> sep = ''='' then
              (case read_lit s of Some (LStr msg) \<Rightarrow>
                map_option (\<lambda>ps. LintSettings ps (Some msg)) (paths (rev rest))
               | _ \<Rightarrow> None)
            else map_option (\<lambda>ps. LintSettings ps None) (paths args))
         | _ \<Rightarrow> map_option (\<lambda>ps. LintSettings ps None) (paths args))"

definition read_attr :: "lexeme list \<Rightarrow> attr option" where
  "read_attr ts = (case ts of
    [Atom NameTok s] \<Rightarrow> if s = ''inline'' then Some Inline
      else if s = ''test'' then Some TestAttr else None
  | [Atom NameTok s, Group Round args] \<Rightarrow>
      if s = ''derive'' then map_option Derive (ty_map_options read_derive (ty_csv args))
      else if s = ''allow'' then map_option Allow (read_lint_settings args)
      else if s = ''repr'' \<and> args = [Atom NameTok ''transparent''] then Some ReprTransparent
      else if s = ''cfg'' \<and> args = [Atom NameTok ''test''] then Some CfgTest
      else None
  | _ \<Rightarrow> None)"

fun read_attrs :: "nat \<Rightarrow> attr list reader" where
  "read_attrs 0 ts = None"
| "read_attrs (Suc fuel) (Atom PunctTok hash # Group Square spec # ts) =
     (if hash = ''#'' then do {
        a \<leftarrow> read_attr spec;
        (as, rest) \<leftarrow> read_attrs fuel ts;
        Some (a # as, rest)
      } else Some ([], Atom PunctTok hash # Group Square spec # ts))"
| "read_attrs (Suc fuel) ts = Some ([],ts)"

fun is_item_attr :: "attr \<Rightarrow> bool" where
  "is_item_attr (Allow _) = True"
| "is_item_attr CfgTest = True"
| "is_item_attr _ = False"

fun read_module_lints :: "lint_settings list reader" where
  "read_module_lints (Atom PunctTok h # Atom PunctTok b # Group Square spec # rest) =
     (if h = ''#'' \<and> b = ''!'' then
        (case read_attr spec of Some (Allow args) \<Rightarrow>
           map_option (apfst ((#) args)) (read_module_lints rest)
         | _ \<Rightarrow> None)
      else Some ([], Atom PunctTok h # Atom PunctTok b # Group Square spec # rest))"
| "read_module_lints ts = Some ([], ts)"

definition attributed_item :: "attr list \<Rightarrow> item \<Rightarrow> item" where
  "attributed_item attrs i = (if attrs = [] then i else IAttributed attrs i)"

text \<open>Underscore is legal only on the alias side of a use tree. Keep
  its symbol for printing without widening ordinary declaration names.\<close>
definition use_alias_name :: "string \<Rightarrow> bool" where
  "use_alias_name s = (decl_name s \<or> s = ''_'')"

fun take_use_alias :: "symtab \<Rightarrow> sym_id reader" where
  "take_use_alias tab (Atom NameTok s # ts) =
     (if use_alias_name s then map_option (\<lambda>n. (n, ts)) (symbol tab s) else None)"
| "take_use_alias _ _ = None"

fun read_use_tree :: "nat \<Rightarrow> symtab \<Rightarrow> use_tree reader" where
  "read_use_tree 0 tab ts = None"
| "read_use_tree (Suc fuel) tab ts = (case ts of
      Group Curly body # rest \<Rightarrow> map_option (\<lambda>trees. (UGroup trees,rest))
        (ty_map_options (whole (read_use_tree fuel tab)) (ty_csv body))
    | Atom PunctTok s # rest \<Rightarrow>
        (if s = ''*'' then Some (UGlob,rest)
         else if s = ''::'' then do {
            root \<leftarrow> symbol tab [];
            map_option (apfst (UPath root)) (read_use_tree fuel tab rest)
         } else None)
    | Atom NameTok s # rest \<Rightarrow>
        (if ty_ident s then do {
          n \<leftarrow> symbol tab s;
          if ty_starts (ty_sym ''::'') rest then
            map_option (apfst (UPath n)) (read_use_tree fuel tab (tl rest))
          else if ty_starts (token_name ''as'') rest then
            map_option (apfst (URename n)) (take_use_alias tab (tl rest))
          else Some (UName n,rest)
        } else None)
    | _ \<Rightarrow> None)"

definition tuple_field :: "nat \<Rightarrow> symtab \<Rightarrow> lexeme list \<Rightarrow> (vis \<times> ty) option" where
  "tuple_field fuel tab ts = do {
     (visibility, rest) \<leftarrow> read_vis ts;
     map_option (Pair visibility) (whole (read_type fuel tab) rest)
   }"

definition named_field :: "nat \<Rightarrow> symtab \<Rightarrow> lexeme list \<Rightarrow> (vis \<times> sym_id \<times> ty) option" where
  "named_field fuel tab ts = do {
     (visibility, rest) \<leftarrow> read_vis ts;
     (n, after) \<leftarrow> take_name tab rest;
     body \<leftarrow> after_token (ty_sym '':'') after;
     map_option (\<lambda>t. (visibility,n,t)) (whole (read_type fuel tab) body)
   }"

fun read_fields :: "nat \<Rightarrow> symtab \<Rightarrow> fields reader" where
  "read_fields fuel tab (Group Round xs # ts) =
    map_option (\<lambda>fs. (FTuple fs,ts)) (ty_map_options (tuple_field fuel tab) (ty_csv xs))"
| "read_fields fuel tab (Group Curly xs # ts) =
    map_option (\<lambda>fs. (FNamed fs,ts)) (ty_map_options (named_field fuel tab) (ty_csv xs))"
| "read_fields fuel tab ts = Some (FUnit,ts)"

definition read_variant :: "nat \<Rightarrow> symtab \<Rightarrow> lexeme list \<Rightarrow> (sym_id \<times> fields) option" where
  "read_variant fuel tab ts = do {
      (n, rest) \<leftarrow> take_name tab ts;
      map_option (Pair n) (whole (read_fields fuel tab) rest)
    }"

definition struct_tail :: "nat \<Rightarrow> symtab \<Rightarrow> (wpred list \<times> fields) reader" where
  "struct_tail fuel tab ts =
    (case ts of Group Round args # tail \<Rightarrow> do {
      fields \<leftarrow> ty_map_options (tuple_field fuel tab) (ty_csv args);
      (ws, after) \<leftarrow> read_where fuel tab tail;
      map_option (\<lambda>rest. ((ws, FTuple fields),rest)) (after_token (ty_sym '';'') after)
    } | _ \<Rightarrow> do {
      (ws, after) \<leftarrow> read_where fuel tab ts;
      case after of Group Curly body # rest \<Rightarrow>
          map_option (\<lambda>fs. ((ws,FNamed fs), rest))
            (ty_map_options (named_field fuel tab) (ty_csv body))
        | _ \<Rightarrow> map_option (\<lambda>rest. ((ws,FUnit),rest)) (after_token (ty_sym '';'') after)
    })"

definition read_fn_decl :: "nat \<Rightarrow> symtab \<Rightarrow> attr list \<Rightarrow> vis \<Rightarrow> fn_decl reader" where
  "read_fn_decl fuel tab attrs v ts = do {
     (sig, tail) \<leftarrow> read_fn_sig fuel tab ts;
     (body, rest) \<leftarrow> take_block tail;
     map_option (\<lambda>b. (FnDecl attrs v sig b,rest)) (read_rust_block (expression_fuel body) tab body)
   }"

definition read_method :: "nat \<Rightarrow> symtab \<Rightarrow> fn_decl reader" where
  "read_method fuel tab ts = do {
     (attrs, rest) \<leftarrow> read_attrs fuel ts;
     (v, tail) \<leftarrow> read_vis rest;
     more \<leftarrow> after_token (token_name ''fn'') tail;
     read_fn_decl fuel tab attrs v more
   }"

definition read_trait_method :: "nat \<Rightarrow> symtab \<Rightarrow> fn_sig reader" where
  "read_trait_method fuel tab ts = do {
    rhs \<leftarrow> after_token (token_name ''fn'') ts;
    (sig, tail) \<leftarrow> read_fn_sig fuel tab rhs;
    map_option (Pair sig) (after_token (ty_sym '';'') tail)
  }"

fun read_many :: "nat \<Rightarrow> 'a reader \<Rightarrow> lexeme list \<Rightarrow> 'a list option" where
  "read_many 0 f ts = (if ts = [] then Some [] else None)"
| "read_many (Suc fuel) f ts = (if ts = [] then Some [] else do {
     (value, rest) \<leftarrow> f ts;
     map_option ((#) value) (read_many fuel f rest)
   })"

definition read_module_items :: "nat \<Rightarrow> item reader \<Rightarrow> lexeme list \<Rightarrow> item list option" where
  "read_module_items fuel read ts = do {
     (attrs, rest) \<leftarrow> read_module_lints ts;
     items \<leftarrow> read_many fuel read rest;
     Some (if attrs = [] then items else [IModuleLints attrs items])
   }"

definition read_impl_head :: "nat \<Rightarrow> symtab \<Rightarrow> (trait_id option \<times> ty) reader" where
  "read_impl_head fuel tab ts = do {
     (t, after) \<leftarrow> read_type fuel tab ts;
     if ty_starts (token_name ''for'') after then
        (case t of TyAdt p [] \<Rightarrow>
          map_option (apfst (Pair (Some (written_path p)))) (read_type fuel tab (tl after)) | _ \<Rightarrow> None)
     else Some ((None,t),after)
   }"

text \<open>Single-rule declarative macros and parenthesized item invocations.
  The lexer has already paired all nested delimiters. Restrict the token
  alphabet to spellings with an unambiguous space-separated rendering.\<close>
definition macro_word :: "string \<Rightarrow> bool" where
  "macro_word s = (lx_starts lx_name_start s \<and> list_all lx_name_char s)"

definition macro_number :: "string \<Rightarrow> bool" where
  "macro_number s = (lx_starts lx_digit s \<and>
     dropWhile lx_digit s \<in> set [[], ''u8'', ''u16'', ''u32'', ''u64'', ''u128'', ''usize'',
       ''i8'', ''i16'', ''i32'', ''i64'', ''i128'', ''isize''])"

fun macro_token_ok :: "lexeme \<Rightarrow> bool" where
  "macro_token_ok (Atom NameTok s) = macro_word s"
| "macro_token_ok (Atom LiteralTok s) = macro_number s"
| "macro_token_ok (Atom PunctTok s) = (s \<in> set
    [''$'', ''#'', '','', '':'', '';'', ''.'', ''::'', ''=>'', ''->'', ''='', ''<'', ''>'',
     ''+'', ''-'', ''*'', ''/'', ''%'', ''!'', ''&'', ''|'', ''^'', ''=='', ''!='', ''<='', ''>='',
     ''<<'', ''>>'', ''&&'', ''||'', ''?'', ''..'', ''..=''])"
| "macro_token_ok (Atom CommentTok _) = False"
| "macro_token_ok (Group d ts) = list_all macro_token_ok ts"

definition macro_name_ok :: "string \<Rightarrow> bool" where
  "macro_name_ok s = (macro_word s \<and> decl_name s)"

fun macro_shape :: "macro_item \<Rightarrow> bool" where
  "macro_shape (MacroRules s lhs rhs) =
     (macro_name_ok s \<and> list_all macro_token_ok lhs \<and> list_all macro_token_ok rhs)"
| "macro_shape (MacroInvocation s args) =
     (macro_name_ok s \<and> s \<noteq> ''macro_rules'' \<and> list_all macro_token_ok args)"

fun macro_arm :: "lexeme list \<Rightarrow> (lexeme list \<times> lexeme list) option" where
  "macro_arm (Group Round lhs # arrow # Group Curly rhs # end_tokens) =
    (if arrow = ty_sym ''=>'' \<and> (end_tokens = [] \<or> end_tokens = [ty_sym '';''])
     then Some (lhs, rhs) else None)"
| "macro_arm _ = None"

definition read_macro :: "string \<Rightarrow> macro_item reader" where
  "read_macro tag ts = (case ts of bang # head # last_tok # rest \<Rightarrow>
      if bang \<noteq> ty_sym ''!'' then None else do {
        m \<leftarrow> (if tag = ''macro_rules'' then
           (case (head,last_tok) of (Atom NameTok s,Group Curly body) \<Rightarrow>
               map_option (\<lambda>(lhs,rhs). MacroRules s lhs rhs) (macro_arm body)
            | _ \<Rightarrow> None)
         else (case head of Group Round args \<Rightarrow>
            if last_tok = ty_sym '';'' then Some (MacroInvocation tag args) else None
          | _ \<Rightarrow> None));
        if macro_shape m then Some (m, rest) else None }
     | _ \<Rightarrow> None)"

primrec read_item :: "nat \<Rightarrow> symtab \<Rightarrow> item reader" where
  "read_item 0 tab ts = None"
| "read_item (Suc fuel) tab ts = do {
     (attrs, rest) \<leftarrow> read_attrs (Suc fuel) ts;
     (v, tail) \<leftarrow> read_vis rest;
     case tail of Atom NameTok tag # tokens \<Rightarrow>
       (let ty = read_type fuel tab;
            name = take_name tab;
            generic = read_generics fuel tab;
            predicates = read_where fuel tab;
            semicolon = after_token (ty_sym '';'')
        in if tag = ''fn'' then map_option (apfst IFn) (read_fn_decl fuel tab attrs v tokens)
        else if tag = ''struct'' then do {
          (n,r) \<leftarrow> name tokens;
          (gs,r') \<leftarrow> generic r;
          ((ws,fs),more) \<leftarrow> struct_tail fuel tab r';
          Some (IStruct attrs v n gs ws fs, more)
        } else if tag = ''enum'' then do {
          (n,r) \<leftarrow> name tokens;
          (gs,r') \<leftarrow> generic r;
          (ws,r'') \<leftarrow> predicates r';
          (body,more) \<leftarrow> take_block r'';
          variants \<leftarrow> ty_map_options (read_variant fuel tab) (ty_csv body);
          Some (IEnum attrs v n gs ws variants,more)
        } else if tag = ''use'' \<and> list_all is_item_attr attrs then do {
          (tree,r) \<leftarrow> read_use_tree fuel tab tokens;
          map_option (Pair (attributed_item attrs (IUse v tree))) (semicolon r)
        } else if tag = ''mod'' \<and> list_all is_item_attr attrs then do {
          (n,r) \<leftarrow> name tokens;
          case r of Group Curly body # more \<Rightarrow>
             map_option (\<lambda>xs. (attributed_item attrs (IMod v n (Some xs)),more))
               (read_module_items fuel (read_item fuel tab) body)
           | _ \<Rightarrow> map_option (Pair (attributed_item attrs (IMod v n None))) (semicolon r)
        } else if tag = ''impl'' \<and> v = Priv then do {
          (gs,r) \<leftarrow> generic tokens;
          ((tr,t),r') \<leftarrow> read_impl_head fuel tab r;
          (ws,r'') \<leftarrow> predicates r';
          (body,more) \<leftarrow> take_block r'';
          fns \<leftarrow> read_many fuel (read_method fuel tab) body;
          Some (IImpl attrs gs tr t ws fns,more)
        } else if tag = ''trait'' then do {
          (tr,r) \<leftarrow> read_path tab tokens;
          (gs,r') \<leftarrow> generic r;
          (bounds,r'') \<leftarrow> (if ty_starts (ty_sym '':'') r' then
             (let (bs, suffix) = split_plain (token_name ''where'') (tl r');
                  (bs', suite) = (takeWhile (Not \<circ> header_end) bs, dropWhile (Not \<circ> header_end) bs)
              in map_option (\<lambda>xs. (xs,suite @ suffix)) (read_bounds fuel tab bs'))
             else Some ([],r'));
          (ws,r''') \<leftarrow> predicates r'';
          (body,more) \<leftarrow> take_block r''';
          sigs \<leftarrow> read_many fuel (read_trait_method fuel tab) body;
          Some (ITrait attrs v tr gs bounds ws sigs,more)
        } else if tag = ''type'' \<and> list_all is_item_attr attrs then do {
          (n,r) \<leftarrow> name tokens;
          (gs,r') \<leftarrow> generic r;
          (ws,r'') \<leftarrow> predicates r';
          rhs \<leftarrow> after_token (ty_sym ''='') r'';
          (t,r''') \<leftarrow> ty rhs;
          map_option (Pair (attributed_item attrs (IAlias v n gs ws t))) (semicolon r''')
        } else if tag = ''const'' \<and> list_all is_item_attr attrs then do {
          (n,r) \<leftarrow> name tokens;
          ts \<leftarrow> after_token (ty_sym '':'') r;
          (t,r') \<leftarrow> ty ts;
          rhs \<leftarrow> after_token (ty_sym ''='') r';
          (e,r'') \<leftarrow> read_expr (expression_fuel rhs) tab True 0 rhs;
          map_option (Pair (attributed_item attrs (IConst v n t e))) (semicolon r'')
        } else if v = Priv \<and> attrs = [] then map_option (apfst IMacro) (read_macro tag tokens)
        else None)
     | _ \<Rightarrow> None
   }"

end
