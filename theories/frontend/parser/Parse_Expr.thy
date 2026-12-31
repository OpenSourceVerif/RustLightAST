theory Parse_Expr
  imports Expr_Precedence
begin

definition expr_node :: "ekind \<Rightarrow> expr" where "expr_node k = Expr k None"

fun delimited_list :: "nat \<Rightarrow> 'a reader \<Rightarrow> 'a list reader" where
  "delimited_list 0 reader ts = (if ts = [] then Some ([], []) else None)"
| "delimited_list (Suc k) reader ts = (if ts = [] then Some ([], []) else do {
     (item, rest) \<leftarrow> reader ts;
     if ty_starts (ty_sym '','') rest then
       map_option (apfst ((#) item)) (delimited_list k reader (tl rest))
     else Some ([item], rest)
   })"

definition field_expr :: "symtab \<Rightarrow> expr reader \<Rightarrow> (sym_id \<times> expr) reader" where
  "field_expr tab parser ts = do {
     (name, rest) \<leftarrow> take_name tab ts;
     if ty_starts (ty_sym '':'') rest then
       map_option (apfst (Pair name)) (parser (tl rest))
     else Some ((name, expr_node (EVar (Raw name))), rest)
   }"

definition call_node :: "symtab \<Rightarrow> expr \<Rightarrow> expr list \<Rightarrow> ekind" where
  "call_node tab e args =
    (case (e, args) of (Expr (EPath ref ts) _, [x]) \<Rightarrow>
       (let name = path_names tab (written_path ref) in
        if name \<in> set [[''std'', ''convert'', ''identity''], [[], ''std'', ''convert'', ''identity'']]
        then EIdentity (written_path ref) ts x
        else if ts \<noteq> [] then ECall e [] args else
        if name \<in> set [[''Box'', ''new''], [''std'', ''boxed'', ''Box'', ''new''],
                          [[], ''std'', ''boxed'', ''Box'', ''new'']]
        then EBoxNew (Some (written_path ref)) x
        else if name \<in> set [[''Rc'', ''new''], [''std'', ''rc'', ''Rc'', ''new''],
                               [[], ''std'', ''rc'', ''Rc'', ''new'']]
        then ERcNew (Some (written_path ref)) x else ECall e [] args)
     | _ \<Rightarrow> ECall e [] args)"

definition make_path_expr :: "symtab \<Rightarrow> path_id \<Rightarrow> ty list \<Rightarrow> expr" where
  "make_path_expr tab p tys = (case (p,tys) of ([n], []) \<Rightarrow> expr_node (EVar (Raw n))
    | _ \<Rightarrow> expr_node (EPath (source_path p) tys))"

definition parse_panic :: "lexeme list \<Rightarrow> ekind option" where
  "parse_panic args = (case args of [] \<Rightarrow> Some (EPanic None)
    | [Atom LiteralTok word] \<Rightarrow> (case read_literal_text word of
        Some (LStr bytes) \<Rightarrow> Some (EPanic (Some (MacroStringLiteral (source_bytes word) bytes)))
        | _ \<Rightarrow> None)
    | _ \<Rightarrow> None)"

definition take_block :: "lexeme list \<Rightarrow> (lexeme list \<times> lexeme list) option" where
  "take_block ts = (case ts of Group Curly body # rest \<Rightarrow> Some (body,rest) | _ \<Rightarrow> None)"

definition read_if_let :: "nat \<Rightarrow> symtab \<Rightarrow> expr reader \<Rightarrow> (pat \<times> expr) reader" where
  "read_if_let fuel tab rhs ts =
    (let (lhs, tail) = split_plain (ty_sym ''='') ts in do {
       p \<leftarrow> read_pattern fuel tab lhs;
       value \<leftarrow> after_token (ty_sym ''='') tail;
       map_option (\<lambda>(e, rest). ((p,e),rest)) (rhs value)
     })"

definition read_if_clause :: "nat \<Rightarrow> symtab \<Rightarrow> expr reader \<Rightarrow> (pat option \<times> expr) reader" where
  "read_if_clause fuel tab rhs ts =
    (if ty_starts (token_name ''let'') ts then
       map_option (apfst (apfst Some)) (read_if_let fuel tab rhs (tl ts))
     else map_option (apfst (Pair None)) (rhs ts))"

fun read_if_chain :: "nat \<Rightarrow> (pat option \<times> expr) reader \<Rightarrow> (pat option \<times> expr) list reader" where
  "read_if_chain 0 clause ts = None"
| "read_if_chain (Suc k) clause ts = do {
     (c, rest) \<leftarrow> clause ts;
     if ty_starts (ty_sym ''&&'') rest then
       map_option (apfst ((#) c)) (read_if_chain k clause (tl rest))
     else Some ([c],rest)
   }"

text \<open>A top-level conjunction separates let-chain clauses. In a
  parenthesized scrutinee it remains part of the scrutinee expression.\<close>
definition read_if_condition ::
  "nat \<Rightarrow> symtab \<Rightarrow> expr reader \<Rightarrow> expr reader \<Rightarrow> (blk \<Rightarrow> expr option \<Rightarrow> ekind) reader" where
  "read_if_condition fuel tab condition clause_value ts =
    (let single = (if ty_starts (token_name ''let'') ts then
            map_option (\<lambda>((p,e),rest). (EIfLet p e, rest))
              (read_if_let fuel tab condition (tl ts))
          else map_option (apfst EIf) (condition ts))
     in if list_ex ((=) (token_name ''let'')) ts then
       (case read_if_chain (Suc (length ts)) (read_if_clause fuel tab clause_value) ts of
          Some (cs, rest) \<Rightarrow>
            if length cs > 1 \<and> list_ex (\<lambda>(p,_). p \<noteq> None) cs then Some (EIfLetChain cs, rest) else single
        | None \<Rightarrow> single)
     else single)"

fun member_of :: "symtab \<Rightarrow> lexeme \<Rightarrow> member option" where
  "member_of tab (Atom NameTok n) = (if decl_name n then map_option NamedField (symbol tab n) else None)"
| "member_of tab (Atom LiteralTok n) =
     (case decode_integer n of Some (i,None) \<Rightarrow> map_option TupleIdx (checked_index (nat i)) | _ \<Rightarrow> None)"
| "member_of tab _ = None"

text \<open>The lexer splits a decimal floating-point literal into integers
  and a dot. Rejecting numeric projections from integer literals keeps this
  unsupported decimal syntax out of the AST.\<close>
fun tuple_index_receiver :: "expr \<Rightarrow> bool" where
  "tuple_index_receiver (Expr (ELit (LInt _ _)) _) = False"
| "tuple_index_receiver _ = True"

definition read_closure_param :: "nat \<Rightarrow> symtab \<Rightarrow> lexeme list \<Rightarrow> (pat \<times> ty option) option" where
  "read_closure_param fuel tab ts =
    (case ty_parts (ty_sym '':'') ts of [p] \<Rightarrow>
       map_option (\<lambda>pat. (pat,None)) (read_pattern fuel tab p)
     | [p,t] \<Rightarrow> map_option (apsnd Some) (read_param fuel tab ts)
     | _ \<Rightarrow> None)"

definition read_closure_body :: "expr reader \<Rightarrow> ty option \<Rightarrow> expr reader" where
  "read_closure_body parse ret ts =
    (case ret of None \<Rightarrow> parse ts
     | Some _ \<Rightarrow>
        (case ts of Group Curly inner # rest \<Rightarrow>
            map_option (\<lambda>e. (e, rest)) (whole parse [Group Curly inner])
         | _ \<Rightarrow> None))"

definition read_closure :: "nat \<Rightarrow> symtab \<Rightarrow> expr reader \<Rightarrow> bool \<Rightarrow> expr reader" where
  "read_closure fuel tab parse moved ts = do {
     (raw, tail) \<leftarrow> (if ty_starts (ty_sym ''||'') ts then Some ([], tl ts)
        else if ty_starts (ty_sym ''|'') ts then
          (case split_plain (ty_sym ''|'') (tl ts) of
             (p, _ # rest) \<Rightarrow> Some (p, rest) | _ \<Rightarrow> None)
        else None);
     args \<leftarrow> ty_map_options (read_closure_param fuel tab) (ty_csv raw);
     (ret, more) \<leftarrow> (if ty_starts (ty_sym ''->'') tail then
         map_option (apfst Some) (read_type fuel tab (tl tail)) else Some (None, tail));
     (body, rest) \<leftarrow> read_closure_body parse ret more;
     Some (expr_node (EClosure moved args ret body), rest)
   }"

definition read_trait_call :: "nat \<Rightarrow> symtab \<Rightarrow> expr list reader \<Rightarrow> expr reader" where
  "read_trait_call fuel tab args ts = do {
     (head, after) \<leftarrow> ty_open_angles ts;
     case ty_parts (token_name ''as'') head of [t, tr] \<Rightarrow> do {
       target \<leftarrow> whole (read_type fuel tab) t;
       trait \<leftarrow> whole (read_path tab) tr;
       tail \<leftarrow> after_token (ty_sym ''::'') after;
       (name, rest) \<leftarrow> take_name tab tail;
       (tys, more) \<leftarrow> generic_args fuel tab rest;
       case more of Group Round body # r \<Rightarrow>
         map_option (\<lambda>xs. (expr_node (ETraitCall trait target name tys xs),r)) (whole args body)
       | _ \<Rightarrow> None
     } | _ \<Rightarrow> None
   }"

definition expression_fuel :: "lexeme list \<Rightarrow> nat" where
  "expression_fuel ts = 2 * ty_fuel ts"

fun starts_block_expression :: "lexeme list \<Rightarrow> bool" where
  "starts_block_expression (Group Curly _ # _) = True"
| "starts_block_expression (Atom NameTok s # _) = (s \<in> set [''if'', ''match'', ''loop'', ''while''])"
| "starts_block_expression _ = False"

text \<open>At a statement or match-arm boundary, a bare block expression can
  end before the next token. A dot continues it. Parenthesized expressions
  follow the ordinary suffix rules, including calls and indexing.\<close>
definition read_statement_expr :: "expr reader \<Rightarrow> (expr \<Rightarrow> expr reader) \<Rightarrow> expr reader" where
  "read_statement_expr prefix suffix ts = do {
     (e, rest) \<leftarrow> prefix ts;
     if starts_block_expression ts \<and> \<not> ty_starts (ty_sym ''.'') rest
     then Some (e, rest) else suffix e rest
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

text \<open>Rust's assertion macros consume token trees. They are statements
  only when the closing delimiter is followed by a semicolon. Preserve the
  name and tokens for expansion, including operator and borrowing choices.\<close>
definition read_assertion :: "macro_item reader" where
  "read_assertion ts = (case ts of Atom NameTok tag # more \<Rightarrow>
     if tag = ''assert'' \<or> tag = ''assert_eq'' then read_macro tag more else None
   | _ \<Rightarrow> None)"

definition assertion_block :: "(lexeme list \<Rightarrow> blk option) \<Rightarrow> lexeme list \<Rightarrow> blk option" where
  "assertion_block sub ts = do {
     (m,more) \<leftarrow> read_assertion ts;
     map_option (\<lambda>b. case b of Body ss tail \<Rightarrow> Body (SMacro m # ss) tail) (sub more)
   }"

function read_expr :: "nat \<Rightarrow> symtab \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> expr reader"
and read_prefix :: "nat \<Rightarrow> symtab \<Rightarrow> bool \<Rightarrow> expr reader"
and read_suffix :: "nat \<Rightarrow> symtab \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr reader"
and read_rust_block :: "nat \<Rightarrow> symtab \<Rightarrow> lexeme list \<Rightarrow> blk option"
and read_if_else :: "nat \<Rightarrow> symtab \<Rightarrow> expr option reader"
and read_arms :: "nat \<Rightarrow> symtab \<Rightarrow> lexeme list \<Rightarrow> arm list option" where
  "read_expr 0 tab records context_prec ts = None"
| "read_expr (Suc fuel) tab records context_prec ts = do {
     (lhs, tail) \<leftarrow> read_prefix fuel tab records ts;
     read_suffix fuel tab records context_prec lhs tail
   }"
| "read_prefix 0 tab records ts = None"
| "read_prefix (Suc fuel) tab records ts =
    (let expression = read_expr fuel tab True 0;
         condition = read_expr fuel tab False 0;
         args = (\<lambda>body. whole (delimited_list (Suc (length body)) expression) body);
         block = read_rust_block fuel tab;
         path_value = (\<lambda>tokens. do {
           (p, more) \<leftarrow> read_path tab tokens;
           (tys, rest) \<leftarrow> generic_args (ty_fuel ts) tab more;
           if tys \<noteq> [] \<and> ty_starts (ty_sym ''::'') rest then
             map_option (\<lambda>(n, tail). (expr_node (EAssocPath (source_path p) tys n), tail)) (take_name tab (tl rest))
           else case rest of Group Curly fields # tail \<Rightarrow>
             (if records then map_option (\<lambda>fs. (expr_node (EStruct (source_path p) tys fs), tail))
                 (whole (delimited_list (Suc (length fields)) (field_expr tab expression)) fields)
              else Some (make_path_expr tab p tys, rest))
           | _ \<Rightarrow> Some (make_path_expr tab p tys, rest)
         })
     in case ts of [] \<Rightarrow> None
      | t # rest \<Rightarrow> (case read_lit t of
        Some l \<Rightarrow> Some (expr_node (ELit l), rest)
      | None \<Rightarrow> (case t of
          Group Round inner \<Rightarrow> do {
            es \<leftarrow> args inner;
            let tuple = inner \<noteq> [] \<and> last inner = ty_sym '','';
            case es of [x] \<Rightarrow> Some ((if tuple then expr_node (ETuple [x]) else x), rest)
              | _ \<Rightarrow> Some (expr_node (ETuple es), rest)
          }
        | Group Square inner \<Rightarrow> map_option (\<lambda>es. (expr_node (EArray es), rest)) (args inner)
        | Group Curly inner \<Rightarrow> map_option (\<lambda>b. (expr_node (EBlock b), rest)) (block inner)
        | Atom NameTok s \<Rightarrow>
          (if s = ''if'' then do {
             (branch, more) \<leftarrow> read_if_condition (ty_fuel ts) tab condition
                  (read_expr fuel tab False (Suc (snd (write_operator OpAnd)))) rest;
             (body, after) \<leftarrow> take_block more;
             yes \<leftarrow> block body;
             (alt, end) \<leftarrow> read_if_else fuel tab after;
             Some (expr_node (branch yes alt), end)
           }
           else if s = ''match'' then do {
             (e, more) \<leftarrow> condition rest;
             (body, after) \<leftarrow> take_block more;
             arms \<leftarrow> read_arms fuel tab body;
             Some (expr_node (EMatch e arms), after)
           } else if s = ''while'' then do {
             (c, more) \<leftarrow> condition rest;
             (body, after) \<leftarrow> take_block more;
             b \<leftarrow> block body;
             Some (expr_node (EWhile c b), after)
           } else if s = ''loop'' then do {
             (body, after) \<leftarrow> take_block rest;
             b \<leftarrow> block body;
             Some (expr_node (ELoop b), after)
           } else if s = ''move'' then read_closure (ty_fuel ts) tab expression True rest
           else if s = ''panic'' \<and> ty_starts (ty_sym ''!'') rest then
             (case tl rest of Group Round inner # after \<Rightarrow>
                map_option (\<lambda>k. (expr_node k, after)) (parse_panic inner)
              | _ \<Rightarrow> None)
           else path_value ts)
        | Atom PunctTok s \<Rightarrow>
           (if s = ''|'' \<or> s = ''||'' then read_closure (ty_fuel ts) tab expression False ts
            else if s = ''<'' \<or> s = ''<<'' then
              read_trait_call (ty_fuel ts) tab (delimited_list (ty_fuel ts) expression) ts
            else case map_of [(''-'', OpNeg), (''!'', OpNot), (''*'', OpDeref)] s of
             Some u \<Rightarrow> map_option (apfst (expr_node \<circ> EUnOp u))
               (read_expr fuel tab records unary_precedence rest)
           | None \<Rightarrow> if s = ''&'' then
               let (m, more) = take_mut rest in map_option (apfst (expr_node \<circ> EBorrow m))
                 (read_expr fuel tab records unary_precedence more)
             else if s = ''::'' then path_value ts else None)
        | _ \<Rightarrow> None)))"
| "read_suffix 0 tab records context_prec lhs ts = Some (lhs, ts)"
| "read_suffix (Suc fuel) tab records context_prec lhs ts =
    (let next = read_suffix fuel tab records context_prec;
         args = (\<lambda>body. whole (delimited_list (Suc (length body)) (read_expr fuel tab True 0)) body)
     in case ts of
       Group Round body # rest \<Rightarrow>
         (if context_prec \<le> postfix_precedence then do {
           values \<leftarrow> args body;
           next (expr_node (call_node tab lhs values)) rest
         } else Some (lhs, ts))
     | Group Square index # rest \<Rightarrow>
         (if context_prec \<le> postfix_precedence then do {
           e \<leftarrow> whole (read_expr fuel tab True 0) index;
           next (expr_node (EIndex lhs e)) rest
         } else Some (lhs, ts))
     | Atom PunctTok s # rest \<Rightarrow>
         (if s = ''.'' \<and> context_prec \<le> postfix_precedence then
           (case rest of t # more \<Rightarrow>
             (case member_of tab t of
                Some (NamedField m) \<Rightarrow> do {
                  (tys, after) \<leftarrow> generic_args (ty_fuel ts) tab more;
                  case after of Group Round body # tail \<Rightarrow> do {
                    values \<leftarrow> args body;
                    next (expr_node (EMethod lhs m tys values None)) tail
                  } | _ \<Rightarrow> if tys = [] then next (expr_node (EField lhs (NamedField m))) after else None
                }
              | Some (TupleIdx idx) \<Rightarrow>
                  if tuple_index_receiver lhs then next (expr_node (EField lhs (TupleIdx idx))) more
                  else None
              | None \<Rightarrow> None)
            | _ \<Rightarrow> None)
          else if context_prec \<le> 1 \<and> s \<in> set [''='', ''+='', ''-='', ''*='', ''/='', ''%='', ''&='', ''|='', ''^='', ''<<='', ''>>=''] then
            do {
              (rhs, after) \<leftarrow> read_expr fuel tab records 1 rest;
              if s = ''='' then next (expr_node (EAssign lhs rhs)) after
              else case read_operator (butlast s) of
                Some (b,_) \<Rightarrow> next (expr_node (EAssignOp b lhs rhs)) after
              | None \<Rightarrow> None
            }
          else case read_operator s of
            Some (b,p) \<Rightarrow> if context_prec \<le> p then do {
              (rhs, after) \<leftarrow> read_expr fuel tab records (Suc p) rest;
              next (expr_node (EBinOp b lhs rhs)) after
            } else Some (lhs, ts)
            | None \<Rightarrow> Some (lhs, ts))
     | Atom NameTok s # rest \<Rightarrow>
         (if s = ''as'' \<and> context_prec \<le> cast_precedence then do {
           (t, after) \<leftarrow> read_type (ty_fuel ts) tab rest;
           next (expr_node (ECast lhs t)) after
         } else Some (lhs,ts))
     | _ \<Rightarrow> Some (lhs, ts))"
| "read_rust_block 0 tab ts = (if ts = [] then Some (Body [] None) else None)"
| "read_rust_block (Suc fuel) tab ts =
   (let add = (\<lambda>s. map_option (\<lambda>b. case b of Body ss tail \<Rightarrow> Body (s # ss) tail));
        parse = read_expr fuel tab True 0;
        statement_end = split_plain (ty_sym '';'')
    in case ts of [] \<Rightarrow> Some (Body [] None)
      | t # rest \<Rightarrow>
        (if t = ty_sym '';'' then read_rust_block fuel tab rest
         else if t = token_name ''let'' then do {
           let (binding_tokens, tail) = statement_end rest;
           more \<leftarrow> after_token (ty_sym '';'') tail;
           let (left, rhs) = split_plain (ty_sym ''='') binding_tokens;
           let (p, annotation) = split_plain (ty_sym '':'') left;
           pat \<leftarrow> read_pattern (ty_fuel ts) tab p;
           ty \<leftarrow> (if annotation = [] then Some None
               else map_option Some (whole (read_type (ty_fuel ts) tab) (tl annotation)));
           init \<leftarrow> (if rhs = [] then Some None else map_option Some (whole parse (tl rhs)));
           add (SLet pat ty init) (read_rust_block fuel tab more)
         } else if t = token_name ''return'' then do {
           let (value, tail) = statement_end rest;
           e \<leftarrow> (if value = [] then Some None else map_option Some (whole parse value));
           add (SReturn e) (read_rust_block fuel tab (if tail = [] then [] else tl tail))
         } else if t = token_name ''break'' \<or> t = token_name ''continue'' then do {
           more \<leftarrow> (if rest = [] then Some [] else after_token (ty_sym '';'') rest);
           add (if t = token_name ''break'' then SBreak else SContinue)
               (read_rust_block fuel tab more)
         } else if t = token_name ''fn'' then do {
           (sig, tail) \<leftarrow> read_fn_sig (ty_fuel ts) tab rest;
           (body, more) \<leftarrow> take_block tail;
           b \<leftarrow> read_rust_block fuel tab body;
           add (SLocalFn (FnDecl [] Priv sig b)) (read_rust_block fuel tab more)
         } else do {
           (e, tail) \<leftarrow> read_statement_expr (read_prefix fuel tab True) (read_suffix fuel tab True 0) ts;
           if tail = [] then Some (Body [] (Some e))
           else if ty_starts (ty_sym '';'') tail then
              add (SExpr e True) (read_rust_block fuel tab (tl tail))
           else if block_expression e then
              add (SExpr e False) (read_rust_block fuel tab tail)
           else assertion_block (read_rust_block fuel tab) ts
         }))"
| "read_if_else 0 tab ts = None"
| "read_if_else (Suc fuel) tab ts = (if ty_starts (token_name ''else'') ts then
    (case tl ts of Group Curly body # rest \<Rightarrow>
       map_option (\<lambda>b. (Some (expr_node (EBlock b)), rest)) (read_rust_block fuel tab body)
      | more \<Rightarrow> if ty_starts (token_name ''if'') more then
          map_option (apfst Some) (read_prefix fuel tab True more) else None)
    else Some (None, ts))"
| "read_arms 0 tab ts = (if ts = [] then Some [] else None)"
| "read_arms (Suc fuel) tab ts = (if ts = [] then Some [] else do {
      let (head, after) = split_plain (ty_sym ''=>'') ts;
      rhs \<leftarrow> after_token (ty_sym ''=>'') after;
      let (lhs, guard) = split_plain (token_name ''if'') head;
      p \<leftarrow> read_pattern (ty_fuel ts) tab (if ty_starts (ty_sym ''|'') lhs then tl lhs else lhs);
      g \<leftarrow> (if guard = [] then Some None
        else map_option Some (whole (read_expr fuel tab True 0) (tl guard)));
      (e, tail) \<leftarrow> read_statement_expr (read_prefix fuel tab True) (read_suffix fuel tab True 0) rhs;
      more \<leftarrow> (if tail = [] then Some [] else if ty_starts (ty_sym '','') tail then Some (tl tail)
        else if block_expression e then Some tail else None);
      map_option ((#) (Arm p g e)) (read_arms fuel tab more)
   })"

  by pat_completeness auto
termination
  by (relation "measure (case_sum (case_sum fst (case_sum fst fst)) (case_sum fst (case_sum fst fst)))")
     simp_all

end
