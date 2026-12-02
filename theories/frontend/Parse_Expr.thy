theory Parse_Expr
  imports Rust_Syntax
begin

definition expr_node :: "ekind \<Rightarrow> expr" where "expr_node k = Expr k None"

definition generic_args :: "nat \<Rightarrow> symtab \<Rightarrow> ty list reader" where
  "generic_args fuel tab ts = (if ty_starts (ty_sym ''::'') ts then do {
     (args, rest) \<leftarrow> ty_open_angles (tl ts);
     tys \<leftarrow> ty_map_options (whole (read_type fuel tab)) (ty_csv args);
     Some (tys, rest)
   } else Some ([], ts))"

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
    (case (e, args) of (Expr (EPath path []) _, [x]) \<Rightarrow>
       (let name = path_names tab path in
        if name \<in> set [[''Box'', ''new''], [''std'', ''boxed'', ''Box'', ''new''],
                          [[], ''std'', ''boxed'', ''Box'', ''new'']]
        then EBoxNew x
        else if name \<in> set [[''Rc'', ''new''], [''std'', ''rc'', ''Rc'', ''new''],
                               [[], ''std'', ''rc'', ''Rc'', ''new'']]
        then ERcNew x else ECall e [] args)
     | _ \<Rightarrow> ECall e [] args)"

definition make_path_expr :: "symtab \<Rightarrow> path_id \<Rightarrow> ty list \<Rightarrow> expr" where
  "make_path_expr tab p tys = (case (p,tys) of ([n], []) \<Rightarrow> expr_node (EVar (Raw n))
    | _ \<Rightarrow> expr_node (EPath p tys))"

definition parse_panic :: "lexeme list \<Rightarrow> ekind option" where
  "parse_panic args = (case args of [] \<Rightarrow> Some (EPanic None)
    | [x] \<Rightarrow> (case read_lit x of Some (LStr s) \<Rightarrow> Some (EPanic (Some s))
        | _ \<Rightarrow> None)
    | _ \<Rightarrow> None)"

definition take_block :: "lexeme list \<Rightarrow> (lexeme list \<times> lexeme list) option" where
  "take_block ts = (case ts of Group Curly body # rest \<Rightarrow> Some (body,rest) | _ \<Rightarrow> None)"

fun member_of :: "symtab \<Rightarrow> lexeme \<Rightarrow> member option" where
  "member_of tab (Atom NameTok n) = (if decl_name n then map_option NamedField (symbol tab n) else None)"
| "member_of tab (Atom LiteralTok n) =
     (case decode_integer n of Some (i,None) \<Rightarrow> map_option TupleIdx (checked_index (nat i)) | _ \<Rightarrow> None)"
| "member_of tab _ = None"

definition read_closure_param :: "nat \<Rightarrow> symtab \<Rightarrow> lexeme list \<Rightarrow> (pat \<times> ty option) option" where
  "read_closure_param fuel tab ts =
    (case ty_parts (ty_sym '':'') ts of [p] \<Rightarrow>
       map_option (\<lambda>pat. (pat,None)) (read_pattern fuel tab p)
     | [p,t] \<Rightarrow> map_option (apsnd Some) (read_param fuel tab ts)
     | _ \<Rightarrow> None)"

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
     (body, rest) \<leftarrow> parse more;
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
           case rest of Group Curly fields # tail \<Rightarrow>
             (if records then map_option (\<lambda>fs. (expr_node (EStruct p tys fs), tail))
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
          (if s = ''if'' then
             (if ty_starts (token_name ''let'') rest then
                 let (lhs, tail) = split_plain (ty_sym ''='') (tl rest) in do {
                   pat \<leftarrow> read_pattern (ty_fuel ts) tab lhs;
                   value \<leftarrow> after_token (ty_sym ''='') tail;
                   (e, more) \<leftarrow> condition value;
                   (body, after) \<leftarrow> take_block more;
                   yes \<leftarrow> block body;
                   (else_expr, rest') \<leftarrow> read_if_else fuel tab after;
                   let no = (case else_expr of None \<Rightarrow> Body [] None
                      | Some (Expr (EBlock b) _) \<Rightarrow> b
                      | Some x \<Rightarrow> Body [] (Some x));
                   Some (mk_if_let pat e yes no, rest')
                 }
              else do {
                (c, more) \<leftarrow> condition rest;
                (body, after) \<leftarrow> take_block more;
                yes \<leftarrow> block body;
                (alt, end) \<leftarrow> read_if_else fuel tab after;
                Some (expr_node (EIf c yes alt), end)
              })
           else if s = ''match'' then do {
             (e, more) \<leftarrow> condition rest;
             (body, after) \<leftarrow> take_block more;
             arms \<leftarrow> read_arms fuel tab body;
             Some (expr_node (EMatch e arms), after)
           } else if s = ''while'' then do {
             (c, more) \<leftarrow> condition rest;
             (body, after) \<leftarrow> take_block more;
             b \<leftarrow> block body;
             Some (mk_while c b, after)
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
              | Some (TupleIdx idx) \<Rightarrow> next (expr_node (EField lhs (TupleIdx idx))) more
              | None \<Rightarrow> None)
            | _ \<Rightarrow> None)
          else if context_prec \<le> 1 \<and> s \<in> set [''='', ''+='', ''-='', ''*='', ''/='', ''%='', ''&='', ''|='', ''^=''] then
            do {
              (rhs, after) \<leftarrow> read_expr fuel tab records 1 rest;
              if s = ''='' then next (expr_node (EAssign lhs rhs)) after
              else case (lhs, read_operator (butlast s)) of
                (Expr (EVar name) _, Some (b,_)) \<Rightarrow>
                  next (expr_node (EAssign lhs (expr_node (EBinOp b lhs rhs)))) after
              | _ \<Rightarrow> None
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
           (e, tail) \<leftarrow> parse ts;
           if tail = [] then Some (Body [] (Some e))
           else if ty_starts (ty_sym '';'') tail then
              add (SExpr e True) (read_rust_block fuel tab (tl tail))
           else if block_expression e then
              add (SExpr e False) (read_rust_block fuel tab tail)
           else None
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
      (e, tail) \<leftarrow> read_expr fuel tab True 0 rhs;
      more \<leftarrow> (if tail = [] then Some [] else if ty_starts (ty_sym '','') tail then Some (tl tail)
        else if block_expression e then Some tail else None);
      map_option ((#) (Arm p g e)) (read_arms fuel tab more)
   })"

  by pat_completeness auto
termination
  by (relation "measure (case_sum (case_sum fst (case_sum fst fst)) (case_sum fst (case_sum fst fst)))")
     simp_all

end
