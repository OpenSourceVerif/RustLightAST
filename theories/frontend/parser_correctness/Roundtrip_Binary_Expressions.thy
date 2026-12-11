theory Roundtrip_Binary_Expressions
  imports Subtraction_Lexer_Proof Roundtrip_Decimals
    Roundtrip_Strings Roundtrip_Characters
    Roundtrip_Expression_Paths Roundtrip_Variables Roundtrip_Delimited_Lexer Roundtrip_Infix_Rules Roundtrip_Printed_Macro
begin

context begin

abbreviation precedence where "precedence op \<equiv> snd (write_operator op)"

abbreviation bin_expr where
  "bin_expr op l r \<equiv> expr_node (EBinOp op l r)"

fun operator_boundary :: "nat \<Rightarrow> lexeme list \<Rightarrow> bool" where
  "operator_boundary p [] = True"
| "operator_boundary p (t # ts) =
     (case t of Atom PunctTok s \<Rightarrow> s = '';'' \<or> s = '','' \<or> (s \<in> assignment_tokens \<and> 1 < p) \<or> (\<exists>b q. read_operator s = Some (b, q) \<and> q < p)
       | _ \<Rightarrow> False)"

private lemma punctuation_not_binary:
  "s = ''.'' \<or> s \<in> assignment_tokens \<Longrightarrow> read_operator s = None"
proof -
  have "list_all (\<lambda>x. read_operator x = None)
    [''.'', ''='', ''+='', ''-='', ''*='', ''/='', ''%='', ''&='', ''|='', ''^='', ''<<='', ''>>='']"
    by eval
  moreover assume "s = ''.'' \<or> s \<in> assignment_tokens"
  ultimately show ?thesis unfolding assignment_tokens_def list_all_iff by force
qed

private lemma delimiter_stops_suffix:
  "s = '';'' \<or> s = '','' \<Longrightarrow> suffix_precedence (Atom PunctTok s) = None"
proof -
  have "suffix_precedence (Atom PunctTok '';'' ) = None" "suffix_precedence (Atom PunctTok '','') = None" by eval+
  then show "s = '';'' \<or> s = '','' \<Longrightarrow> suffix_precedence (Atom PunctTok s) = None" by blast
qed

lemma operator_stop:
  assumes "operator_boundary p ts"
  shows "read_suffix k tab True p e ts = Some (e, ts)"
proof (rule stopped_read_suffix)
  show "stopped_suffix p ts"
  proof (cases ts)
    case Nil
    then show ?thesis by simp
  next
    case (Cons t rest)
    then obtain s where t: "t = Atom PunctTok s" and bound: "s = '';'' \<or> s = '','' \<or>
       (s \<in> assignment_tokens \<and> 1 < p) \<or> (\<exists>b q. read_operator s = Some (b, q) \<and> q < p)"
      using assms by (cases t; auto split: lex_kind.splits)
    from bound have "(case suffix_precedence (Atom PunctTok s) of None \<Rightarrow> True | Some q \<Rightarrow> q < p)"
    proof (elim disjE)
      assume semicolon: "s = '';''"
      have stopped: "suffix_precedence (Atom PunctTok s) = None"
        by (rule delimiter_stops_suffix; simp add: semicolon)
      show ?thesis unfolding stopped option.case by simp
    next
      assume comma: "s = '',''"
      have stopped: "suffix_precedence (Atom PunctTok s) = None"
        by (rule delimiter_stops_suffix; simp add: comma)
      show ?thesis unfolding stopped option.case by simp
    next
      assume set: "s \<in> assignment_tokens \<and> 1 < p"
      have dot: "s \<noteq> ''.''" using set by (auto simp: assignment_tokens_def)
      show ?thesis using set dot by simp
    next
      assume "\<exists>b q. read_operator s = Some (b,q) \<and> q < p"
      then obtain b q where read: "read_operator s = Some (b,q)" and less: "q < p" by blast
      have "s \<noteq> ''.''" "s \<notin> assignment_tokens" using read punctuation_not_binary[of s] by auto
      then show ?thesis using read less by simp
    qed
    then show ?thesis unfolding Cons t by simp
  qed
qed

definition parses_operand where
  "parses_operand tab p ts e =
    (\<forall>n rest. 4 * weight ts + 2 \<le> n \<longrightarrow> operator_boundary p rest \<longrightarrow>
      read_expr n tab True p (ts @ rest) = Some (e, rest))"

fun spine_tokens where
  "spine_tokens [] = []"
| "spine_tokens ((op,ts,e) # ops) = ty_sym (infix_spelling op) # ts @ spine_tokens ops"

fun descending :: "nat \<Rightarrow> (infix_form \<times> lexeme list \<times> expr) list \<Rightarrow> bool" where
  "descending p [] = True"
| "descending p ((op,ts,e) # ops) =
    (infix_strength op < p \<and> descending (right_binding op) ops)"

private lemma infix_boundary:
  assumes good: "infix_supported op" and lower: "infix_strength op < p"
  shows "operator_boundary p (ty_sym (infix_spelling op) # rest)"
  using assms
proof (cases op)
  case (OrdinaryInfix b)
  then show ?thesis using assms read_write_operator[of b] by (auto simp: ty_sym_def)
next
  case (AssignmentInfix opt)
  have allowed: "infix_spelling op \<in> assignment_tokens"
    using good unfolding AssignmentInfix by (cases opt; simp add: assignment_tokens_def)
  have le: "1 < p" using lower unfolding AssignmentInfix by simp
  show ?thesis using allowed le by (simp add: ty_sym_def)
qed

lemma after_operand:
  assumes d: "descending p ops" and rest: "operator_boundary p rest"
    and valid: "list_all (\<lambda>(op,ts,e). infix_supported op) ops"
  shows "operator_boundary p (spine_tokens ops @ rest)"
proof (cases ops)
  case Nil
  then show ?thesis using rest by simp
next
  case (Cons triple tail)
  obtain op ts e where triple: "triple = (op,ts,e)" by (cases triple; auto)
  have op: "infix_supported op" "infix_strength op < p" using d valid unfolding Cons triple by simp_all
  show ?thesis unfolding Cons triple spine_tokens.simps append_Cons
    by (rule infix_boundary[OF op])
qed

lemma parse_spine:
  assumes well: "list_all (\<lambda>(op,ts,r). infix_supported op \<and> p \<le> infix_strength op \<and>
       parses_operand tab (right_binding op) ts r) ops"
    and order: "descending upper ops"
    and stop: "operator_boundary p rest"
    and budget: "4 * weight (spine_tokens ops) + 1 \<le> n"
  shows "read_suffix n tab True p e (spine_tokens ops @ rest) =
      Some (foldl (\<lambda>l (op,ts,r). infix_ast op l r) e ops, rest)"
  using assms
proof (induction ops arbitrary: n e upper)
  case Nil
  then show ?case by (simp add: operator_stop)
next
  case (Cons v ops)
  obtain op ts r where v: "v = (op,ts,r)" by (cases v) auto
  let ?prec = "right_binding op"
  obtain k where fuel: "n = Suc k" using Cons.prems(4) by (cases n) auto
  have good: "infix_supported op" and strength: "p \<le> infix_strength op"
    and branch: "parses_operand tab ?prec ts r" and more:
    "list_all (\<lambda>(op,ts,r). infix_supported op \<and> p \<le> infix_strength op \<and>
        parses_operand tab (right_binding op) ts r) ops"
    using Cons.prems(1) by (simp_all add: v)
  have order: "descending ?prec ops" using Cons.prems(2) by (simp add: v)
  have a: "4 * (1 + weight ts + weight (spine_tokens ops)) + 1 \<le> Suc k"
    using Cons.prems(4) by (simp add: v fuel ty_sym_def algebra_simps)
  have operand_budget: "4 * weight ts + 2 \<le> k" using a by arith
  have rest_budget: "4 * weight (spine_tokens ops) + 1 \<le> k" using a by arith
  have larger: "p \<le> ?prec" using strength infix_binding[of op] by arith
  have boundary: "operator_boundary ?prec rest"
    using Cons.prems(3) larger by (cases rest; auto split: lexeme.splits lex_kind.splits)
  have supported: "list_all (\<lambda>(op,ts,e). infix_supported op) ops" using more
    by (auto simp: list_all_iff split: prod.splits)
  have read: "read_expr k tab True ?prec (ts @ spine_tokens ops @ rest) =
       Some (r, spine_tokens ops @ rest)"
    by (rule branch[unfolded parses_operand_def, rule_format,
          OF operand_budget after_operand[OF order boundary supported]])
  have tail: "read_suffix k tab True p (infix_ast op e r) (spine_tokens ops @ rest) =
        Some (foldl (\<lambda>l (op,ts,r). infix_ast op l r) (infix_ast op e r) ops, rest)"
    by (rule Cons.IH[OF more order Cons.prems(3) rest_budget])
  show ?case unfolding fuel v
    by (simp only: spine_tokens.simps append_Cons append_assoc foldl_Cons prod.case
          read_mixed_infix_step[OF strength good read] tail)
qed

definition delimited_expr_tokens where
  "delimited_expr_tokens encode xs trailing =
     join_tokens (ty_sym '','') (map encode xs) @
     (if xs \<noteq> [] \<and> trailing then [ty_sym '',''] else [])"

lemma parse_delimited_expr_tokens:
  assumes count: "length xs \<le> k"
    and nonempty: "\<And>x. x \<in> set xs \<Longrightarrow> encode x \<noteq> []"
    and items: "\<And>x rest. x \<in> set xs \<Longrightarrow>
      rest = [] \<or> ty_starts (ty_sym '','') rest \<Longrightarrow>
      parse (encode x @ rest) = Some (ast x, rest)"
  shows "delimited_list k parse (delimited_expr_tokens encode xs trailing) = Some (map ast xs, [])"
  using assms
proof (induction xs arbitrary: k)
  case Nil
  show ?case by (cases k; simp add: delimited_expr_tokens_def)
next
  case (Cons x xs)
  obtain n where k: "k = Suc n" using Cons.prems(1) by (cases k; auto)
  have remaining: "length xs \<le> n" using Cons.prems(1) unfolding k by simp
  have item: "encode x \<noteq> []" by (rule Cons.prems(2); simp)
  let ?comma = "ty_sym '',''"
  have separator: "ty_starts ?comma (?comma # rest)" for rest by (simp add: ty_sym_def)
  have same: "ty_same_atom ?comma ?comma" by (simp add: ty_sym_def)
  have empty: "delimited_list n parse [] = Some ([],[])" by (cases n; simp)
  have read: "delimited_list n parse (delimited_expr_tokens encode xs trailing) = Some (map ast xs, [])"
    by (rule Cons.IH[OF remaining]; use Cons.prems(2,3) in auto)
  show ?case
  proof (cases "xs = []")
    case True
    show ?thesis
    proof (cases trailing)
      case True
      have parsed: "parse (encode x @ [?comma]) = Some (ast x, [?comma])"
        by (rule Cons.prems(3); simp add: separator same)
      show ?thesis
        using parsed item True unfolding k \<open>xs = []\<close>
        by (simp add: delimited_expr_tokens_def separator same empty)
    next
      case False
      have parsed: "parse (encode x @ []) = Some (ast x, [])" by (rule Cons.prems(3); simp)
      show ?thesis
        using parsed item False unfolding k True
        by (simp add: delimited_expr_tokens_def)
    qed
  next
    case False
    let ?tail = "delimited_expr_tokens encode xs trailing"
    have parsed: "parse (encode x @ ?comma # ?tail) = Some (ast x, ?comma # ?tail)"
      by (rule Cons.prems(3); simp add: separator same)
    have whole: "delimited_expr_tokens encode (x # xs) trailing = encode x @ ?comma # ?tail"
      by (simp add: delimited_expr_tokens_def False)
    show ?thesis unfolding k whole
      using item parsed read by (simp add: separator same)
  qed
qed

lemma read_tuple_prefix:
  assumes nonempty: "inner \<noteq> []"
    and parsed: "whole (delimited_list (Suc (length inner)) (read_expr k tab True 0)) inner = Some es"
    and singleton: "\<And>x. es = [x] \<Longrightarrow> last inner = ty_sym '',''"
  shows "read_prefix (Suc k) tab records (Group Round inner # rest) =
    Some (expr_node (ETuple es),rest)"
proof -
  have shape: "(case es of [x] \<Rightarrow>
      Some ((if inner \<noteq> [] \<and> last inner = ty_sym '','' then expr_node (ETuple [x]) else x),rest)
      | _ \<Rightarrow> Some (expr_node (ETuple es),rest)) = Some (expr_node (ETuple es),rest)"
    using nonempty singleton by (cases es; simp split: list.splits)
  show ?thesis
  proof (cases inner)
    case Nil
    with nonempty show ?thesis by simp
  next
    case (Cons x xs)
    show ?thesis unfolding Cons
      using parsed[unfolded Cons] shape[unfolded Cons]
      by (subst read_prefix.simps(2); simp add: read_lit_def Let_def del: read_prefix.simps)
  qed
qed

lemma read_array_prefix:
  assumes parsed: "whole (delimited_list (Suc (length inner)) (read_expr k tab True 0)) inner = Some es"
  shows "read_prefix (Suc k) tab records (Group Square inner # rest) =
    Some (expr_node (EArray es),rest)"
  by (subst read_prefix.simps(2); simp add: parsed read_lit_def Let_def del: read_prefix.simps)

private lemma tuple_delimited:
  "tuple_argument_tokens (map f es) = delimited_expr_tokens f es (length es = 1)"
  by (cases es; simp add: tuple_argument_tokens_def delimited_expr_tokens_def)

private lemma tuple_reader_count:
  assumes "list_all (\<lambda>xs. xs \<noteq> []) xss"
  shows "length xss \<le> length (join_tokens (ty_sym '','') xss)"
  using assms
proof (induction xss)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  then have head: "1 \<le> length x" by (cases x; simp)
  have more: "length xs \<le> length (join_tokens (ty_sym '','') xs)" using Cons by simp
  show ?case using head more by (cases xs; simp)
qed

private lemma delimited_arguments_parse:
  fixes trailing :: bool
  assumes nonempty: "\<And>t. t \<in> set children \<Longrightarrow> encode t \<noteq> []"
    and bound: "\<And>t. t \<in> set children \<Longrightarrow> 4 * weight (encode t) + 2 \<le> fuel"
    and reads: "\<And>t. t \<in> set children \<Longrightarrow> parses_operand tab 0 (encode t) (ast t)"
  defines "ts \<equiv> delimited_expr_tokens encode children trailing"
  shows "whole (delimited_list (Suc (length ts)) (read_expr fuel tab True 0)) ts =
    Some (map ast children)"
proof -
  let ?comma = "ty_sym '',''"
  have parts: "list_all (\<lambda>xs. xs \<noteq> []) (map encode children)"
    using nonempty by (auto simp: list_all_iff)
  have count: "length children \<le> Suc (length ts)"
    using tuple_reader_count[OF parts] unfolding ts_def delimited_expr_tokens_def by simp
  have parses: "read_expr fuel tab True 0 (encode t @ rest) = Some (ast t,rest)"
    if member: "t \<in> set children" and delimited: "rest = [] \<or> ty_starts ?comma rest" for t rest
  proof -
    have stop: "operator_boundary 0 rest"
      using delimited by (cases rest; auto simp: ty_sym_def split: lexeme.splits lex_kind.splits)
    from reads[OF member, unfolded parses_operand_def, rule_format, OF bound[OF member] stop]
    show ?thesis .
  qed
  show ?thesis unfolding ts_def whole_def
    by (simp only: parse_delimited_expr_tokens[where parse="read_expr fuel tab True 0" and encode=encode and ast=ast and xs=children,
       OF count[unfolded ts_def] nonempty parses]
        option.case prod.case list.case)
qed

private lemma arguments_parse:
  assumes nonempty: "\<And>t. t \<in> set children \<Longrightarrow> encode t \<noteq> []"
    and bound: "\<And>t. t \<in> set children \<Longrightarrow> 4 * weight (encode t) + 2 \<le> fuel"
    and reads: "\<And>t. t \<in> set children \<Longrightarrow> parses_operand tab 0 (encode t) (ast t)"
  defines "ts \<equiv> tuple_argument_tokens (map encode children)"
  shows "whole (delimited_list (Suc (length ts)) (read_expr fuel tab True 0)) ts =
    Some (map ast children)"
  unfolding ts_def tuple_delimited
  by (rule delimited_arguments_parse[OF nonempty bound reads])

datatype binary_tree = Number nat | TypedNumber nat int_ty | StringValue "byte list" | ByteStringValue "byte list" | ByteValue byte | CharValue nat | UnitValue | BooleanValue bool | Variable string sym_id | PathValue expression_path
  | PanicValue "macro_string_literal option"
  | TupleValues "binary_tree list"
  | ArrayValues "binary_tree list"
  | UnaryValue uop binary_tree
  | BorrowValue mut binary_tree
  | InfixValue infix_form binary_tree binary_tree

abbreviation Binary where "Binary b l r \<equiv> InfixValue (OrdinaryInfix b) l r"

fun binary_tree_valid where
  "binary_tree_valid tab (Variable name i) =
     (printed_identifier name \<and> ty_ident name \<and> symbol tab name = Some i)"
| "binary_tree_valid tab (TupleValues es) = (es \<noteq> [] \<and> list_all (binary_tree_valid tab) es)"
| "binary_tree_valid tab (ArrayValues es) = list_all (binary_tree_valid tab) es"
| "binary_tree_valid tab (UnaryValue op e) = binary_tree_valid tab e"
| "binary_tree_valid tab (BorrowValue mode e) = binary_tree_valid tab e"
| "binary_tree_valid tab (InfixValue b l r) = (infix_supported b \<and> binary_tree_valid tab l \<and> binary_tree_valid tab r)"
| "binary_tree_valid _ (CharValue c) = unicode_scalar c"
| "binary_tree_valid tab (PathValue p) = expression_path_valid tab p"
| "binary_tree_valid tab (PanicValue m) = panic_literal_valid m"
| "binary_tree_valid _ _ = True"

fun binary_ast where
  "binary_ast (Number d) = expr_node (ELit (LInt (int d) None))"
| "binary_ast (TypedNumber d t) = expr_node (ELit (LInt (int d) (Some t)))"
| "binary_ast (StringValue bs) = expr_node (ELit (LStr bs))"
| "binary_ast (ByteStringValue bs) = expr_node (ELit (LByteStr bs))"
| "binary_ast (ByteValue b) = expr_node (ELit (LByte b))"
| "binary_ast (CharValue c) = expr_node (ELit (LChar c))"
| "binary_ast UnitValue = expr_node (ELit (LUnit))"
| "binary_ast (BooleanValue b) = expr_node (ELit (LBool b))"
| "binary_ast (Variable name i) = expr_node (EVar (Raw i))"
| "binary_ast (PathValue path) = expression_path_ast path"
| "binary_ast (PanicValue m) = expr_node (EPanic m)"
| "binary_ast (TupleValues es) = expr_node (ETuple (map binary_ast es))"
| "binary_ast (ArrayValues es) = expr_node (EArray (map binary_ast es))"
| "binary_ast (UnaryValue op e) = expr_node (EUnOp op (binary_ast e))"
| "binary_ast (BorrowValue mode e) = expr_node (EBorrow mode (binary_ast e))"
| "binary_ast (InfixValue op l r) = infix_ast op (binary_ast l) (binary_ast r)"

abbreviation digit_tok where
  "digit_tok d \<equiv> Atom LiteralTok (decimal_text d)"

abbreviation boolean_tok where
  "boolean_tok b \<equiv> Atom NameTok (literal_text (LBool b))"

definition lhs_precedence where
  "lhs_precedence op = (let p = precedence op in if p = 4 then Suc p else p)"

fun left_binding where
  "left_binding (OrdinaryInfix b) = lhs_precedence b"
| "left_binding (AssignmentInfix _) = 2"

private lemma infix_left_binding:
  "infix_strength op \<le> left_binding op" "2 \<le> left_binding op"
proof -
  have "infix_strength op \<le> left_binding op \<and> 2 \<le> left_binding op"
  proof (cases op)
    case (OrdinaryInfix b)
    show ?thesis unfolding OrdinaryInfix by (cases b; simp add: lhs_precedence_def)
  next
    case (AssignmentInfix m)
    then show ?thesis by simp
  qed
  then show "infix_strength op \<le> left_binding op" "2 \<le> left_binding op" by simp_all
qed

private lemma infix_below_unary: "infix_strength op < unary_precedence"
proof (cases op)
  case (OrdinaryInfix b)
  then show ?thesis by (cases b; simp add: unary_precedence_def)
next
  case (AssignmentInfix a)
  then show ?thesis by (simp add: unary_precedence_def)
qed

definition borrow_mode_tokens where
  "borrow_mode_tokens mode = (if mode = Mut then [Atom NameTok ''mut''] else [])"

fun binary_tokens where
  "binary_tokens p (Number d) = [digit_tok d]"
| "binary_tokens p (TypedNumber d t) = [Atom LiteralTok (literal_text (LInt (int d) (Some t)))]"
| "binary_tokens p (StringValue bs) = [Atom LiteralTok (literal_text (LStr bs))]"
| "binary_tokens p (ByteStringValue bs) = [Atom LiteralTok (literal_text (LByteStr bs))]"
| "binary_tokens p (ByteValue b) = [Atom LiteralTok (literal_text (LByte b))]"
| "binary_tokens p (CharValue c) = [Atom LiteralTok (literal_text (LChar c))]"
| "binary_tokens p UnitValue = [Group Round []]"
| "binary_tokens p (BooleanValue b) = [boolean_tok b]"
| "binary_tokens p (Variable name i) = [Atom NameTok name]"
| "binary_tokens p (PathValue path) = expression_path_tokens path"
| "binary_tokens p (PanicValue m) = panic_value_tokens m"
| "binary_tokens p (TupleValues es) = [Group Round (tuple_argument_tokens (map (binary_tokens 0) es))]"
| "binary_tokens p (ArrayValues es) = [Group Square (join_tokens (ty_sym '','') (map (binary_tokens 0) es))]"
| "binary_tokens p (UnaryValue op e) = (let ts = ty_sym (unary_text op) # binary_tokens unary_precedence e
     in if unary_precedence < p then [Group Round ts] else ts)"
| "binary_tokens p (BorrowValue mode e) =
    (let ts = ty_sym ''&'' # borrow_mode_tokens mode @ binary_tokens (Suc unary_precedence) e
     in if unary_precedence < p then [Group Round ts] else ts)"
| "binary_tokens p (InfixValue op l r) =
    (let ts = binary_tokens (left_binding op) l @ ty_sym (infix_spelling op) # binary_tokens (right_binding op) r
     in if infix_strength op < p then [Group Round ts] else ts)"

fun prefix_tokens where
  "prefix_tokens p (Number d) = [digit_tok d]"
| "prefix_tokens p (TypedNumber d t) = [Atom LiteralTok (literal_text (LInt (int d) (Some t)))]"
| "prefix_tokens p (StringValue bs) = [Atom LiteralTok (literal_text (LStr bs))]"
| "prefix_tokens p (ByteStringValue bs) = [Atom LiteralTok (literal_text (LByteStr bs))]"
| "prefix_tokens p (ByteValue b) = [Atom LiteralTok (literal_text (LByte b))]"
| "prefix_tokens p (CharValue c) = [Atom LiteralTok (literal_text (LChar c))]"
| "prefix_tokens p UnitValue = [Group Round []]"
| "prefix_tokens p (BooleanValue b) = [boolean_tok b]"
| "prefix_tokens p (Variable name i) = [Atom NameTok name]"
| "prefix_tokens p (PathValue path) = expression_path_tokens path"
| "prefix_tokens p (PanicValue m) = panic_value_tokens m"
| "prefix_tokens p (TupleValues es) = [Group Round (tuple_argument_tokens (map (binary_tokens 0) es))]"
| "prefix_tokens p (ArrayValues es) = [Group Square (join_tokens (ty_sym '','') (map (binary_tokens 0) es))]"
| "prefix_tokens p (UnaryValue op e) = (let ts = ty_sym (unary_text op) # binary_tokens unary_precedence e
     in if unary_precedence < p then [Group Round ts] else ts)"
| "prefix_tokens p (BorrowValue mode e) =
    (let ts = ty_sym ''&'' # borrow_mode_tokens mode @ binary_tokens (Suc unary_precedence) e
     in if unary_precedence < p then [Group Round ts] else ts)"
| "prefix_tokens p (InfixValue op l r) =
    (if infix_strength op < p then [Group Round (binary_tokens (left_binding op) l @ ty_sym (infix_spelling op) # binary_tokens (right_binding op) r)]
      else prefix_tokens (left_binding op) l)"

definition first_token where
  "first_token p t = hd (prefix_tokens p t)"

lemma prefix_tokens_nonempty [simp]: "prefix_tokens p t \<noteq> []"
  by (induction t arbitrary: p; simp add: Let_def panic_value_tokens_def)

fun first_ast where
  "first_ast p (Number d) = binary_ast (Number d)"
| "first_ast p (TypedNumber d t) = binary_ast (TypedNumber d t)"
| "first_ast p (StringValue bs) = binary_ast (StringValue bs)"
| "first_ast p (ByteStringValue bs) = binary_ast (ByteStringValue bs)"
| "first_ast p (ByteValue b) = binary_ast (ByteValue b)"
| "first_ast p (CharValue c) = binary_ast (CharValue c)"
| "first_ast p UnitValue = binary_ast (UnitValue)"
| "first_ast p (BooleanValue b) = binary_ast (BooleanValue b)"
| "first_ast p (Variable name i) = binary_ast (Variable name i)"
| "first_ast p (PathValue path) = binary_ast (PathValue path)"
| "first_ast p (PanicValue m) = binary_ast (PanicValue m)"
| "first_ast p (TupleValues es) = binary_ast (TupleValues es)"
| "first_ast p (ArrayValues es) = binary_ast (ArrayValues es)"
| "first_ast p (UnaryValue op e) = binary_ast (UnaryValue op e)"
| "first_ast p (BorrowValue mode e) = binary_ast (BorrowValue mode e)"
| "first_ast p (InfixValue op l r) =
    (if infix_strength op < p then binary_ast (InfixValue op l r) else first_ast (left_binding op) l)"

fun binary_spine where
  "binary_spine p (Number d) = []"
| "binary_spine p (TypedNumber d t) = []"
| "binary_spine p (StringValue bs) = []"
| "binary_spine p (ByteStringValue bs) = []"
| "binary_spine p (ByteValue b) = []"
| "binary_spine p (CharValue c) = []"
| "binary_spine p UnitValue = []"
| "binary_spine p (BooleanValue b) = []"
| "binary_spine p (Variable name i) = []"
| "binary_spine p (PathValue path) = []"
| "binary_spine p (PanicValue m) = []"
| "binary_spine p (TupleValues es) = []"
| "binary_spine p (ArrayValues es) = []"
| "binary_spine p (UnaryValue op e) = []"
| "binary_spine p (BorrowValue mode e) = []"
| "binary_spine p (InfixValue op l r) =
    (if infix_strength op < p then [] else binary_spine (left_binding op) l @
        [(op, binary_tokens (right_binding op) r, binary_ast r)])"

lemma tokens_split:
  "binary_tokens p t = prefix_tokens p t @ spine_tokens (binary_spine p t)"
proof (induction t arbitrary: p)
  case (InfixValue op l r)
  have append: "spine_tokens (xs @ ys) = spine_tokens xs @ spine_tokens ys" for xs ys
    by (induction xs; auto split: prod.splits)
  show ?case by (cases "infix_strength op < p"; simp add: Let_def panic_value_tokens_def InfixValue.IH append ty_sym_def)
qed simp_all

lemma binary_tokens_nonempty [simp]: "binary_tokens p t \<noteq> []"
  by (simp only: tokens_split append_is_Nil_conv; simp)

lemma binary_tokens_head:
  "binary_tokens p t @ rest = first_token p t # (tl (prefix_tokens p t) @ spine_tokens (binary_spine p t) @ rest)"
  unfolding first_token_def tokens_split
  using prefix_tokens_nonempty[of p t] by (cases "prefix_tokens p t"; simp)

lemma ast_split:
  "binary_ast t = foldl (\<lambda>l (op,ts,r). infix_ast op l r) (first_ast p t) (binary_spine p t)"
  by (induction t arbitrary: p; simp)

lemma spine_minimum:
  "list_all (\<lambda>x. p \<le> infix_strength (fst x)) (binary_spine p t)"
proof (induction t arbitrary: p)
  case (InfixValue op l r)
  have lower: "p \<le> left_binding op" if "p \<le> infix_strength op"
    using that infix_left_binding(1) by (rule order_trans)
  have left: "list_all (\<lambda>x. p \<le> infix_strength (fst x)) (binary_spine (left_binding op) l)"
    if "p \<le> infix_strength op"
    using InfixValue.IH(1)[of "left_binding op"] lower[OF that]
    by (fastforce simp: list_all_iff split: prod.splits intro: order_trans)
  show ?case
  proof (cases "infix_strength op < p")
    case False
    then have le: "p \<le> infix_strength op" by simp
    show ?thesis using left[OF le] False by (simp add: list_all_append)
  qed simp_all

qed simp_all

lemma precedence_max: "precedence b \<le> 10" by (cases b) simp_all

lemma descending_append:
  assumes "descending p bs" "infix_strength op < p"
    "list_all (\<lambda>(c,us,e). infix_strength op < right_binding c) bs"
  shows "descending p (bs @ [(op,ts,r)])"
  using assms by (induction bs arbitrary: p; auto split: prod.splits)

lemma spine_order: "descending 11 (binary_spine p t)"
proof (induction t arbitrary: p)
  case (InfixValue op l r)
  let ?xs = "binary_spine (left_binding op) l"
  have min: "list_all (\<lambda>(c,us,e). infix_strength (op) < right_binding c) ?xs"
    unfolding list_all_iff
  proof (intro ballI)
    fix x assume x: "x \<in> set ?xs"
    obtain c us e where x_shape: "x = (c,us,e)" by (cases x; auto)
    have min_x: "left_binding op \<le> infix_strength (fst x)"
      by (rule bspec[OF spine_minimum[of "left_binding op" l, unfolded list_all_iff] x])
    have lower: "left_binding op \<le> infix_strength c" using min_x unfolding x_shape by simp
    have below: "infix_strength op < right_binding c"
    proof (cases c)
      case (OrdinaryInfix b)
      then show ?thesis using lower infix_left_binding(1)[of op] by simp
    next
      case (AssignmentInfix opt)
      have "2 \<le> left_binding op" by (rule infix_left_binding(2))
      with lower show ?thesis unfolding AssignmentInfix by simp
    qed
    show "(\<lambda>(c,us,e). infix_strength op < right_binding c) x" unfolding x_shape
      using below by simp
  qed
  have strict: "infix_strength op < 11"
  proof (cases op)
    case (OrdinaryInfix b)
    then show ?thesis using precedence_max[of b] by simp
  next
    case (AssignmentInfix m)
    then show ?thesis by simp
  qed

  have joined: "descending 11 (?xs @ [(op,binary_tokens (right_binding op) r,binary_ast r)])"
    by (rule descending_append[OF InfixValue.IH(1)[of "left_binding op"] strict min])
  show ?case using joined by simp
qed simp_all

lemma operator_not_comma [simp]: "fst (write_operator op) \<noteq> '',''" "'','' \<noteq> fst (write_operator op)"
  by (cases op; simp)+


private lemma infix_not_comma [simp]:
  "infix_spelling op \<noteq> '',''"
proof (cases op)
  case (OrdinaryInfix b)
  then show ?thesis by simp
next
  case (AssignmentInfix opt)
  show ?thesis
  proof (cases opt)
    case None
    show ?thesis unfolding AssignmentInfix None by simp
  next
    case (Some b)
    show ?thesis unfolding AssignmentInfix Some by (cases b; simp)
  qed
qed

private lemma comma_not_infix [simp]: "'','' \<noteq> infix_spelling op"
  using infix_not_comma[of op] by (simp add: eq_commute)

private lemma unary_not_comma: "unary_text op \<noteq> '',''" "'','' \<noteq> unary_text op"
  by (cases op; simp)+

private lemma no_comma_in_expression_path [simp]:
  "Atom PunctTok '','' \<notin> set (expression_path_tokens p)"
  using expression_path_other_punctuation[of "'',''" p] by (simp add: ty_sym_def)

lemma tokens_no_comma:
  "ty_sym '','' \<notin> set (binary_tokens p t)"
  by (induction t arbitrary: p; auto simp: panic_value_tokens_def token_name_def Let_def unary_not_comma borrow_mode_tokens_def ty_sym_def split: if_splits)

definition prefix_ready where
  "prefix_ready tab p t =
    (\<forall>n rest. 4 * weight (prefix_tokens p t) \<le> n \<longrightarrow> operand_prefix_boundary rest \<longrightarrow>
      read_prefix n tab True (prefix_tokens p t @ rest) = Some (first_ast p t, rest))"

definition spine_ready where
  "spine_ready tab p t =
    list_all (\<lambda>(op,ts,r). infix_supported op \<and> parses_operand tab (right_binding op) ts r) (binary_spine p t)"

lemma operator_prefix_safe:
  "operator_boundary p rest \<Longrightarrow> operand_prefix_boundary rest"
  by (cases rest; auto simp: operand_prefix_boundary_def split: lexeme.splits lex_kind.splits)

lemma spine_prefix_safe:
  assumes "operator_boundary p rest" "list_all (\<lambda>(op,ts,e). infix_supported op) ops"
  shows "operand_prefix_boundary (spine_tokens ops @ rest)"
proof (cases ops)
  case Nil
  then show ?thesis using operator_prefix_safe[OF assms(1)] by simp
next
  case (Cons a more)
  obtain op ts e where a: "a = (op,ts,e)" by (cases a) auto
  have valid: "infix_supported op" using assms(2) unfolding Cons a by simp
  have token: "read_operator (infix_spelling op) \<noteq> None \<or> infix_spelling op \<in> assignment_tokens"
  proof (cases op)
    case (OrdinaryInfix b)
    then show ?thesis using read_write_operator[of b] by simp
  next
    case (AssignmentInfix opt)
    have allowed: "infix_spelling op \<in> assignment_tokens"
      using valid unfolding AssignmentInfix by (cases opt; simp add: assignment_tokens_def)
    then show ?thesis by blast
  qed
  show ?thesis unfolding Cons a spine_tokens.simps append_Cons ty_sym_def
    using token by (auto simp: operand_prefix_boundary_def)
qed

lemma expr_from_parts:
  assumes prefix: "prefix_ready tab p t" and spine: "spine_ready tab p t"
  shows "parses_operand tab p (binary_tokens p t) (binary_ast t)"
  unfolding parses_operand_def
proof (intro allI impI)
  fix n rest
  assume budget: "4 * weight (binary_tokens p t) + 2 \<le> n" and stop: "operator_boundary p rest"
  let ?h = "prefix_tokens p t"
  let ?bs = "binary_spine p t"
  let ?ts = "spine_tokens ?bs"
  obtain k where fuel: "n = Suc k" using budget by (cases n) auto
  have total: "4 * (weight ?h + weight ?ts) + 2 \<le> Suc k"
    using budget by (simp add: tokens_split fuel)
  have head_budget: "4 * weight ?h \<le> k" using total by arith
  have tail_budget: "4 * weight ?ts + 1 \<le> k" using total by arith
  have support: "list_all (\<lambda>(op,ts,e). infix_supported op) ?bs"
    using spine unfolding spine_ready_def list_all_iff by (auto split: prod.splits)
  have head: "read_prefix k tab True (?h @ ?ts @ rest) = Some (first_ast p t, ?ts @ rest)"
    using prefix[unfolded prefix_ready_def, rule_format, OF head_budget spine_prefix_safe[OF stop support]] .
  have ready: "list_all (\<lambda>(op,ts,r). infix_supported op \<and> p \<le> infix_strength op \<and> parses_operand tab (right_binding op) ts r) ?bs"
    using spine[unfolded spine_ready_def] spine_minimum[of p t] by (auto simp: list_all_iff split: prod.splits)
  have tail: "read_suffix k tab True p (first_ast p t) (?ts @ rest) = Some (binary_ast t, rest)"
    using parse_spine[OF ready spine_order stop tail_budget, of "first_ast p t"] by (simp only: ast_split[symmetric])
  show "read_expr n tab True p (binary_tokens p t @ rest) = Some (binary_ast t, rest)"
    unfolding fuel tokens_split
    by (subst read_expr.simps(2); simp only: append_assoc head tail Option.bind.simps prod.case)
qed

lemma read_unary_prefix:
  assumes "read_expr n tab records unary_precedence tokens = Some (operand,rest)"
  shows "read_prefix (Suc n) tab records (ty_sym (unary_text op) # tokens) =
     Some (expr_node (EUnOp op operand),rest)"
  using assms by (cases op; subst read_prefix.simps(2);
      simp add: Let_def ty_sym_def read_lit_def del: read_expr.simps read_prefix.simps)

lemma decimal_prefix:
  assumes "4 \<le> n"
  shows "read_prefix n tab True (digit_tok d # rest) = Some (binary_ast (Number d), rest)"
  using assms by (cases n; simp add: read_decimal del: decimal_text.simps)

lemma literal_prefix:
  assumes "4 \<le> n" and "read_lit tok = Some lit"
  shows "read_prefix n tab True (tok # rest) = Some (expr_node (ELit lit), rest)"
  using assms by (cases n; simp del: read_lit_def)

lemma grouped_prefix:
  assumes inner: "read_expr n tab True 0 ts = Some (e, [])"
    and nonempty: "ts \<noteq> []" and comma: "last ts \<noteq> ty_sym '',''"
  shows "read_prefix (Suc n) tab True (Group Round ts # rest) = Some (e, rest)"
  using assms by (cases ts; subst read_prefix.simps(2);
      simp add: read_lit_def whole_def Let_def del: read_expr.simps)

private lemma operator_read_precision:
  assumes "read_operator s = Some (op,p)"
  shows "p = precedence op"
proof -
  from assms have "(s,(op,p)) \<in> set operators"
    unfolding read_operator_def by (rule map_of_SomeD)
  then obtain b where "(s,(op,p)) = (case write_operator b of (s,p) \<Rightarrow> (s,(b,p)))"
    unfolding operators_def set_map image_def Let_def mem_Collect_eq by blast
  then show ?thesis by (cases "write_operator b"; simp)
qed

private lemma unary_operand_boundary:
  assumes "operand_prefix_boundary rest"
  shows "operator_boundary unary_precedence rest"
proof -
  have strength: "q < unary_precedence" if "read_operator s = Some (b,q)" for s b q
    using operator_read_precision[OF that] precedence_max[of b] by (simp add: unary_precedence_def)
  from assms show ?thesis unfolding operand_prefix_boundary_def
    by (auto simp: unary_precedence_def split: option.splits prod.splits dest: strength[unfolded unary_precedence_def])
qed

private lemma read_grouped_operand:
  assumes inner: "parses_operand tab 0 ts e" "ts \<noteq> []" "last ts \<noteq> ty_sym '',''"
    and bounds: "4 * weight [Group Round ts] \<le> n"
  shows "read_prefix n tab True (Group Round ts # rest) = Some (e,rest)"
proof -
  have budget: "4 * Suc (weight ts) \<le> n" using bounds by (simp add: weight_def)
  obtain k where n: "n = Suc k" using budget by (cases n; auto)
  have needed: "4 * weight ts + 2 \<le> k" using budget unfolding n by arith
  have "read_expr k tab True 0 (ts @ []) = Some (e,[])"
    by (rule inner(1)[unfolded parses_operand_def, rule_format, OF needed]; simp)
  then show ?thesis unfolding n by (simp only: append_Nil2 grouped_prefix[OF _ inner(2,3)])
qed

private lemma read_borrow_prefix:
  assumes "take_mut tokens = (m,body)"
    "read_expr n tab records unary_precedence body = Some (operand,rest)"
  shows "read_prefix (Suc n) tab records (ty_sym ''&'' # tokens) =
    Some (expr_node (EBorrow m operand),rest)"
  using assms by (subst read_prefix.simps(2);
      simp add: Let_def ty_sym_def read_lit_def del: read_expr.simps read_prefix.simps)

private lemma spine_above_operators:
  assumes "unary_precedence \<le> p"
  shows "binary_spine p t = []"
proof (cases t)
  case (InfixValue op l r)
  have "infix_strength op < unary_precedence" by (rule infix_below_unary)
  then show ?thesis using assms unfolding InfixValue by simp
qed simp_all

private lemma high_precedence_prefix:
  assumes "unary_precedence \<le> p"
  shows "binary_tokens p t = prefix_tokens p t" "first_ast p t = binary_ast t"
  using tokens_split[of p t] ast_split[of t p] spine_above_operators[OF assms]
  by simp_all

private lemma high_first_is_not_mut:
  assumes "binary_tree_valid tab t"
  shows "hd (binary_tokens (Suc unary_precedence) t) \<noteq> Atom NameTok ''mut''"
  using assms
proof (cases t)
  case (InfixValue op l r)
  have bound: "infix_strength op < unary_precedence" by (rule infix_below_unary)
  then show ?thesis by (simp add: InfixValue)
next
  case (Variable name i)
  then show ?thesis using assms by (simp add: ty_ident_def)
next
  case (PathValue path)
  have ready: "expression_path_valid tab path" using assms unfolding PathValue by simp
  from expression_path_first_token[OF ready] show ?thesis unfolding PathValue
    by (auto simp: panic_value_tokens_def token_name_def ty_ident_def ty_sym_def)
qed (simp_all add: panic_value_tokens_def token_name_def Let_def)

private lemma read_borrow_tail:
  assumes ready: "prefix_ready tab (Suc unary_precedence) e"
  shows "parses_operand tab unary_precedence (binary_tokens (Suc unary_precedence) e) (binary_ast e)"
  unfolding parses_operand_def
proof (intro allI impI)
  fix n rest
  assume enough: "4 * weight (binary_tokens (Suc unary_precedence) e) + 2 \<le> n"
    and stop: "operator_boundary unary_precedence rest"
  obtain k where n: "n = Suc k" using enough by (cases n; auto)
  have prec: "unary_precedence \<le> Suc unary_precedence" by simp
  have budget: "4 * weight (prefix_tokens (Suc unary_precedence) e) \<le> k"
    using enough unfolding high_precedence_prefix(1)[OF prec, of e] n by arith
  have exact: "read_prefix k tab True (binary_tokens (Suc unary_precedence) e @ rest) =
      Some (binary_ast e,rest)"
    using ready[unfolded prefix_ready_def, rule_format, OF budget operator_prefix_safe[OF stop]]
    by (simp only: high_precedence_prefix[OF prec, of e])
  show "read_expr n tab True unary_precedence (binary_tokens (Suc unary_precedence) e @ rest) =
    Some (binary_ast e, rest)"
    unfolding n by (simp only: read_expr.simps(2) exact Option.bind.simps prod.case operator_stop[OF stop])
qed

lemma binary_parses:
  assumes "binary_tree_valid tab t"
  shows "(\<forall>p. prefix_ready tab p t) \<and> (\<forall>p. spine_ready tab p t)"
  using assms
proof (induction t)
  case (Number d)
  then show ?case by (simp add: prefix_ready_def spine_ready_def decimal_prefix del: decimal_text.simps)
next
  case (TypedNumber d t)
  show ?case by (simp add: prefix_ready_def spine_ready_def literal_prefix[OF _ read_printed_typed_decimal]
      del: read_prefix.simps literal_text.simps)
next
  case (StringValue bs)
  then show ?case by (simp add: prefix_ready_def spine_ready_def literal_prefix[OF _ read_printed_string]
      del: read_prefix.simps literal_text.simps)
next
  case (ByteStringValue bs)
  then show ?case by (simp add: prefix_ready_def spine_ready_def literal_prefix[OF _ read_printed_byte_string]
      del: read_prefix.simps literal_text.simps)
next
  case (ByteValue b)
  then show ?case by (simp add: prefix_ready_def spine_ready_def literal_prefix[OF _ read_printed_byte]
      del: read_prefix.simps literal_text.simps)
next
  case UnitValue
  have unit: "read_lit (Group Round []) = Some LUnit" by (simp add: read_lit_def)
  show ?case by (simp add: prefix_ready_def spine_ready_def literal_prefix[OF _ unit] del: read_prefix.simps literal_text.simps)
next
  case (BooleanValue b)
  have boolean: "read_lit (boolean_tok b) = Some (LBool b)" by (cases b; simp add: read_lit_def)
  show ?case using literal_prefix[OF _ boolean]
    by (simp add: prefix_ready_def spine_ready_def del: read_prefix.simps literal_text.simps)
next
  case (Variable name i)
  have decl: "ty_ident name" and found: "symbol tab name = Some i" using Variable.prems by simp_all
  have exact: "read_prefix k tab True (Atom NameTok name # rs) = Some (expr_node (EVar (Raw i)), rs)"
      if "4 \<le> k" and safe: "operand_prefix_boundary rs" for k rs
  proof -
    from that obtain fuel where "k = Suc fuel" by (cases k; auto)
    then show ?thesis by (simp only: read_variable_prefix[OF decl found safe])
  qed
  show ?case by (simp add: prefix_ready_def spine_ready_def exact)
next
  case (TupleValues es)
  let ?t = "TupleValues es"
  let ?ts = "tuple_argument_tokens (map (binary_tokens 0) es)"
  have valid: "list_all (binary_tree_valid tab) es" and nonempty: "es \<noteq> []"
    using TupleValues.prems by simp_all
  have field: "parses_operand tab 0 (binary_tokens 0 e) (binary_ast e)" if member: "e \<in> set es" for e
  proof -
    have "binary_tree_valid tab e" using member valid by (simp add: list_all_iff)
    then show ?thesis using TupleValues.IH[OF member] by (blast intro: expr_from_parts)
  qed
  have parts: "binary_tokens 0 e \<noteq> []" for e
    by (rule binary_tokens_nonempty)
  have n: "?ts \<noteq> []" using nonempty parts unfolding tuple_argument_tokens_def
    by (cases es; simp)
  have singleton: "map binary_ast es = [x] \<Longrightarrow> last ?ts = ty_sym '',''" for x
  proof -
    assume "map binary_ast es = [x]"
    then have "length (map binary_ast es) = length [x]" by simp
    then have "length es = 1" by simp
    then show ?thesis by (simp add: tuple_argument_tokens_def)
  qed
  have head: "prefix_ready tab p ?t" for p
    unfolding prefix_ready_def
  proof (intro allI impI)
    fix n rest
    assume enough: "4 * weight (prefix_tokens p ?t) \<le> n" and safe: "operand_prefix_boundary rest"
    have count: "weight (prefix_tokens p ?t) = Suc (weight ?ts)"
      by (simp add: weight_def)
    obtain k where fuel: "n = Suc k" using enough count by (cases n; auto)
    have bound: "4 * weight (binary_tokens 0 e) + 2 \<le> k" if member: "e \<in> set es" for e
    proof -
      have "binary_tokens 0 e \<in> set (map (binary_tokens 0) es)" using member by simp
      from weight_join_contains[OF this, where sep="ty_sym '',''"] have "weight (binary_tokens 0 e) \<le> weight ?ts"
        by (simp add: tuple_argument_tokens_def)
      then show ?thesis using enough unfolding count fuel by arith
    qed
    have read: "whole (delimited_list (Suc (length ?ts)) (read_expr k tab True 0)) ?ts = Some (map binary_ast es)"
      by (rule arguments_parse[OF _ bound field]; simp add: parts)
    show "read_prefix n tab True (prefix_tokens p ?t @ rest) = Some (first_ast p ?t, rest)"
      by (simp only: fuel prefix_tokens.simps first_ast.simps binary_ast.simps append_Cons append_Nil read_tuple_prefix[OF n read singleton])
  qed
  show ?case using head by (simp add: spine_ready_def)
next
  case (ArrayValues es)
  let ?t = "ArrayValues es"
  let ?ts = "join_tokens (ty_sym '','') (map (binary_tokens 0) es)"
  have valid: "list_all (binary_tree_valid tab) es" using ArrayValues.prems by simp
  have field: "parses_operand tab 0 (binary_tokens 0 e) (binary_ast e)" if member: "e \<in> set es" for e
  proof -
    have "binary_tree_valid tab e" using member valid by (simp add: list_all_iff)
    then show ?thesis using ArrayValues.IH[OF member] by (blast intro: expr_from_parts)
  qed
  have parts: "binary_tokens 0 e \<noteq> []" for e
    by (rule binary_tokens_nonempty)
  have head: "prefix_ready tab p ?t" for p
    unfolding prefix_ready_def
  proof (intro allI impI)
    fix n rest
    assume enough: "4 * weight (prefix_tokens p ?t) \<le> n" and safe: "operand_prefix_boundary rest"
    have count: "weight (prefix_tokens p ?t) = Suc (weight ?ts)"
      by (simp add: weight_def)
    obtain k where fuel: "n = Suc k" using enough count by (cases n; auto)
    have bound: "4 * weight (binary_tokens 0 e) + 2 \<le> k" if member: "e \<in> set es" for e
    proof -
      have "binary_tokens 0 e \<in> set (map (binary_tokens 0) es)" using member by simp
      from weight_join_contains[OF this, where sep="ty_sym '',''"] have "weight (binary_tokens 0 e) \<le> weight ?ts" .
      then show ?thesis using enough unfolding count fuel by arith
    qed
    have read: "whole (delimited_list (Suc (length ?ts)) (read_expr k tab True 0)) ?ts = Some (map binary_ast es)"
      using delimited_arguments_parse[where trailing=False, OF _ bound field]
      by (simp add: delimited_expr_tokens_def parts)
    show "read_prefix n tab True (prefix_tokens p ?t @ rest) = Some (first_ast p ?t, rest)"
      by (simp only: fuel prefix_tokens.simps first_ast.simps binary_ast.simps append_Cons append_Nil read_array_prefix[OF read])
  qed
  show ?case using head by (simp add: spine_ready_def)
next
  case (UnaryValue op e)
  let ?t = "UnaryValue op e"
  let ?operand = "binary_tokens unary_precedence e"
  let ?raw = "ty_sym (unary_text op) # ?operand"
  have valid: "binary_tree_valid tab e" using UnaryValue.prems by simp
  have child: "parses_operand tab unary_precedence ?operand (binary_ast e)"
    using UnaryValue.IH[OF valid] by (blast intro: expr_from_parts)
  have ast: "binary_ast ?t = expr_node (EUnOp op (binary_ast e))" by simp
  have main: "read_prefix n tab True (?raw @ rest) = Some (binary_ast ?t,rest)"
    if budget: "4 * weight ?raw \<le> n" and stop: "operand_prefix_boundary rest" for n rest
  proof -
    obtain k where n: "n = Suc k" using budget by (cases n; simp add: ty_sym_def)
    have enough: "4 * weight ?operand + 2 \<le> k"
      using budget unfolding n by (simp add: ty_sym_def; arith)
    have result: "read_expr k tab True unary_precedence (?operand @ rest) = Some (binary_ast e,rest)"
      by (rule child[unfolded parses_operand_def, rule_format, OF enough unary_operand_boundary[OF stop]])
    show ?thesis by (simp only: n append_Cons ast read_unary_prefix[OF result])
  qed
  have unbracketed: "prefix_ready tab p ?t" if "p \<le> unary_precedence" for p
  proof -
    have low: "\<not> unary_precedence < p" using that by simp
    have layout: "prefix_tokens p ?t = ?raw"
      by (simp only: prefix_tokens.simps Let_def if_not_P[OF low])
    show ?thesis unfolding prefix_ready_def layout first_ast.simps
      by (intro allI impI; rule main)
  qed
  have head0: "prefix_ready tab 0 ?t" by (rule unbracketed; simp)
  have spine0: "spine_ready tab 0 ?t" by (simp add: spine_ready_def)
  have plain: "parses_operand tab 0 ?raw (binary_ast ?t)"
    using expr_from_parts[OF head0 spine0] by (simp add: Let_def)
  have grouped: "prefix_ready tab p ?t" if high: "unary_precedence < p" for p
  proof -
    have nonempty: "?raw \<noteq> []" by simp
    have last: "last ?raw = last ?operand"
      using binary_tokens_nonempty[of unary_precedence e] by (cases ?operand; simp)
    have comma: "last ?raw \<noteq> ty_sym '',''"
    proof
      assume eq: "last ?raw = ty_sym '',''"
      have member: "last ?operand \<in> set ?operand"
        by (rule last_in_set[OF binary_tokens_nonempty])
      have "ty_sym '','' \<in> set ?operand" using member[folded last, unfolded eq] .
      from this tokens_no_comma[of unary_precedence e] show False by contradiction
    qed
    have first: "prefix_tokens p ?t = [Group Round ?raw]" using high by (simp add: Let_def)
    show ?thesis unfolding prefix_ready_def first first_ast.simps
      by (simp only: append_Cons append_Nil; blast intro: read_grouped_operand[OF plain nonempty comma])
  qed
  have ready: "prefix_ready tab p ?t" for p
    by (cases "unary_precedence < p"; use unbracketed[of p] grouped[of p] in auto)
  show ?case using ready by (simp add: spine_ready_def)
next
  case (BorrowValue mode e)
  let ?t = "BorrowValue mode e"
  let ?operand = "binary_tokens (Suc unary_precedence) e"
  let ?raw = "ty_sym ''&'' # borrow_mode_tokens mode @ ?operand"
  have valid: "binary_tree_valid tab e" using BorrowValue.prems by simp
  have child_ready: "prefix_ready tab (Suc unary_precedence) e" using BorrowValue.IH[OF valid] by blast
  have child: "parses_operand tab unary_precedence ?operand (binary_ast e)"
    using child_ready by (rule read_borrow_tail)
  have mode: "take_mut (borrow_mode_tokens mode @ ?operand @ rest) = (mode,?operand @ rest)" for rest
  proof (cases mode)
    case Mut
    then show ?thesis by (simp add: borrow_mode_tokens_def)
  next
    case Shared
    have nonempty: "?operand \<noteq> []" by simp
    obtain x more where shape: "?operand = x # more" using nonempty by (cases ?operand; auto)
    have not_mut: "x \<noteq> Atom NameTok ''mut''"
      using high_first_is_not_mut[OF valid] unfolding shape by simp
    have result: "take_mut (x # (more @ rest)) = (Shared,x # (more @ rest))"
    proof (cases x)
      case (Atom kind word)
      then show ?thesis using not_mut by (cases kind; simp)
    next
      case (Group d args)
      then show ?thesis by simp
    qed
    show ?thesis unfolding Shared borrow_mode_tokens_def shape using result by simp
  qed
  have ast: "binary_ast ?t = expr_node (EBorrow mode (binary_ast e))" by simp
  have main: "read_prefix n tab True (?raw @ rest) = Some (binary_ast ?t,rest)"
    if budget: "4 * weight ?raw \<le> n" and stop: "operand_prefix_boundary rest" for n rest
  proof -
    obtain k where n: "n = Suc k" using budget by (cases n; simp add: ty_sym_def)
    have enough: "4 * weight ?operand + 2 \<le> k"
      using budget unfolding n by (simp add: ty_sym_def; arith)
    have result: "read_expr k tab True unary_precedence (?operand @ rest) = Some (binary_ast e,rest)"
      by (rule child[unfolded parses_operand_def, rule_format, OF enough unary_operand_boundary[OF stop]])
    show ?thesis by (simp only: n append_Cons append_assoc ast read_borrow_prefix[OF mode result])
  qed
  have ungrouped: "prefix_ready tab p ?t" if "p \<le> unary_precedence" for p
  proof -
    have low: "\<not> unary_precedence < p" using that by simp
    have layout: "prefix_tokens p ?t = ?raw" by (simp only: prefix_tokens.simps Let_def if_not_P[OF low])
    show ?thesis unfolding prefix_ready_def layout first_ast.simps
      by (intro allI impI; rule main)
  qed
  have head0: "prefix_ready tab 0 ?t" by (rule ungrouped; simp)
  have spine0: "spine_ready tab 0 ?t" by (simp add: spine_ready_def)
  have plain: "parses_operand tab 0 ?raw (binary_ast ?t)"
    using expr_from_parts[OF head0 spine0] by (simp add: Let_def)
  have grouped: "prefix_ready tab p ?t" if high: "unary_precedence < p" for p
  proof -
    have nonempty: "?raw \<noteq> []" by simp
    have last: "last ?raw = last ?operand" by simp
    have comma: "last ?raw \<noteq> ty_sym '',''"
    proof
      assume eq: "last ?raw = ty_sym '',''"
      have member: "last ?operand \<in> set ?operand" by (rule last_in_set[OF binary_tokens_nonempty])
      have "ty_sym '','' \<in> set ?operand" using member[folded last, unfolded eq] .
      from this tokens_no_comma[of "Suc unary_precedence" e] show False by contradiction
    qed
    have first: "prefix_tokens p ?t = [Group Round ?raw]" using high by (simp add: Let_def)
    show ?thesis unfolding prefix_ready_def first first_ast.simps
      by (simp only: append_Cons append_Nil; blast intro: read_grouped_operand[OF plain nonempty comma])
  qed
  have ready: "prefix_ready tab p ?t" for p
    by (cases "unary_precedence < p"; use ungrouped[of p] grouped[of p] in auto)
  show ?case using ready by (simp add: spine_ready_def)
next
  case (InfixValue op l r)
  let ?t = "InfixValue op l r"
  let ?q = "infix_strength op"
  have good: "binary_tree_valid tab l" "binary_tree_valid tab r" and op: "infix_supported op" using InfixValue.prems by simp_all
  have rhs: "parses_operand tab (right_binding op) (binary_tokens (right_binding op) r) (binary_ast r)"
    using InfixValue.IH(2)[OF good(2)] by (blast intro: expr_from_parts)
  have all_spines: "spine_ready tab p ?t" for p
    using InfixValue.IH(1)[OF good(1)] rhs op by (auto simp: spine_ready_def list_all_append)
  have lhs: "prefix_ready tab (left_binding op) l" using InfixValue.IH(1)[OF good(1)] by blast
  have original_head: "prefix_ready tab p ?t" if "p \<le> ?q" for p
    using lhs that by (simp add: prefix_ready_def)
  have ungrouped: "parses_operand tab 0 (binary_tokens 0 ?t) (binary_ast ?t)"
    by (intro expr_from_parts original_head all_spines) simp
  have grouped: "prefix_ready tab p ?t" if high: "?q < p" for p
    unfolding prefix_ready_def
  proof (intro allI impI)
    fix n rest
    assume enough: "4 * weight (prefix_tokens p ?t) \<le> n" and safe: "operand_prefix_boundary rest"
    let ?ts = "binary_tokens 0 ?t"
    obtain k where fuel: "n = Suc k" using enough high by (cases n; simp add: Let_def)
    have first: "prefix_tokens p ?t = [Group Round ?ts]" using high by (simp add: Let_def)
    have count: "weight (prefix_tokens p ?t) = 1 + weight ?ts" using first by (simp add: weight_def)
    have needed: "4 * weight ?ts + 2 \<le> k" using enough unfolding fuel count by arith
    have read: "read_expr k tab True 0 ?ts = Some (binary_ast ?t, [])"
      using ungrouped[unfolded parses_operand_def, rule_format, OF needed, of "[]"] by simp
    have nonempty: "?ts \<noteq> []" by (simp add: ty_sym_def)
    have comma: "last ?ts \<noteq> ty_sym '',''"
      using tokens_no_comma[of 0 ?t] last_in_set[OF nonempty] by metis
    show "read_prefix n tab True (prefix_tokens p ?t @ rest) = Some (first_ast p ?t, rest)"
      using grouped_prefix[OF read nonempty comma, of rest] high
      by (simp add: fuel first del: read_prefix.simps)
  qed
  show ?case using original_head grouped all_spines leI by blast
next
  case (CharValue c)
  then have scalar: "unicode_scalar c" by simp
  show ?case by (simp add: prefix_ready_def spine_ready_def literal_prefix[OF _ read_printed_character[OF scalar]]
      del: read_prefix.simps literal_text.simps)
next
  case (PathValue path)
  have ready: "expression_path_valid tab path" using PathValue.prems by simp
  have head: "read_prefix k tab True (expression_path_tokens path @ rest) =
      Some (expression_path_ast path, rest)"
     if count: "4 * weight (expression_path_tokens path) \<le> k" and edge: "operand_prefix_boundary rest" for k rest
  proof -
    obtain t ts where tokens: "expression_path_tokens path = t # ts"
      using expression_path_nonempty[of path] by (cases "expression_path_tokens path"; auto)
    have "0 < weight (expression_path_tokens path)" unfolding tokens by (cases t; simp_all)
    with count obtain fuel where "k = Suc fuel" by (cases k; auto)
    then show ?thesis by (simp only: read_expression_path_prefix[OF ready edge])
  qed
  show ?case by (simp add: prefix_ready_def spine_ready_def head del: read_prefix.simps)
next
  case (PanicValue m)
  have valid: "panic_literal_valid m" using PanicValue.prems by simp
  have head: "read_prefix n tab True (panic_value_tokens m @ rest) = Some (expr_node (EPanic m),rest)"
    if count: "4 * weight (panic_value_tokens m) \<le> n" for n rest
  proof -
    have nonzero: "0 < weight (panic_value_tokens m)"
      by (simp only: panic_value_tokens_def token_name_def weight_nil_cons ty_node_count.simps; simp)
    have positive: "0 < 4 * weight (panic_value_tokens m)" using nonzero by simp
    have n_pos: "0 < n" by (rule less_le_trans[OF positive count])
    obtain k where n: "n = Suc k" using n_pos by (cases n; auto)
    show ?thesis unfolding n by (rule read_panic_prefix[OF valid])
  qed
  show ?case by (simp add: prefix_ready_def spine_ready_def head del: read_prefix.simps)

qed

lemma read_binary_tokens:
  assumes valid: "binary_tree_valid tab t"
      and budget: "4 * weight (binary_tokens p t) + 2 \<le> k" and stop: "operator_boundary p rest"
  shows "read_expr k tab True p (binary_tokens p t @ rest) = Some (binary_ast t, rest)"
proof -
  have "parses_operand tab p (binary_tokens p t) (binary_ast t)"
    by (intro expr_from_parts; use binary_parses[OF valid] in blast)
  from this[unfolded parses_operand_def, rule_format, OF budget stop] show ?thesis .
qed

lemma scans_as_digit: "scans_as 1 (decimal_text d) [digit_tok d]"
  by (simp add: scans_as_def scan_decimal del: lx_scan.simps decimal_text.simps)

lemma scans_as_round:
  assumes tokens: "scans_as steps text ts"
  shows "scans_as (steps + 2) (''('' @ text @ '')'') [Group Round ts]"
  unfolding scans_as_def
proof (intro allI impI)
  fix n c s a st
  assume "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  have inner: "lx_scan (steps + Suc n) (text @ CHR '')'' # c # s) [] ((Round, a) # st) =
      lx_scan (Suc n) (CHR '')'' # c # s) (rev ts) ((Round, a) # st)"
    using scans[OF tokens, where c="CHR '')''" and n="Suc n" and s="c # s" and a="[]" and st="(Round, a) # st"]
    by (simp only: simp_thms append_Nil2)
  have fuel: "steps + 2 + n = Suc (steps + Suc n)" by simp
  show "lx_scan (steps + 2 + n) ((''('' @ text @ '')'') @ c # s) a st =
      lx_scan n (c # s) (rev [Group Round ts] @ a) st"
    unfolding fuel
    by (simp only: append_Cons append_Nil append_assoc scan_open inner scan_close rev.simps rev_rev_ident)
qed

lemma scans_as_operator:
  assumes lhs: "scans_as l x xs" and rhs: "scans_as r y ys"
    and valid: "infix_supported b"
    and start: "\<exists>c cs. y = c # cs \<and> \<not> lx_space c"
  shows "scans_as (l + r + 3) (x @ '' '' @ infix_spelling b @ '' '' @ y) (xs @ ty_sym (infix_spelling b) # ys)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n c s a st
  assume ending: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  let ?op = "infix_spelling b"
  let ?input = "x @ '' '' @ ?op @ '' '' @ y @ c # s"
  let ?acc = "rev xs @ a"
  obtain first rest where split: "y = first # rest" and no_space: "\<not> lx_space first" using start by blast
  have fuel: "l + r + 3 + n = l + Suc (Suc (Suc (r + n)))" by simp
  have left: "lx_scan (l + Suc (Suc (Suc (r + n)))) ?input a st =
       lx_scan (Suc (Suc (Suc (r + n)))) (CHR '' '' # ?op @ CHR '' '' # y @ c # s) ?acc st"
    using scans[OF lhs space_ending, where n="Suc (Suc (Suc (r + n)))"
        and s="?op @ CHR '' '' # y @ c # s" and a=a and st=st]
    by (simp only: append_assoc append_Cons append_Nil)
  have op: "lx_scan (Suc (Suc (Suc (r + n)))) (CHR '' '' # ?op @ CHR '' '' # y @ c # s) ?acc st =
       lx_scan (Suc (r + n)) (CHR '' '' # y @ c # s) (ty_sym (infix_spelling b) # ?acc) st"
    proof -
    have "dropWhile lx_space (?op @ CHR '' '' # y @ c # s) = ?op @ CHR '' '' # y @ c # s"
    proof -
      obtain c cs where b: "infix_spelling b = c # cs" using infix_spelling_nonempty[of b]
        by (cases "infix_spelling b"; auto)
      show ?thesis using infix_spelling_not_space[of b, unfolded b] by (simp add: b)
    qed
    then show ?thesis by (subst lx_scan.simps; simp add: lx_space_def scan_infix[OF valid] del: lx_scan.simps)
  qed
  have space: "lx_scan (Suc (r + n)) (CHR '' '' # y @ c # s) (ty_sym (infix_spelling b) # ?acc) st =
       lx_scan (r + n) (y @ c # s) (ty_sym (infix_spelling b) # ?acc) st"
    using scan_space[OF no_space, of "r + n" "rest @ c # s" "ty_sym (infix_spelling b) # ?acc" st] by (simp only: split append_Cons)
  have right: "lx_scan (r + n) (y @ c # s) (ty_sym (infix_spelling b) # ?acc) st =
      lx_scan n (c # s) (rev ys @ ty_sym (infix_spelling b) # ?acc) st"
    by (rule scans[OF rhs ending])
  show "lx_scan (l + r + 3 + n) ((x @ '' '' @ ?op @ '' '' @ y) @ c # s) a st =
      lx_scan n (c # s) (rev (xs @ ty_sym (infix_spelling b) # ys) @ a) st"
    using trans[OF left trans[OF op trans[OF space right]]]
    by (simp only: fuel append_assoc rev_append rev.simps append_Cons append_Nil)
qed

private lemma scan_array_value:
  assumes pieces: "list_all (piece_valid_before (CHR '']'') steps render tokens) xs"
  shows "scans_as (comma_list_steps steps xs + 2) (enclosure ''['' '']'' (comma_join (map render xs)))
    [Group Square (join_tokens (ty_sym '','') (map tokens xs))]"
  unfolding scans_as_def
proof (intro allI impI)
  fix n :: nat and c :: char and s :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
  assume "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  have body: "lx_scan (comma_list_steps steps xs + Suc n)
      (comma_join (map render xs) @ CHR '']'' # c # s) [] ((Square,a) # st) =
      lx_scan (Suc n) (CHR '']'' # c # s)
        (rev (join_tokens (ty_sym '','') (map tokens xs))) ((Square,a) # st)"
    using scan_comma_list_before[OF pieces, of "Suc n" "c # s" "[]" "(Square,a) # st"] by (simp only: append_Nil2)
  have fuel: "comma_list_steps steps xs + 2 + n = Suc (comma_list_steps steps xs + Suc n)" by simp
  show "lx_scan (comma_list_steps steps xs + 2 + n)
      (enclosure ''['' '']'' (comma_join (map render xs)) @ c # s) a st =
      lx_scan n (c # s) (rev [Group Square (join_tokens (ty_sym '','') (map tokens xs))] @ a) st"
    by (simp only: fuel enclosure_def append_Cons append_assoc append_Nil
        scan_open_square body scan_close_square rev.simps rev_rev_ident)
qed


fun binary_text where
  "binary_text p (Number d) = decimal_text d"
| "binary_text p (TypedNumber d t) = literal_text (LInt (int d) (Some t))"
| "binary_text p (StringValue bs) = literal_text (LStr bs)"
| "binary_text p (ByteStringValue bs) = literal_text (LByteStr bs)"
| "binary_text p (ByteValue b) = literal_text (LByte b)"
| "binary_text p (CharValue c) = literal_text (LChar c)"
| "binary_text p UnitValue = literal_text (LUnit)"
| "binary_text p (BooleanValue b) = literal_text (LBool b)"
| "binary_text p (Variable name i) = name"
| "binary_text p (PathValue path) = expression_path_text path"
| "binary_text p (PanicValue m) = panic_value_text m"
| "binary_text p (TupleValues es) = tuple_text (map (binary_text 0) es)"
| "binary_text p (ArrayValues es) = enclosure ''['' '']'' (comma_join (map (binary_text 0) es))"
| "binary_text p (UnaryValue op e) = parenthesize p unary_precedence (unary_text op @ binary_text unary_precedence e)"
| "binary_text p (BorrowValue mode e) =
    parenthesize p unary_precedence (''&'' @ mut_text mode @ binary_text (Suc unary_precedence) e)"
| "binary_text p (InfixValue b l r) =
    parenthesize p (infix_strength b) (binary_text (left_binding b) l @ '' '' @ infix_spelling b
      @ '' '' @ binary_text (right_binding b) r)"

fun binary_steps where
  "binary_steps p (Number d) = 1"
| "binary_steps p (TypedNumber d t) = 1"
| "binary_steps p (StringValue bs) = 1"
| "binary_steps p (ByteStringValue bs) = 1"
| "binary_steps p (ByteValue b) = 1"
| "binary_steps p (CharValue c) = 1"
| "binary_steps p UnitValue = 2"
| "binary_steps p (BooleanValue b) = 1"
| "binary_steps p (Variable name i) = 1"
| "binary_steps p (PathValue path) = expression_path_steps path"
| "binary_steps p (PanicValue m) = panic_value_steps m"
| "binary_steps p (TupleValues es) = tuple_scan_steps (map (binary_steps 0) es)"
| "binary_steps p (ArrayValues es) = comma_list_steps id (map (binary_steps 0) es) + 2"
| "binary_steps p (UnaryValue op e) = Suc (binary_steps unary_precedence e) + (if unary_precedence < p then 2 else 0)"
| "binary_steps p (BorrowValue mode e) =
    (if mode = Mut then 3 else 1) + binary_steps (Suc unary_precedence) e + (if unary_precedence < p then 2 else 0)"
| "binary_steps p (InfixValue b l r) =
    binary_steps (left_binding b) l + binary_steps (right_binding b) r + 3
       + (if p > infix_strength b then 2 else 0)"

private lemma binary_safe_start:
  assumes "binary_tree_valid tab t"
  shows "\<exists>c cs. binary_text p t = c # cs \<and> \<not> lx_space c \<and> c \<noteq> CHR ''='' \<and> c \<noteq> CHR ''>''"
  using assms
proof (induction t arbitrary: p)
  case (Number d)
  show ?case
    using decimal_starts_digit[of d]
    by (auto simp: lx_digit_def lx_space_def del: decimal_text.simps)
next
  case (TypedNumber d t)
  from decimal_starts_digit[of d] obtain c cs where layout: "decimal_text d = c # cs"
    and digit: "lx_digit c" by blast
  have space: "\<not> lx_space c" "c \<noteq> CHR ''=''" "c \<noteq> CHR ''>''" using digit by (auto simp: lx_space_def lx_digit_def)+
  show ?case unfolding binary_text.simps typed_decimal_layout layout append_Cons using space by blast
next
  case (StringValue bs)
  show ?case by (simp add: quoted_bytes_def lx_space_def)
next
  case (ByteStringValue bs)
  show ?case by (simp add: quoted_bytes_def lx_space_def)
next
  case (ByteValue b)
  show ?case by (simp add: quoted_bytes_def lx_space_def)
next
  case UnitValue
  show ?case by (simp add: lx_space_def)
next
  case (BooleanValue b)
  show ?case by (cases b; simp add: lx_space_def)
next
  case (Variable name i)
  then have "printed_identifier name" by simp
  then show ?case
    by (cases name; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)
next
  case (TupleValues es)
  show ?case by (cases es; cases "tl es"; simp add: lx_space_def parens_def enclosure_def)
next
  case (ArrayValues es)
  show ?case by (simp add: lx_space_def enclosure_def)
next
  case (UnaryValue op e)
  then show ?case by (cases op; simp add: parenthesize_def parens_def enclosure_def lx_space_def)
next
  case (BorrowValue mode e)
  then show ?case by (simp add: parenthesize_def parens_def enclosure_def lx_space_def)
next
  case (InfixValue b l r)
  have l: "binary_tree_valid tab l" using InfixValue.prems by simp
  from InfixValue.IH(1)[OF l, of "left_binding b"]
  obtain c rest where "binary_text (left_binding b) l = c # rest" "\<not> lx_space c"
    "c \<noteq> CHR ''=''" "c \<noteq> CHR ''>''" by blast
  then show ?case by (auto simp: parenthesize_def parens_def enclosure_def lx_space_def)
next
  case (CharValue c)
  obtain cs where "literal_text (LChar c) = CHR 0x27 # cs" using character_literal_start by blast
  then show ?case by (simp add: lx_space_def del: literal_text.simps)
next
  case (PathValue path)
  have ready: "expression_path_valid tab path" using PathValue.prems by simp
  show ?case using expression_path_starts[OF ready] by auto
next
  case (PanicValue m)
  show ?case by (simp add: panic_value_text_def lx_space_def)

qed

lemma binary_start:
  assumes "binary_tree_valid tab t"
  shows "\<exists>c cs. binary_text p t = c # cs \<and> \<not> lx_space c"
  using binary_safe_start[OF assms, of p] by blast

lemma scan_boolean:
  assumes "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  shows "lx_scan (Suc n) (literal_text (LBool b) @ c # rest) a st =
    lx_scan n (c # rest) (boolean_tok b # a) st"
  using assms
  by (cases b; elim disjE; subst lx_scan.simps;
      simp add: lx_next_def lx_space_def lx_name_start_def lx_name_char_def lx_digit_def lx_word_def
        lx_span_def Let_def spelling_view_def del: lx_scan.simps)

lemma scans_as_empty: "scans_as 0 [] []"
  by (simp add: scans_as_def del: lx_scan.simps)

lemma scan_unary_prefix:
  assumes "c \<noteq> CHR ''=''" "c \<noteq> CHR ''>''"
  shows "lx_scan (Suc n) (unary_text op @ c # rest) a st =
    lx_scan n (c # rest) (ty_sym (unary_text op) # a) st"
  using assms by (cases op; cases rest; subst lx_scan.simps;
      simp add: lx_next_def lx_space_def lx_delim_def lx_punctuation_def
      lx_name_start_def lx_digit_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

private lemma scans_as_unary:
  assumes operand: "scans_as k text ts"
    and start: "\<exists>c cs. text = c # cs \<and> c \<noteq> CHR ''='' \<and> c \<noteq> CHR ''>''"
  shows "scans_as (Suc k) (unary_text op @ text) (ty_sym (unary_text op) # ts)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n c rest a st
  assume ending: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  obtain h tail where layout: "text = h # tail" and safe: "h \<noteq> CHR ''=''" "h \<noteq> CHR ''>''"
    using start by blast
  have prefix: "lx_scan (Suc (k+n)) ((unary_text op @ text) @ c # rest) a st =
      lx_scan (k+n) (text @ c # rest) (ty_sym (unary_text op) # a) st"
    using scan_unary_prefix[OF safe, of "k+n" op "tail @ c # rest" a st]
    by (simp only: layout append_assoc append_Cons)
  have body: "lx_scan (k+n) (text @ c # rest) (ty_sym (unary_text op) # a) st =
      lx_scan n (c # rest) (rev ts @ ty_sym (unary_text op) # a) st"
    by (rule scans[OF operand ending])
  show "lx_scan (Suc k + n) ((unary_text op @ text) @ c # rest) a st =
      lx_scan n (c # rest) (rev (ty_sym (unary_text op) # ts) @ a) st"
    using trans[OF prefix body] by (simp only: add_Suc rev.simps append_assoc append_Cons append_Nil)
qed

private lemma scan_borrow_amp:
  assumes "c \<noteq> CHR ''=''" "c \<noteq> CHR ''&''"
  shows "lx_scan (Suc n) (CHR ''&'' # c # rest) a st =
     lx_scan n (c # rest) (ty_sym ''&'' # a) st"
  using assms by (cases rest; subst lx_scan.simps;
      simp add: lx_next_def lx_space_def lx_delim_def lx_punctuation_def
      lx_name_start_def lx_digit_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

private lemma binary_high_start_not_amp:
  assumes valid: "binary_tree_valid tab t" and printed: "binary_text (Suc unary_precedence) t = c # rest"
  shows "c \<noteq> CHR ''&''"
proof (cases t)
  case (Number d)
  from decimal_starts_digit[of d] obtain h hs where shape: "decimal_text d = h # hs" and digit: "lx_digit h" by blast
  show ?thesis using printed digit unfolding Number binary_text.simps shape
    by (auto simp: lx_digit_def)
next
  case (TypedNumber d ty)
  from decimal_starts_digit[of d] obtain h hs where shape: "decimal_text d = h # hs" and digit: "lx_digit h" by blast
  show ?thesis using printed digit unfolding TypedNumber binary_text.simps typed_decimal_layout shape
    by (auto simp: lx_digit_def)
next
  case (Variable name i)
  then show ?thesis using valid printed
    by (cases name; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def)
next
  case (TupleValues es)
  then show ?thesis using printed
    by (cases es; cases "tl es"; auto simp: parens_def enclosure_def)
next
  case (InfixValue op a b)
  have bound: "infix_strength op < unary_precedence" by (rule infix_below_unary)
  then show ?thesis using printed by (auto simp: InfixValue parenthesize_def parens_def enclosure_def)
next
  case (CharValue n)
  obtain cs where "literal_text (LChar n) = CHR 0x27 # cs" using character_literal_start by blast
  then show ?thesis using printed unfolding CharValue by (auto del: literal_text.simps)
next
  case (PathValue path)
  have ready: "expression_path_valid tab path" using valid unfolding PathValue by simp
  obtain c' rest' where rendered: "expression_path_text path = c' # rest'" and safe: "c' \<noteq> CHR ''&''"
    using expression_path_starts[OF ready] by blast
  show ?thesis using printed rendered safe unfolding PathValue by simp
qed (use printed in \<open>auto simp: panic_value_text_def quoted_bytes_def parenthesize_def parens_def enclosure_def unary_precedence_def split: if_splits\<close>)

private lemma scans_as_borrow:
  assumes operand: "scans_as k text ts"
    and start: "\<exists>c cs. text = c # cs \<and> \<not> lx_space c \<and> c \<noteq> CHR ''='' \<and> c \<noteq> CHR ''&''"
  shows "scans_as ((if m = Mut then 3 else 1) + k) (''&'' @ mut_text m @ text)
          (ty_sym ''&'' # borrow_mode_tokens m @ ts)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n c rest a st
  assume ending: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  obtain h hs where head: "text = h # hs" and safe: "\<not> lx_space h" "h \<noteq> CHR ''=''" "h \<noteq> CHR ''&''"
    using start by blast
  show "lx_scan ((if m = Mut then 3 else 1) + k + n) ((''&'' @ mut_text m @ text) @ c # rest) a st =
      lx_scan n (c # rest) (rev (ty_sym ''&'' # borrow_mode_tokens m @ ts) @ a) st"
  proof (cases m)
    case Shared
    have scan: "lx_scan (k+n) (text @ c # rest) (ty_sym ''&'' # a) st =
      lx_scan n (c # rest) (rev ts @ ty_sym ''&'' # a) st"
      by (rule scans[OF operand ending])
    have budget: "1 + k + n = Suc (k + n)" by simp
    show ?thesis unfolding Shared mut_text.simps borrow_mode_tokens_def head
      by (simp only: append_Cons append_Nil if_False mut.distinct budget
          scan_borrow_amp[OF safe(2,3)] scan[unfolded head append_Cons] rev.simps append_assoc)
  next
    case Mut
    have name: "printed_identifier ''mut''"
      by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
    have sep: "CHR '' '' = CHR ''('' \<or> CHR '' '' = CHR '' '' \<or> CHR '' '' = CHR '')'' \<or>
        CHR '' '' = CHR '';'' \<or> CHR '' '' = CHR '','' \<or> CHR '' '' = CHR '':''" by simp
    have valid: "CHR ''m'' \<noteq> CHR ''=''" "CHR ''m'' \<noteq> CHR ''&''" by simp_all
    let ?a = "Atom NameTok ''mut'' # ty_sym ''&'' # a"
    have scan: "lx_scan (k+n) (text @ c # rest) ?a st = lx_scan n (c # rest) (rev ts @ ?a) st"
      by (rule scans[OF operand ending])
    have budget: "(if Mut = Mut then 3 else 1) + k + n = Suc (Suc (Suc (k + n)))" by simp
    show ?thesis unfolding Mut budget mut_text.simps borrow_mode_tokens_def
      by (simp only: append_Cons append_Nil append_assoc scan_borrow_amp[OF valid]
          scan_printed_identifier[OF name sep, unfolded append_Cons append_Nil]
          head scan_space[OF safe(1)] scan[unfolded head append_Cons] rev.simps if_True refl)
  qed
qed

lemma binary_lexes:
  assumes "binary_tree_valid tab t"
  shows "scans_as (binary_steps p t) (binary_text p t) (binary_tokens p t)"
  using assms
proof (induction t arbitrary: p)
  case (Number d)
  show ?case using scans_as_digit[of d] by (simp del: decimal_text.simps)
next
  case (TypedNumber d t)
  let ?text = "literal_text (LInt (int d) (Some t))"
  show ?case unfolding binary_steps.simps binary_text.simps binary_tokens.simps scans_as_def
  proof (intro allI impI)
    fix n c s a st
    assume "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
    then have boundary: "\<not> lx_name_char c"
      by (elim disjE; simp add: lx_name_char_def lx_name_start_def lx_digit_def)
    show "lx_scan (1+n) (?text @ c # s) a st =
        lx_scan n (c # s) (rev [Atom LiteralTok ?text] @ a) st"
      using scan_printed_typed_decimal[OF boundary, of n d t s a st] by simp
  qed
next
  case (StringValue bs)
  show ?case by (simp add: scans_as_def scan_printed_string del: literal_text.simps lx_scan.simps)
next
  case (ByteStringValue bs)
  show ?case by (simp add: scans_as_def scan_printed_byte_string del: literal_text.simps lx_scan.simps)
next
  case (ByteValue b)
  show ?case by (simp add: scans_as_def scan_printed_byte del: literal_text.simps lx_scan.simps)
next
  case UnitValue
  show ?case using scans_as_round[OF scans_as_empty] by (simp add: numeral_2_eq_2)
next
  case (BooleanValue b)
  show ?case by (simp add: scans_as_def scan_boolean del: literal_text.simps lx_scan.simps)
next
  case (Variable name i)
  then have name: "printed_identifier name" by simp
  show ?case by (simp add: scans_as_def scan_printed_identifier_at_separator[OF name] del: lx_scan.simps)
next
  case (TupleValues es)
  have all: "list_all (piece_valid (binary_steps 0) (binary_text 0) (binary_tokens 0)) es"
    unfolding list_all_iff
  proof (intro ballI)
    fix e
    assume member: "e \<in> set es"
    have valid: "binary_tree_valid tab e" using member TupleValues.prems by (simp add: list_all_iff)
    have scan: "scans_as (binary_steps 0 e) (binary_text 0 e) (binary_tokens 0 e)"
      by (rule TupleValues.IH[OF member valid])
    have delimiter: "\<And>c. c = CHR '','' \<or> c = CHR '')'' \<Longrightarrow>
         c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''" by blast
    have one: "lexes_piece (binary_steps 0 e) (binary_text 0 e) (binary_tokens 0 e)"
      unfolding lexes_piece_def by (intro allI impI; rule scans[OF scan delimiter])
    show "piece_valid (binary_steps 0) (binary_text 0) (binary_tokens 0) e"
      unfolding piece_valid_def using one binary_start[OF valid, of 0] by blast
  qed
  show ?case
    by (simp only: binary_steps.simps binary_text.simps binary_tokens.simps scan_tuple_value[OF all])
next
  case (ArrayValues es)
  have all: "list_all (piece_valid_before (CHR '']'') (binary_steps 0) (binary_text 0) (binary_tokens 0)) es"
    unfolding list_all_iff
  proof (intro ballI)
    fix e
    assume member: "e \<in> set es"
    have valid: "binary_tree_valid tab e" using member ArrayValues.prems by (simp add: list_all_iff)
    have scan: "scans_as (binary_steps 0 e) (binary_text 0 e) (binary_tokens 0 e)"
      by (rule ArrayValues.IH[OF member valid])
    have delimiter: "\<And>c. c = CHR '','' \<or> c = CHR '']'' \<Longrightarrow>
         c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''" by blast
    have one: "lexes_piece_before (CHR '']'') (binary_steps 0 e) (binary_text 0 e) (binary_tokens 0 e)"
      unfolding lexes_piece_before_def by (intro allI impI; rule scans[OF scan delimiter])
    show "piece_valid_before (CHR '']'') (binary_steps 0) (binary_text 0) (binary_tokens 0) e"
      unfolding piece_valid_before_def using one binary_start[OF valid, of 0] by blast
  qed
  show ?case by (simp only: binary_steps.simps binary_text.simps binary_tokens.simps tuple_count_map
       scan_array_value[OF all])
next
  case (UnaryValue op e)
  have valid: "binary_tree_valid tab e" using UnaryValue.prems by simp
  have inner: "scans_as (Suc (binary_steps unary_precedence e))
      (unary_text op @ binary_text unary_precedence e)
      (ty_sym (unary_text op) # binary_tokens unary_precedence e)"
    by (rule scans_as_unary[OF UnaryValue.IH[OF valid]]; use binary_safe_start[OF valid] in blast)
  show ?case using inner scans_as_round[OF inner]
    by (cases "unary_precedence < p"; simp add: parenthesize_def parens_def enclosure_def)
next
  case (BorrowValue mode e)
  have valid: "binary_tree_valid tab e" using BorrowValue.prems by simp
  obtain c rest where letter: "binary_text (Suc unary_precedence) e = c # rest"
    "\<not> lx_space c" "c \<noteq> CHR ''=''"
    using binary_safe_start[OF valid, of "Suc unary_precedence"] by blast
  have amp: "c \<noteq> CHR ''&''" by (rule binary_high_start_not_amp[OF valid letter(1)])
  have ready: "\<exists>c cs. binary_text (Suc unary_precedence) e = c # cs \<and> \<not> lx_space c \<and>
     c \<noteq> CHR ''='' \<and> c \<noteq> CHR ''&''"
    using letter amp by blast
  have inner: "scans_as ((if mode = Mut then 3 else 1) + binary_steps (Suc unary_precedence) e)
    (''&'' @ mut_text mode @ binary_text (Suc unary_precedence) e)
    (ty_sym ''&'' # borrow_mode_tokens mode @ binary_tokens (Suc unary_precedence) e)"
    by (rule scans_as_borrow[OF BorrowValue.IH[OF valid] ready])
  show ?case using inner scans_as_round[OF inner]
    by (cases "unary_precedence < p"; simp add: Let_def parenthesize_def parens_def enclosure_def)
next
  case (InfixValue b l r)
  have valid: "binary_tree_valid tab l" "binary_tree_valid tab r" and op: "infix_supported b" using InfixValue.prems by simp_all
  have combined: "scans_as (binary_steps (left_binding b) l + binary_steps (right_binding b) r + 3)
      (binary_text (left_binding b) l @ '' '' @ infix_spelling b @ '' '' @ binary_text (right_binding b) r)
      (binary_tokens (left_binding b) l @ ty_sym (infix_spelling b) # binary_tokens (right_binding b) r)"
    by (rule scans_as_operator[OF InfixValue.IH(1)[OF valid(1)] InfixValue.IH(2)[OF valid(2)] op binary_start[OF valid(2)]])
  show ?case using combined scans_as_round[OF combined]
    by (simp add: Let_def parenthesize_def parens_def enclosure_def)
next
  case (CharValue c)
  then have scalar: "unicode_scalar c" by simp
  show ?case by (simp add: scans_as_def scan_printed_character[OF scalar] del: literal_text.simps lx_scan.simps)
next
  case (PathValue path)
  have ready: "expression_path_valid tab path" using PathValue.prems by simp
  show ?case using scan_expression_path[OF ready] by simp
next
  case (PanicValue m)
  have valid: "panic_literal_valid m" using PanicValue.prems by simp
  show ?case
    by (simp only: binary_steps.simps binary_text.simps binary_tokens.simps scans_as_def scan_printed_panic[OF valid] refl simp_thms)

qed

lemma binary_fuel:
  assumes "binary_tree_valid tab t"
  shows "binary_steps p t \<le> length (binary_text p t)"
  using assms
proof (induction t arbitrary: p)
  case (InfixValue b l r)
  have op: "1 \<le> length (infix_spelling b)" using infix_spelling_nonempty[of b] by (cases "infix_spelling b"; simp)
  have good: "binary_tree_valid tab l" "binary_tree_valid tab r" using InfixValue.prems by simp_all
  show ?case using InfixValue.IH(1)[OF good(1), of "left_binding b"] InfixValue.IH(2)[OF good(2), of "right_binding b"] op
    by (simp add: parenthesize_def parens_def enclosure_def split: if_splits; arith)
next
  case (Number d)
  then show ?case using decimal_starts_digit[of d] by (auto simp del: decimal_text.simps)
next
  case (UnaryValue op e)
  have valid: "binary_tree_valid tab e" using UnaryValue.prems by simp
  show ?case using UnaryValue.IH[OF valid, of unary_precedence]
    by (cases op; simp add: parenthesize_def parens_def enclosure_def split: if_splits)
next
  case (BorrowValue mode e)
  have valid: "binary_tree_valid tab e" using BorrowValue.prems by simp
  show ?case using BorrowValue.IH[OF valid, of "Suc unary_precedence"]
    by (cases mode; simp add: parenthesize_def parens_def enclosure_def split: if_splits; arith)
next
  case (TypedNumber d t)
  from binary_start[OF TypedNumber.prems, of p] obtain c cs where layout: "binary_text p (TypedNumber d t) = c # cs"
    by blast
  show ?case unfolding layout binary_steps.simps by simp
next
  case (StringValue bs)
  show ?case by (simp add: quoted_bytes_def)
next
  case (ByteStringValue bs)
  show ?case by (simp add: quoted_bytes_def)
next
  case (ByteValue b)
  show ?case by (simp add: quoted_bytes_def)
next
  case UnitValue
  show ?case by simp
next
  case (BooleanValue b)
  show ?case by (cases b; simp)
next
  case (Variable name i)
  from binary_start[OF Variable.prems, of p] show ?case by auto
next
  case (TupleValues es)
  have bounds: "list_all (\<lambda>e. binary_steps 0 e \<le> length (binary_text 0 e)) es"
  proof (simp only: list_all_iff; intro ballI)
    fix e
    assume member: "e \<in> set es"
    have valid: "binary_tree_valid tab e" using member TupleValues.prems by (simp add: list_all_iff)
    show "binary_steps 0 e \<le> length (binary_text 0 e)" by (rule TupleValues.IH[OF member valid])
  qed
  have steps: "comma_list_steps (binary_steps 0) es \<le> length (comma_join (map (binary_text 0) es))"
    by (rule comma_list_fuel[OF bounds])
  have text_length: "length (tuple_text (map (binary_text 0) es)) =
       length (comma_join (map (binary_text 0) es)) + (if length es = 1 then 3 else 2)"
    by (cases es; cases "tl es"; simp add: parens_def enclosure_def comma_join_def)
  show ?case using steps
    by (simp only: binary_steps.simps binary_text.simps text_length tuple_scan_steps_def tuple_count_map length_map
        add_le_cancel_right)
next
  case (ArrayValues es)
  have bounds: "list_all (\<lambda>e. binary_steps 0 e \<le> length (binary_text 0 e)) es"
  proof (simp only: list_all_iff; intro ballI)
    fix e
    assume member: "e \<in> set es"
    have valid: "binary_tree_valid tab e" using member ArrayValues.prems by (simp add: list_all_iff)
    show "binary_steps 0 e \<le> length (binary_text 0 e)" by (rule ArrayValues.IH[OF member valid])
  qed
  show ?case using comma_list_fuel[OF bounds]
    by (simp add: tuple_count_map enclosure_def)

next
  case (CharValue c)
  obtain cs where "literal_text (LChar c) = CHR 0x27 # cs" using character_literal_start by blast
  then show ?case by (simp del: literal_text.simps)
next
  case (PathValue path)
  have ready: "expression_path_valid tab path" using PathValue.prems by simp
  show ?case using expression_path_fuel[OF ready] by simp
next
  case (PanicValue m)
  show ?case by (simp add: panic_value_steps_def panic_value_text_def)

qed

lemma binary_no_cast: "\<not> ends_in_cast (binary_ast t)"
proof (induction t)
  case (InfixValue b l r)
  show ?case
  proof (cases b)
    case (OrdinaryInfix op)
    then show ?thesis using InfixValue.IH by (simp add: expr_node_def)
  next
    case (AssignmentInfix opt)
    show ?thesis using AssignmentInfix by (cases opt; simp add: expr_node_def)
  qed
qed (simp_all add: expr_node_def)

lemma print_binary:
  assumes "binary_tree_valid tab t"
  shows "expression_text tab p (binary_ast t) = binary_text p t"
  using assms
proof (induction t arbitrary: p)
  case (TupleValues es)
  have contents: "map (expression_text tab 0) (map binary_ast es) = map (binary_text 0) es"
    unfolding map_map
  proof (rule map_cong[OF refl])
    fix e
    assume member: "e \<in> set es"
    have valid: "binary_tree_valid tab e" using member TupleValues.prems by (simp add: list_all_iff)
    show "(expression_text tab 0 \<circ> binary_ast) e = binary_text 0 e"
      using TupleValues.IH[OF member valid, of 0] by simp
  qed
  show ?case by (simp only: binary_ast.simps binary_text.simps expr_node_def expression_text.simps
      expression_kind_text.simps contents)
next
  case (ArrayValues es)
  have contents: "map (expression_text tab 0) (map binary_ast es) = map (binary_text 0) es"
    unfolding map_map
  proof (rule map_cong[OF refl])
    fix e
    assume member: "e \<in> set es"
    have valid: "binary_tree_valid tab e" using member ArrayValues.prems by (simp add: list_all_iff)
    show "(expression_text tab 0 \<circ> binary_ast) e = binary_text 0 e"
      using ArrayValues.IH[OF member valid, of 0] by simp
  qed
  show ?case by (simp only: binary_ast.simps binary_text.simps expr_node_def expression_text.simps
      expression_kind_text.simps contents)
next
  case (InfixValue b l r)
  have child: "binary_tree_valid tab l" "binary_tree_valid tab r" using InfixValue.prems by simp_all
  note smaller = InfixValue.IH(1)[OF child(1)] InfixValue.IH(2)[OF child(2)]
  show ?case
  proof (cases b)
    case (OrdinaryInfix op)
    then show ?thesis using smaller
      by (simp add: expr_node_def lhs_precedence_def Let_def binary_no_cast split: prod.splits)
  next
    case (AssignmentInfix opt)
    show ?thesis using AssignmentInfix smaller by (cases opt; simp add: expr_node_def)
  qed
next
  case (PathValue path)
  have ready: "expression_path_valid tab path" using PathValue.prems by simp
  show ?case by (simp only: binary_ast.simps binary_text.simps expression_path_output[OF ready])
next
  case (PanicValue m)
  show ?case by (simp add: expr_node_def panic_value_text_def)

qed (simp_all add: expr_node_def printed_name integer_text_def optional_text_def lhs_precedence_def
        binary_no_cast Let_def del: decimal_text.simps split: prod.splits if_splits)

lemma scan_curly_close:
  "lx_scan (Suc n) (CHR ''}'' # s) a ((Curly, outer) # st) =
     lx_scan n s (Group Curly (rev a) # outer) st"
  by (cases s; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def spelling_view_def Let_def del: lx_scan.simps)

end

end
