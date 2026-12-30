theory Roundtrip_Cast_Tails
  imports Roundtrip_Printed_Blocks
begin

context begin

lemma infix_below_cast:
  "infix_strength op < cast_precedence"
proof (cases op)
  case (OrdinaryInfix b)
  then show ?thesis by (cases b; simp add: cast_precedence_def)
next
  case (AssignmentInfix b)
  then show ?thesis by (simp add: cast_precedence_def)
qed

private lemma cast_operand_prefix:
  "binary_tokens cast_precedence t = prefix_tokens cast_precedence t"
  "first_ast cast_precedence t = binary_ast t"
proof -
  have spine: "binary_spine cast_precedence t = []" by (cases t; simp add: infix_below_cast)
  show "binary_tokens cast_precedence t = prefix_tokens cast_precedence t"
    using tokens_split[of cast_precedence t] spine by simp
  show "first_ast cast_precedence t = binary_ast t" using ast_split[of t cast_precedence] spine by simp
qed

definition cast_expression_tokens where
  "cast_expression_tokens e t = binary_tokens cast_precedence e @ Atom NameTok ''as'' # compound_type_tokens t"

lemma read_cast_prefix:
  assumes valid: "binary_tree_valid tab e"
    and budget: "4 * weight (binary_tokens cast_precedence e) \<le> k"
  shows "read_prefix k tab True (binary_tokens cast_precedence e @ Atom NameTok ''as'' # after) =
        Some (binary_ast e, Atom NameTok ''as'' # after)"
proof -
  have prefix: "prefix_ready tab cast_precedence e" using binary_parses[OF valid] by blast
  have stop: "expression_prefix_boundary cast_precedence (Atom NameTok ''as'' # after)"
    by (simp add: expression_prefix_boundary_def operand_prefix_boundary_def)
  show ?thesis using prefix budget stop unfolding prefix_ready_def cast_operand_prefix by blast
qed

lemma read_cast_suffix:
  assumes strength: "p \<le> cast_precedence"
    and valid: "compound_type_valid tab t"
  shows "read_suffix (Suc k) tab True p lhs (Atom NameTok ''as'' # compound_type_tokens t) =
      Some (expr_node (ECast lhs (compound_type_ast t)),[])"
proof -
  let ?ts = "Atom NameTok ''as'' # compound_type_tokens t"
  have fuel: "2 * weight (compound_type_tokens t) \<le> ty_fuel ?ts"
    by (simp add: ty_fuel_def weight_def)
  have ty: "read_type (ty_fuel ?ts) tab (compound_type_tokens t) = Some (compound_type_ast t,[])"
    using read_compound_type_at_boundary[OF valid fuel, of "[]"] by simp
  have tail: "read_suffix k tab True p (expr_node (ECast lhs (compound_type_ast t))) [] =
       Some (expr_node (ECast lhs (compound_type_ast t)),[])"
    by (rule stopped_read_suffix; simp)
  show ?thesis using strength ty
    by (subst read_suffix.simps(2); simp add: Let_def tail del: read_suffix.simps read_expr.simps)
qed

lemma cast_tokens_nonblock:
  assumes valid: "binary_tree_valid tab e"
  shows "\<not> starts_block_expression (binary_tokens cast_precedence e @ after)"
proof (cases e)
  case (PathValue path)
  have path: "expression_path_valid tab path" using valid by (simp add: PathValue)
  show ?thesis
  proof (cases path)
    case (RelativeExpressionPath name more)
    have name: "ty_ident (fst name)"
      using path by (cases name; simp add: RelativeExpressionPath expression_path_valid_def written_path_names_def)
    then show ?thesis by (simp add: RelativeExpressionPath PathValue ty_ident_def)
  next
    case (AbsoluteExpressionPath root name more)
    then show ?thesis by (simp add: PathValue ty_sym_def)
  qed
qed (use valid in \<open>auto simp: infix_below_cast ty_ident_def token_name_def ty_sym_def Let_def
      borrow_mode_tokens_def panic_value_tokens_def split: if_splits\<close>)

lemma read_cast_as_statement:
  assumes expr: "binary_tree_valid tab e"
    and ty: "compound_type_valid tab t"
    and budget: "4 * weight (cast_expression_tokens e t) + 2 \<le> n"
  shows "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
      (cast_expression_tokens e t) = Some (expr_node (ECast (binary_ast e) (compound_type_ast t)),[])"
proof -
  have left: "4 * weight (binary_tokens cast_precedence e) \<le> n"
    using budget unfolding cast_expression_tokens_def by (simp; arith)
  have prefix: "read_prefix n tab True (cast_expression_tokens e t) =
       Some (binary_ast e, Atom NameTok ''as'' # compound_type_tokens t)"
     unfolding cast_expression_tokens_def by (rule read_cast_prefix[OF expr left])
  have start: "\<not> starts_block_expression (cast_expression_tokens e t)"
    unfolding cast_expression_tokens_def by (rule cast_tokens_nonblock[OF expr])
  obtain k where n: "n = Suc k" using budget by (cases n; auto)
  have suffix: "read_suffix n tab True 0 (binary_ast e) (Atom NameTok ''as'' # compound_type_tokens t) =
     Some (expr_node (ECast (binary_ast e) (compound_type_ast t)),[])"
    unfolding n by (rule read_cast_suffix[OF _ ty]; simp)
  show ?thesis by (simp only: read_statement_expr_def prefix Option.bind.simps prod.case start simp_thms if_False suffix)
qed

definition cast_expression_text where
  "cast_expression_text e t = binary_text cast_precedence e @ '' as '' @ compound_type_text t"

definition cast_expression_steps where
  "cast_expression_steps e t = binary_steps cast_precedence e + 3 + compound_type_steps t"

lemma cast_expression_print:
  assumes e: "binary_tree_valid tab e" and t: "compound_type_valid tab t"
  shows "expression_text tab 0 (expr_node (ECast (binary_ast e) (compound_type_ast t))) = cast_expression_text e t"
  by (simp add: expr_node_def cast_expression_text_def parenthesize_def print_binary[OF e] print_compound_type[OF t])

lemma scan_as_separator:
  assumes "c \<noteq> CHR '' ''" "\<not> lx_space c"
  shows "lx_scan (Suc (Suc (Suc n))) ('' as '' @ c # cs) a st =
    lx_scan n (c # cs) (Atom NameTok ''as'' # a) st"
proof -
  have id: "printed_identifier ''as''" by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have asc: "\<not> lx_space (CHR ''a'')" by (simp add: lx_space_def)
  have read: "lx_scan (Suc (Suc n)) (''as '' @ c # cs) a st =
     lx_scan (Suc n) (CHR '' '' # c # cs) (Atom NameTok ''as'' # a) st"
    using scan_printed_identifier_at_separator[OF id, of "CHR '' ''" "Suc n" "c # cs" a st] by simp
  show ?thesis using read by (simp only: scan_space[OF asc] scan_space[OF assms(2)] append_Cons append_Nil)
qed

lemma scan_cast_pieces:
  assumes operand: "scans_as steps exp tokens" and target: "scans_as k ty names"
    and starts: "\<exists>x xs. ty = x # xs \<and> \<not> lx_space x"
  shows "scans_as (steps + 3 + k) (exp @ '' as '' @ ty) (tokens @ Atom NameTok ''as'' # names)"
proof -
  obtain x xs where ty: "ty = x # xs" and start: "\<not> lx_space x" using starts by blast
  have x: "x \<noteq> CHR '' ''" using start by (auto simp: lx_space_def)
  show ?thesis unfolding scans_as_def
  proof (intro allI impI)
    fix n :: nat and c :: char and rest :: string and a :: "lexeme list"
      and st :: "(delim \<times> lexeme list) list"
    assume boundary: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
    let ?t = "c # rest"
    let ?acc = "rev tokens @ a"
    let ?fuel = "Suc (Suc (Suc (k + n)))"
    have head: "lx_scan (steps + ?fuel) (exp @ '' as '' @ ty @ ?t) a st =
      lx_scan ?fuel ('' as '' @ ty @ ?t) ?acc st"
      using scans[OF operand space_ending, of ?fuel
        "''as '' @ ty @ ?t" a st]
      by (simp only: append_Cons append_Nil)
    have sep: "lx_scan ?fuel ('' as '' @ ty @ ?t) ?acc st =
        lx_scan (k + n) (ty @ ?t) (Atom NameTok ''as'' # ?acc) st"
      using scan_as_separator[OF x start, of "k + n" "xs @ ?t" ?acc st]
      unfolding ty by (simp only: append_Cons append_Nil)
    have type: "lx_scan (k + n) (ty @ ?t) (Atom NameTok ''as'' # ?acc) st =
        lx_scan n ?t (rev names @ Atom NameTok ''as'' # ?acc) st"
      by (rule scans[OF target boundary])
    have accounting: "steps + 3 + k + n = steps + ?fuel" by simp
    show "lx_scan (steps + 3 + k + n) ((exp @ '' as '' @ ty) @ ?t) a st =
        lx_scan n ?t (rev (tokens @ Atom NameTok ''as'' # names) @ a) st"
      using trans[OF head trans[OF sep type]]
      by (simp only: accounting append_assoc append_Cons append_Nil rev_append rev.simps)
  qed
qed

lemma cast_expression_lexed:
  assumes e: "binary_tree_valid tab e" and t: "compound_type_valid tab t"
  shows "scans_as (cast_expression_steps e t) (cast_expression_text e t) (cast_expression_tokens e t)"
  unfolding cast_expression_steps_def cast_expression_text_def cast_expression_tokens_def
  by (rule scan_cast_pieces[OF binary_lexes[OF e] compound_type_lexes[OF t] compound_type_start[OF t]])

lemma cast_expression_text_budget:
  assumes "binary_tree_valid tab e" "compound_type_valid tab t"
  shows "cast_expression_steps e t \<le> length (cast_expression_text e t)"
  using binary_fuel[OF assms(1), of cast_precedence] compound_type_text_fuel[OF assms(2)]
  unfolding cast_expression_steps_def cast_expression_text_def by (simp; arith)

definition expression_tail_tokens where
  "expression_tail_tokens ts =
    (ts \<noteq> [] \<and> hd ts \<notin> {ty_sym '';'', Atom NameTok ''let'', Atom NameTok ''return'',
      Atom NameTok ''break'', Atom NameTok ''continue'', Atom NameTok ''fn''})"

lemma read_expression_tail_block:
  assumes ready: "expression_tail_tokens ts"
    and parsed: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ts = Some (e,[])"
  shows "read_rust_block (Suc n) tab ts = Some (Body [] (Some e))"
proof -
  obtain first following where ts: "ts = first # following" and head:
    "first \<notin> {ty_sym '';'', Atom NameTok ''let'', Atom NameTok ''return'',
      Atom NameTok ''break'', Atom NameTok ''continue'', Atom NameTok ''fn''}"
    using ready unfolding expression_tail_tokens_def by (cases ts; auto)
  have neq: "first \<noteq> ty_sym '';''" "first \<noteq> token_name ''let''" "first \<noteq> token_name ''return''"
    "first \<noteq> token_name ''break''" "first \<noteq> token_name ''continue''" "first \<noteq> token_name ''fn''"
    using head unfolding token_name_def by simp_all
  show ?thesis unfolding ts
    by (subst read_rust_block.simps(2); simp only: Let_def list.case neq if_False parsed[unfolded ts]
        Option.bind.simps prod.case if_True refl simp_thms)
qed

definition printed_expression_tail where
  "printed_expression_tail e text tokens steps =
    \<lparr>printed_block_ast = Body [] (Some e), printed_block_content = text,
     printed_block_tokens = tokens, printed_block_steps = steps\<rparr>"

lemma printed_expression_tail_valid:
  assumes rendered: "expression_text tab 0 e = text"
    and lexed: "scans_as steps text tokens" "steps \<le> length text"
    and first: "text \<noteq> []" "\<not> lx_space (hd text)"
    and tail: "expression_tail_tokens tokens"
    and read: "\<And>n. 4 * weight tokens + 2 \<le> n \<Longrightarrow>
      read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) tokens = Some (e,[])"
  shows "printed_block_valid tab (printed_expression_tail e text tokens steps)"
proof -
  have print: "block_text tab (Body [] (Some e)) = braces text" using rendered by simp
  have result: "read_rust_block n tab tokens = Some (Body [] (Some e))"
    if enough: "4 * weight tokens + 4 \<le> n" for n
  proof -
    obtain k where n: "n = Suc k" using enough by (cases n; auto)
    have bound: "4 * weight tokens + 2 \<le> k" using enough unfolding n by arith
    show ?thesis unfolding n by (rule read_expression_tail_block[OF tail read[OF bound]])
  qed
  show ?thesis unfolding printed_block_valid_def printed_expression_tail_def printed_block_form.select_convs
    using print result lexed first by simp
qed

lemma binary_cast_tail_tokens:
  assumes valid: "binary_tree_valid tab e"
  shows "expression_tail_tokens (binary_tokens cast_precedence e @ tail)"
proof -
  have shape: "binary_tokens cast_precedence e \<noteq> []" by simp
  have "hd (binary_tokens cast_precedence e) \<notin>
      {ty_sym '';'', Atom NameTok ''let'', Atom NameTok ''return'', Atom NameTok ''break'',
        Atom NameTok ''continue'', Atom NameTok ''fn''}"
    using valid
  proof (cases e)
    case (InfixValue op l r)
    have "infix_strength op < cast_precedence"
      by (rule infix_below_cast)
    then show ?thesis by (simp add: InfixValue ty_sym_def)
  next
    case (PathValue p)
    have path: "expression_path_valid tab p" using valid unfolding PathValue by simp
    show ?thesis
    proof (cases p)
      case (RelativeExpressionPath name more)
      have name: "ty_ident (fst name)"
        using path by (cases name; simp add: RelativeExpressionPath expression_path_valid_def written_path_names_def)
      then show ?thesis using PathValue RelativeExpressionPath by (simp add: ty_ident_def ty_sym_def)
    next
      case (AbsoluteExpressionPath r name more)
      then show ?thesis by (simp add: PathValue ty_sym_def)
    qed
  qed (auto simp: ty_ident_def token_name_def ty_sym_def Let_def borrow_mode_tokens_def panic_value_tokens_def split: if_splits)
  then show ?thesis using shape unfolding expression_tail_tokens_def by (cases "binary_tokens cast_precedence e"; simp)
qed

lemma cast_block_tail_valid:
  assumes e: "binary_tree_valid tab e" and t: "compound_type_valid tab t"
  shows "printed_block_valid tab (printed_expression_tail
      (expr_node (ECast (binary_ast e) (compound_type_ast t)))
      (cast_expression_text e t) (cast_expression_tokens e t) (cast_expression_steps e t))"
proof -
  obtain c cs where expr: "binary_text cast_precedence e = c # cs" "\<not> lx_space c"
    using binary_start[OF e, of cast_precedence] by blast
  have first: "cast_expression_text e t \<noteq> []" "\<not> lx_space (hd (cast_expression_text e t))"
    using expr unfolding cast_expression_text_def by simp_all
  have tokens: "expression_tail_tokens (cast_expression_tokens e t)"
    unfolding cast_expression_tokens_def by (rule binary_cast_tail_tokens[OF e])
  show ?thesis by (rule printed_expression_tail_valid[OF cast_expression_print[OF e t]
        cast_expression_lexed[OF e t] cast_expression_text_budget[OF e t] first tokens read_cast_as_statement[OF e t]])
qed

end

end
