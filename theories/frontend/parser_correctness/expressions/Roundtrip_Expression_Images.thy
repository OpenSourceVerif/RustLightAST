theory Roundtrip_Expression_Images
  imports Roundtrip_Expression_Continuations
begin

context begin

text \<open>The same expression can be printed at several precedences.
  At the highest one the next character may be a dot, an opening parenthesis
  or an opening bracket. These characters can occur without a space.\<close>

definition receiver_scan where
  "receiver_scan xs ts =
    (\<exists>k \<le> length xs. \<forall>n c rest a st. postfix_end_char c \<longrightarrow>
        lx_scan (k + n) (xs @ c # rest) a st = lx_scan n (c # rest) (rev ts @ a) st)"

definition expression_front where
  "expression_front p e xs ts =
    (expression_tail_tokens ts \<and> hd ts \<noteq> token_name ''mut'' \<and>
     (starts_block_expression ts \<longrightarrow> p = 0 \<and> block_expression e) \<and>
     (unary_precedence \<le> p \<longrightarrow> hd xs \<noteq> CHR ''='' \<and> hd xs \<noteq> CHR ''>'') \<and>
     (p = postfix_precedence \<longrightarrow> hd xs \<noteq> CHR ''&''))"

definition expression_piece where
  "expression_piece tab p e xs ts =
     (scanned_expression tab xs ts \<and> expression_front p e xs ts \<and>
      last ts \<noteq> ty_sym '','' \<and> ty_sym ''=>'' \<notin> set ts \<and>
      (p = postfix_precedence \<longrightarrow> receiver_scan xs ts) \<and>
      reads_to_suffix tab p ts e)"

definition expression_image where
  "expression_image tab e =
     (\<forall>p \<le> postfix_precedence. \<exists>ts. expression_piece tab p e (expression_text tab p e) ts)"

lemma expression_image_at:
  assumes "expression_image tab e" "p \<le> postfix_precedence"
  obtains ts where "expression_piece tab p e (expression_text tab p e) ts"
  using assms unfolding expression_image_def by blast

lemma expression_image_argument:
  assumes image: "expression_image tab e"
  obtains a where "source_argument_form tab a e" "ty_sym '';'' \<notin> set (argument_tokens a)"
    "expression_tail_tokens (argument_tokens a)" "ty_sym ''=>'' \<notin> set (argument_tokens a)"
    "starts_block_expression (argument_tokens a) \<longrightarrow> block_expression e"
proof -
  let ?xs = "expression_text tab 0 e"
  have zero: "0 \<le> postfix_precedence" by simp
  obtain ts where piece: "expression_piece tab 0 e ?xs ts" by (rule expression_image_at[OF image zero])
  have scan: "scanned_expression tab ?xs ts" and front: "expression_front 0 e ?xs ts"
    and last: "last ts \<noteq> ty_sym '',''" and arrow: "ty_sym ''=>'' \<notin> set ts"
    and read: "reads_to_suffix tab 0 ts e" using piece unfolding expression_piece_def by blast+
  obtain k where lex: "scans_as k ?xs ts" "k \<le> length ?xs" and first: "?xs \<noteq> []" "\<not> lx_space (hd ?xs)"
    and known: "printed_token_names_known tab ts" and semi: "ty_sym '';'' \<notin> set ts"
    using scan unfolding scanned_expression_def by auto
  have head: "expression_tail_tokens ts" and block: "starts_block_expression ts \<longrightarrow> block_expression e"
    and ne: "ts \<noteq> []" using front unfolding expression_front_def expression_tail_tokens_def by blast+
  let ?a = "\<lparr>argument_ast = e, argument_text = ?xs, argument_tokens = ts, argument_steps = k\<rparr>"
  have ok: "source_argument_form tab ?a e" using lex first known ne last reads_to_suffix_operand[OF read]
    by (simp add: source_argument_form_def printed_argument_valid_def)
  show thesis by (rule that[OF ok]; simp add: semi head arrow block)
qed

lemma receiver_closed:
  assumes "scans_closed_piece n xs ts" "n \<le> length xs"
  shows "receiver_scan xs ts"
  unfolding receiver_scan_def by (intro exI[of _ n] conjI allI impI; use assms in \<open>auto simp: scans_closed_piece_def\<close>)

lemma parenthesized_piece:
  assumes piece: "expression_piece tab 0 e xs ts"
  shows "expression_piece tab p e (parens xs) [Group Round ts]"
proof -
  have scanned: "scanned_expression tab xs ts" and ne: "ts \<noteq> []" and last: "last ts \<noteq> ty_sym '',''"
    and read: "reads_to_suffix tab 0 ts e"
    using piece unfolding expression_piece_def expression_front_def expression_tail_tokens_def by blast+
  have group: "reads_to_suffix tab p [Group Round ts] e"
    by (rule grouped_reads_to_suffix[OF ne last reads_to_suffix_operand[OF read]])
  obtain n where lex: "scans_as n xs ts" "n \<le> length xs" using scanned unfolding scanned_expression_def by blast
  have closed: "scans_closed_piece (n+2) (parens xs) [Group Round ts]"
    using scan_round_closed_piece[OF lex(1)] by (simp add: parens_def enclosure_def)
  have count: "n+2 \<le> length (parens xs)" using lex(2) by (simp add: parens_def enclosure_def)
  have head: "expression_front p e (parens xs) [Group Round ts]"
    by (simp add: expression_front_def expression_tail_tokens_def parens_def enclosure_def token_name_def ty_sym_def)
  show ?thesis using group head scanned_round[OF scanned] receiver_closed[OF closed count]
    unfolding expression_piece_def by (simp add: ty_sym_def)
qed

lemma expression_image_by_precedence:
  assumes print: "\<And>p. expression_text tab p e = parenthesize p strength xs"
    and open_form: "\<And>p. p \<le> strength \<Longrightarrow> expression_piece tab p e xs ts"
  shows "expression_image tab e"
  unfolding expression_image_def
proof (intro allI impI)
  fix p :: nat
  show "\<exists>us. expression_piece tab p e (expression_text tab p e) us"
  proof (cases "p \<le> strength")
    case True
    then show ?thesis using open_form[OF True] unfolding print parenthesize_def by auto
  next
    case False
    have zero: "0 \<le> strength" by simp
    show ?thesis using False parenthesized_piece[OF open_form[OF zero], of p]
      unfolding print parenthesize_def by auto
  qed
qed


lemma expression_image_at_zero:
  assumes print: "\<And>p. expression_text tab p e = parenthesize p 0 xs"
    and scan: "scanned_expression tab xs ts" and head: "expression_front 0 e xs ts"
    and last: "last ts \<noteq> ty_sym '',''" and arrow: "ty_sym ''=>'' \<notin> set ts"
    and read: "parses_operand tab 0 ts e"
  shows "expression_image tab e"
proof (rule expression_image_by_precedence[OF print, where ts=ts])
  fix p :: nat assume p: "p \<le> 0"
  have zero: "p = 0" using p by simp
  have suffix: "reads_to_suffix tab 0 ts e"
    unfolding reads_to_suffix_def
  proof (intro exI[of _ 0] conjI allI impI)
    show "0 \<le> Suc (weight ts)" by simp
  next
    fix n q :: nat and rest
    assume budget: "4 * weight ts + 2 \<le> n" and q: "q \<le> 0" and edge: "continuation_allowed 0 e rest"
    have stop: "operator_boundary 0 rest" using edge
      by (simp add: continuation_allowed_def continuation_limit_def postfix_precedence_def)
    show "read_expr n tab True q (ts @ rest) = read_suffix (n - 0) tab True q e rest"
      using read[unfolded parses_operand_def, rule_format, OF budget stop] q by (simp add: operator_stop[OF stop])
  qed
  show "expression_piece tab p e xs ts"
    unfolding zero by (simp add: expression_piece_def scan head last arrow suffix postfix_precedence_def)
qed

lemma expression_front_extend:
  assumes start: "expression_front q x xs ts" and positive: "0 < q" and order: "p \<le> q"
    and chars: "xs \<noteq> []" and hi: "p = postfix_precedence \<Longrightarrow> q = postfix_precedence"
  shows "expression_front p e (xs @ ys) (ts @ us)"
proof -
  obtain t tail where ts: "ts = t # tail"
    using start unfolding expression_front_def expression_tail_tokens_def by (cases ts; auto)
  have stable: "starts_block_expression (ts @ us) = starts_block_expression ts"
  proof (cases t)
    case (Atom k s)
    then show ?thesis by (cases k; simp add: ts)
  next
    case (Group d body)
    then show ?thesis by (cases d; simp add: ts)
  qed
  have le: "unary_precedence \<le> p \<Longrightarrow> unary_precedence \<le> q" using order by arith
  have first: "hd (xs @ ys) = hd xs" using chars by simp
  have hd: "hd (ts @ us) = hd ts" by (simp add: ts)
  show ?thesis using start positive le hi unfolding expression_front_def expression_tail_tokens_def
    by (simp only: stable first hd append_is_Nil_conv; blast)
qed

lemma expression_image_infix:
  assumes valid: "infix_supported op" and left: "expression_image tab l" and right: "expression_image tab r"
  shows "expression_image tab (infix_ast op l r)"
proof -
  let ?x = "expression_text tab (printed_left_binding op l) l"
  let ?y = "expression_text tab (right_binding op) r"
  obtain ls where lhs: "expression_piece tab (printed_left_binding op l) l ?x ls"
    by (rule expression_image_at[OF left printed_binding_range(2)])
  obtain rs where rhs: "expression_piece tab (right_binding op) r ?y rs"
    by (rule expression_image_at[OF right infix_binding_below_postfix(2)])
  have left: "scanned_expression tab ?x ls" "expression_front (printed_left_binding op l) l ?x ls"
     "reads_to_suffix tab (printed_left_binding op l) ls l" "ty_sym ''=>'' \<notin> set ls"
    using lhs unfolding expression_piece_def by blast+
  have right: "scanned_expression tab ?y rs" "reads_to_suffix tab (right_binding op) rs r"
     "ty_sym ''=>'' \<notin> set rs" "last rs \<noteq> ty_sym '',''" "rs \<noteq> []"
    using rhs unfolding expression_piece_def expression_front_def expression_tail_tokens_def by blast+
  have chars: "?x \<noteq> []" using left(1) unfolding scanned_expression_def by auto
  have positive: "0 < printed_left_binding op l"
    using infix_binding[of op] printed_binding_range(1)[of op l] by arith
  let ?xs = "?x @ '' '' @ infix_spelling op @ '' '' @ ?y"
  let ?ts = "ls @ ty_sym (infix_spelling op) # rs"
  show ?thesis
  proof (rule expression_image_by_precedence[OF print_infix_expression, where ts="?ts"])
    fix p
    assume p: "p \<le> infix_strength op"
    have order: "p \<le> printed_left_binding op l" by (rule order_trans[OF p printed_binding_range(1)])
    have low: "p \<noteq> postfix_precedence" using p infix_strength_below_postfix[of op] by arith
    have front: "expression_front p (infix_ast op l r) ?xs ?ts"
      by (rule expression_front_extend[OF left(2) positive order chars]; simp add: low)
    have last: "last ?ts \<noteq> ty_sym '',''" using right(4,5) by simp
    have neq: "''=>'' \<noteq> infix_spelling op" by (metis binary_infix_is_not_arrow)
    have arrow: "ty_sym ''=>'' \<notin> set ?ts" using left(4) right(3)
      by (simp add: ty_sym_def neq)
    show "expression_piece tab p (infix_ast op l r) ?xs ?ts"
      using scanned_operator[OF left(1) right(1) valid] front last arrow low
        reads_to_suffix_infix[OF valid p left(3) right(2)] unfolding expression_piece_def by blast
  qed
qed

lemma scan_receiver_operation:
  assumes scan: "receiver_scan xs ts" and valid: "operation_valid tab op"
  shows "receiver_scan (xs @ operation_text op) (ts @ postfix_segment_tokens (operation_segment tab op))"
proof -
  obtain k where count: "k \<le> length xs"
    and step: "\<forall>n c rest a st. postfix_end_char c \<longrightarrow>
        lx_scan (k + n) (xs @ c # rest) a st = lx_scan n (c # rest) (rev ts @ a) st"
    using scan unfolding receiver_scan_def by blast
  obtain d ds where start: "operation_text op = d # ds" and d: "d = CHR ''.'' \<or> d = CHR ''['' \<or> d = CHR ''(''"
    by (rule operation_start)
  have stop: "postfix_end_char d" using d unfolding postfix_end_char_def by blast
  let ?us = "postfix_segment_tokens (operation_segment tab op)"
  show ?thesis unfolding receiver_scan_def
  proof (intro exI[of _ "k + operation_steps op"] conjI allI impI)
    show "k + operation_steps op \<le> length (xs @ operation_text op)"
      unfolding length_append by (rule add_mono[OF count operation_step_budget[OF valid]])
  next
    fix n c rest a st
    assume edge: "postfix_end_char c"
    show "lx_scan (k + operation_steps op + n) ((xs @ operation_text op) @ c # rest) a st =
        lx_scan n (c # rest) (rev (ts @ ?us) @ a) st"
      by (simp only: add.assoc append_assoc start append_Cons step[rule_format, OF stop]
        scan_postfix_operation[OF valid edge, unfolded start append_Cons] rev_append)
  qed
qed

lemma receiver_standard_scan:
  assumes "receiver_scan xs ts"
  shows "\<exists>n. scans_as n xs ts \<and> n \<le> length xs"
proof -
  obtain k where bound: "k \<le> length xs"
    and scan: "\<forall>n c rest a st. postfix_end_char c \<longrightarrow>
        lx_scan (k + n) (xs @ c # rest) a st = lx_scan n (c # rest) (rev ts @ a) st"
    using assms unfolding receiver_scan_def by blast
  have "scans_as k xs ts" unfolding scans_as_def
    by (intro allI impI; rule scan[rule_format]; auto simp: postfix_end_char_def)
  with bound show ?thesis by blast
qed

lemma expression_piece_postfix:
  assumes recv: "expression_piece tab postfix_precedence x xs ts"
    and valid: "operation_valid tab op" and prec: "p \<le> postfix_precedence"
    and named: "printed_token_names_known tab (postfix_segment_tokens (operation_segment tab op))"
    and parse: "reads_to_suffix tab p (ts @ postfix_segment_tokens (operation_segment tab op)) e"
  shows "expression_piece tab p e (xs @ operation_text op) (ts @ postfix_segment_tokens (operation_segment tab op))"
proof -
  let ?us = "postfix_segment_tokens (operation_segment tab op)"
  have scan: "scanned_expression tab xs ts" and head: "expression_front postfix_precedence x xs ts"
    and arrow: "ty_sym ''=>'' \<notin> set ts" and lex: "receiver_scan xs ts"
    using recv unfolding expression_piece_def by blast+
  have full: "receiver_scan (xs @ operation_text op) (ts @ ?us)" by (rule scan_receiver_operation[OF lex valid])
  have semi: "ty_sym '';'' \<notin> set ?us"
    using program_tokens_no_semicolon[where tab=tab and ops="[op]" and f="Number 0"]
    by (simp add: program_tokens_def postfix_chain_tokens_def)
  have ne: "?us \<noteq> []" using operation_segment_valid[OF valid] unfolding postfix_segment_valid_def by blast
  have last: "last (ts @ ?us) \<noteq> ty_sym '',''"
    using postfix_argument_end[where tab=tab and ops="[op]" and base="Number 0"] ne
    by (simp add: program_tokens_def postfix_chain_tokens_def)
  have front: "expression_front p e (xs @ operation_text op) (ts @ ?us)"
    by (rule expression_front_extend[OF head _ prec]; use scan in \<open>auto simp: postfix_precedence_def scanned_expression_def\<close>)
  have ready: "scanned_expression tab (xs @ operation_text op) (ts @ ?us)"
    using receiver_standard_scan[OF full] scan named semi unfolding scanned_expression_def
    by (auto simp: printed_token_names_known_def)
  have clean: "ty_sym ''=>'' \<notin> set (ts @ ?us)" using arrow segment_tokens_no_arrow[of tab op] by simp
  show ?thesis using ready front last full parse clean unfolding expression_piece_def by blast
qed

lemma expression_image_postfix:
  assumes image: "expression_image tab x" and valid: "operation_valid tab op"
    and recv: "operation_receiver tab x op"
    and named: "printed_token_names_known tab (postfix_segment_tokens (operation_segment tab op))"
  shows "expression_image tab (postfix_segment_ast (operation_segment tab op) x)"
  unfolding expression_image_def
proof (intro allI impI)
  fix p
  assume p: "p \<le> postfix_precedence"
  let ?xs = "expression_text tab postfix_precedence x"
  let ?seg = "operation_segment tab op"
  obtain ts where piece: "expression_piece tab postfix_precedence x ?xs ts"
    by (rule expression_image_at[OF image order_refl])
  have read: "reads_to_suffix tab postfix_precedence ts x" using piece unfolding expression_piece_def by blast
  have parsed: "reads_to_suffix tab p (ts @ postfix_segment_tokens ?seg) (postfix_segment_ast ?seg x)"
    by (rule reads_to_suffix_postfix[OF read p valid]; use recv in auto)
  show "\<exists>us. expression_piece tab p (postfix_segment_ast ?seg x) (expression_text tab p (postfix_segment_ast ?seg x)) us"
    unfolding operation_printer[OF valid recv p]
    by (rule exI; rule expression_piece_postfix[OF piece valid p named parsed])
qed

private lemma no_comma_at_type_end:
  assumes valid: "type_path_tree_valid tab f"
  shows "let ts = complete_type_prefix_tokens (type_path_tree_prefix f)
      in ts \<noteq> [] \<and> last ts \<noteq> ty_sym '',''"
  using valid
proof (induction f)
  case (TypePathTree p fs)
  have path: "plain_path_valid tab p" using TypePathTree.prems by simp
  show ?case
  proof (cases "fs = []")
    case True
    have "ty_sym '','' \<notin> set (written_path_tokens ns)" for ns :: "(string \<times> sym_id) list"
      by (induction ns; auto simp: ty_sym_def)
    then have clear: "ty_sym '','' \<notin> set (plain_type_tokens p)"
      by (cases p; simp add: ty_sym_def)
    have ne: "plain_type_tokens p \<noteq> []" by (rule plain_path_tokens_nonempty'[OF path])
    have last: "last (plain_type_tokens p) \<noteq> ty_sym '',''" using last_in_set[OF ne] clear by auto
    show ?thesis using ne last by (simp add: True complete_type_prefix_tokens_def type_path_prefix_def)
  next
    case False
    have ends: "0 < k \<Longrightarrow> closing_angle_tokens k \<noteq> []" "ty_sym '','' \<notin> set (closing_angle_tokens k)" for k
      by (induction k rule: closing_angle_tokens.induct; simp add: ty_sym_def)+
    let ?n = "type_closing_count (type_path_tree_prefix (TypePathTree p fs))"
    have pos: "0 < ?n" by (simp add: False generic_type_path_prefix_def Let_def)
    have ne: "closing_angle_tokens ?n \<noteq> []" by (rule ends(1)[OF pos])
    have last: "last (closing_angle_tokens ?n) \<noteq> ty_sym '',''" using last_in_set[OF ne] ends(2)[of ?n] by auto
    show ?thesis unfolding complete_type_prefix_tokens_def Let_def
      by (simp only: last_append append_is_Nil_conv ne last if_False simp_thms)
  qed
next
  case (ReferenceTypeTree k l m f)
  have tail: "complete_type_prefix_tokens (type_path_tree_prefix f) \<noteq> []"
    "last (complete_type_prefix_tokens (type_path_tree_prefix f)) \<noteq> ty_sym '',''"
    using ReferenceTypeTree by (simp_all add: Let_def)
  show ?case using tail by (simp add: complete_type_prefix_tokens_def reference_run_prefix_def Let_def)
next
  case (CallableTypeTree fs ret)
  then show ?case by (auto simp: complete_type_prefix_tokens_def callable_type_prefix_def Let_def ty_sym_def)
next
  case (SquareTypeTree len f)
  show ?case by (cases len; simp add: complete_type_prefix_tokens_def ty_sym_def)
qed (simp_all add: complete_type_prefix_tokens_def tuple_type_prefix_def ty_sym_def)

lemma expression_image_cast:
  assumes image: "expression_image tab x" and valid: "type_path_tree_valid tab f"
    and keyword: "printed_token_names_known tab [token_name ''as'']"
  shows "expression_image tab (expr_node (ECast x (type_path_tree_ast tab f)))"
proof -
  let ?e = "expr_node (ECast x (type_path_tree_ast tab f))"
  let ?xs = "expression_text tab cast_precedence x"
  let ?ty = "complete_type_prefix_text (type_path_tree_prefix f)"
  let ?us = "complete_type_prefix_tokens (type_path_tree_prefix f)"
  let ?ys = "?xs @ '' as '' @ ?ty"
  have print: "expression_text tab p ?e = parenthesize p cast_precedence ?ys" for p
    by (simp add: expr_node_def print_type_path_tree[OF valid])
  have le: "cast_precedence \<le> postfix_precedence" unfolding cast_precedence_def postfix_precedence_def by arith
  obtain ts where piece: "expression_piece tab cast_precedence x ?xs ts"
    by (rule expression_image_at[OF image le])
  let ?tokens = "ts @ token_name ''as'' # ?us"
  have prior: "scanned_expression tab ?xs ts" and head: "expression_front cast_precedence x ?xs ts"
    and read: "reads_to_suffix tab cast_precedence ts x" and clean: "ty_sym ''=>'' \<notin> set ts"
    using piece unfolding expression_piece_def by blast+
  obtain k where raw: "scans_as k ?xs ts" "k \<le> length ?xs" using prior unfolding scanned_expression_def by blast
  have starts: "\<exists>x xs. ?ty = x # xs \<and> \<not> lx_space x" by (rule type_path_tree_character_start[OF valid]; blast)
  let ?n = "complete_type_prefix_steps (type_path_tree_prefix f)"
  have lex: "scans_as (k + 3 + ?n) ?ys ?tokens"
    unfolding token_name_def by (rule scan_cast_pieces[OF raw(1) type_path_tree_scans[OF valid] starts])
  have bound: "k + 3 + ?n \<le> length ?ys"
    using raw(2) complete_type_path_tree_width[OF valid] by (simp; arith)
  have markers: "ty_sym '';'' \<notin> set ?us" "ty_sym ''=>'' \<notin> set ?us"
    by (rule no_separator_punct_in_path_tree; simp)+
  have chars: "?xs \<noteq> []" using prior unfolding scanned_expression_def by auto
  have names: "printed_token_names_known tab ?tokens"
    using prior keyword complete_type_path_tree_names[OF valid]
    by (simp add: scanned_expression_def printed_token_names_known_def)
  have scan: "scanned_expression tab ?ys ?tokens"
    using prior names markers(1) lex bound unfolding scanned_expression_def
    by (auto simp: ty_sym_def token_name_def)
  have arrow: "ty_sym ''=>'' \<notin> set ?tokens" using clean markers(2) by (simp add: ty_sym_def token_name_def)
  have last: "last ?tokens \<noteq> ty_sym '',''" using no_comma_at_type_end[OF valid] by (simp add: Let_def)
  show ?thesis
  proof (rule expression_image_by_precedence[OF print, where ts="?tokens"])
    fix p assume p: "p \<le> cast_precedence"
    have low: "p \<noteq> postfix_precedence" using p by (simp add: cast_precedence_def postfix_precedence_def)
    have front: "expression_front p ?e ?ys ?tokens"
      by (rule expression_front_extend[OF head _ p chars]; simp add: cast_precedence_def low)
    show "expression_piece tab p ?e ?ys ?tokens"
      using front scan last arrow low reads_to_suffix_cast[OF read p valid]
      unfolding expression_piece_def by blast
  qed
qed

lemma expression_image_unary:
  assumes image: "expression_image tab e"
  shows "expression_image tab (expr_node (EUnOp op e))"
proof -
  let ?xs = "expression_text tab unary_precedence e"
  let ?ys = "unary_text op @ ?xs"
  let ?e = "expr_node (EUnOp op e)"
  have print: "expression_text tab p ?e = parenthesize p unary_precedence ?ys" for p
    by (simp add: expr_node_def)
  have le: "unary_precedence \<le> postfix_precedence" unfolding unary_precedence_def postfix_precedence_def by arith
  obtain ts where piece: "expression_piece tab unary_precedence e ?xs ts"
    by (rule expression_image_at[OF image le])
  let ?tokens = "ty_sym (unary_text op) # ts"
  have scan: "scanned_expression tab ?xs ts" and start: "expression_front unary_precedence e ?xs ts"
    and last: "last ts \<noteq> ty_sym '',''" and arrow: "ty_sym ''=>'' \<notin> set ts"
    and read: "reads_to_suffix tab unary_precedence ts e" using piece unfolding expression_piece_def by blast+
  have ne: "ts \<noteq> []" using start unfolding expression_front_def expression_tail_tokens_def by blast
  obtain k where k: "scans_as k ?xs ts" "k \<le> length ?xs" using scan unfolding scanned_expression_def by blast
  have first: "\<exists>c cs. ?xs = c # cs \<and> c \<noteq> CHR ''='' \<and> c \<noteq> CHR ''>''"
    using scan start unfolding scanned_expression_def expression_front_def by auto
  have bound: "Suc k \<le> length ?ys" using k(2) by (cases op; simp)
  have parsed: "\<exists>n. scans_as n ?ys ?tokens \<and> n \<le> length ?ys"
    by (rule exI[of _ "Suc k"]; rule conjI[OF scans_as_unary[OF k(1) first] bound])
  have names: "printed_token_names_known tab ?tokens" and semi: "ty_sym '';'' \<notin> set ?tokens"
    using scan by (cases op; simp add: scanned_expression_def printed_token_names_known_def ty_sym_def)+
  have lex: "scanned_expression tab ?ys ?tokens"
    using parsed names semi unfolding scanned_expression_def
    by (intro conjI; assumption | (cases op; simp add: lx_space_def))
  have clear: "last ?tokens \<noteq> ty_sym '',''" "ty_sym ''=>'' \<notin> set ?tokens"
    using last arrow ne by (cases op; simp add: ty_sym_def)+
  show ?thesis
  proof (rule expression_image_by_precedence[OF print, where ts="?tokens"])
    fix p assume p: "p \<le> unary_precedence"
    have low: "p \<noteq> postfix_precedence" using p unfolding unary_precedence_def postfix_precedence_def by arith
    have front: "expression_front p ?e ?ys ?tokens"
      by (cases op; simp add: expression_front_def expression_tail_tokens_def low token_name_def ty_sym_def)
    show "expression_piece tab p ?e ?ys ?tokens" unfolding expression_piece_def
      using lex front clear low reads_to_suffix_unary[OF read p] by blast
  qed
qed

lemma expression_image_borrow:
  assumes image: "expression_image tab e" and mode: "printed_token_names_known tab (borrow_mode_tokens m)"
  shows "expression_image tab (expr_node (EBorrow m e))"
proof -
  let ?xs = "expression_text tab (Suc unary_precedence) e"
  let ?ys = "''&'' @ mut_text m @ ?xs"
  let ?e = "expr_node (EBorrow m e)"
  have print: "expression_text tab p ?e = parenthesize p unary_precedence ?ys" for p
    by (simp add: expr_node_def)
  have hi: "Suc unary_precedence = postfix_precedence" unfolding unary_precedence_def postfix_precedence_def by arith
  have le: "Suc unary_precedence \<le> postfix_precedence" using hi by simp
  obtain ts where piece: "expression_piece tab (Suc unary_precedence) e ?xs ts"
    by (rule expression_image_at[OF image le])
  let ?tokens = "ty_sym ''&'' # borrow_mode_tokens m @ ts"
  have scan: "scanned_expression tab ?xs ts" and start: "expression_front (Suc unary_precedence) e ?xs ts"
    and last: "last ts \<noteq> ty_sym '',''" and arrow: "ty_sym ''=>'' \<notin> set ts"
    and read: "reads_to_suffix tab (Suc unary_precedence) ts e" using piece unfolding expression_piece_def by blast+
  have ne: "ts \<noteq> []" "hd ts \<noteq> token_name ''mut''"
    using start unfolding expression_front_def expression_tail_tokens_def by blast+
  obtain k where k: "scans_as k ?xs ts" "k \<le> length ?xs" using scan unfolding scanned_expression_def by blast
  have first: "\<exists>c cs. ?xs = c # cs \<and> \<not> lx_space c \<and> c \<noteq> CHR ''='' \<and> c \<noteq> CHR ''&''"
    using scan start hi unfolding scanned_expression_def expression_front_def by auto
  let ?n = "(if m = Mut then 3 else 1) + k"
  have bound: "?n \<le> length ?ys" using k(2) by (cases m; simp)
  have parsed: "\<exists>n. scans_as n ?ys ?tokens \<and> n \<le> length ?ys"
    by (rule exI[of _ ?n]; rule conjI[OF scans_as_borrow[OF k(1) first] bound])
  have names: "printed_token_names_known tab ?tokens" and semi: "ty_sym '';'' \<notin> set ?tokens"
    using scan mode by (cases m; simp add: scanned_expression_def printed_token_names_known_def ty_sym_def borrow_mode_tokens_def)+
  have lex: "scanned_expression tab ?ys ?tokens" using parsed names semi unfolding scanned_expression_def
    by (intro conjI; assumption | simp add: lx_space_def)
  have clear: "last ?tokens \<noteq> ty_sym '',''" "ty_sym ''=>'' \<notin> set ?tokens"
    using last arrow ne by (cases m; simp add: ty_sym_def borrow_mode_tokens_def)+
  show ?thesis
  proof (rule expression_image_by_precedence[OF print, where ts="?tokens"])
    fix p assume p: "p \<le> unary_precedence"
    have low: "p \<noteq> postfix_precedence" using p hi by arith
    have front: "expression_front p ?e ?ys ?tokens"
      by (simp add: expression_front_def expression_tail_tokens_def low token_name_def ty_sym_def)
    show "expression_piece tab p ?e ?ys ?tokens" unfolding expression_piece_def
      using lex front clear low reads_to_suffix_borrow[OF read p ne] by blast
  qed
qed

end

end
