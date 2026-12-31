theory Roundtrip_Source_Infix
  imports Roundtrip_Mixed_Infix
begin

context begin

lemma infix_scope_children:
  assumes "in_infix_scope (infix_ast op lhs rhs)"
  shows "in_infix_scope lhs" "in_infix_scope rhs"
  using assms by (cases op; auto simp: expr_node_def infix_ast_assignment split: option.splits intro: binary_scope_atom)+

lemma nested_infix_not_call:
  "\<not> source_nested_infix (expr_node (call_node tab lhs args))"
  using call_node_cases[of tab lhs args] by (elim disjE exE; simp add: expr_node_def)

lemma nested_infix_receiver:
  assumes read: "read_suffix n tab records p lhs ts = Some (e,rest)"
    and supported: "in_infix_scope e"
  shows "in_infix_scope lhs"
proof (rule read_suffix_preserves_receiver_property[where P="\<lambda>e. in_infix_scope e", OF read supported])
  fix x args
  assume "in_infix_scope (expr_node (call_node tab x args))"
  then show "in_infix_scope x"
    using nested_infix_not_call[of tab x args] projection_scope_call(1)[of tab x args] by blast
qed (auto simp: expr_node_def intro: binary_scope_atom)

definition infix_witness where
  "infix_witness tab e =
    (if source_projection_expr e then (\<exists>f ops. source_projection_form tab f ops e)
     else (\<exists>t. infix_source_valid tab t \<and> infix_tree_ast tab t = e))"

lemma infix_witness_tree:
  assumes formed: "infix_witness tab e"
  obtains t where "infix_source_valid tab t" "infix_tree_ast tab t = e"
proof (cases "source_projection_expr e")
  case False
  then show thesis using formed that unfolding infix_witness_def by auto
next
  case True
  obtain f ops where form: "source_projection_form tab f ops e"
    using formed True unfolding infix_witness_def by auto
  have result: "program_ast tab f ops = e" using form unfolding source_projection_form_def by simp
  show thesis
  proof (cases ops)
    case Nil
    have ast: "binary_ast f = e" using result unfolding Nil program_ast_def by simp
    show thesis by (rule that[of "TreeBinary f"]; use ast form in \<open>simp add: Nil\<close>)
  next
    case (Cons op more)
    have ne: "ops \<noteq> []" unfolding Cons by simp
    show thesis by (rule that[of "TreePostfix f ops"]; use ne form result in simp)
  qed
qed

lemma projection_step_receiver:
  assumes step: "source_suffix_transition n tab records p lhs ts node after"
    and supported: "source_projection_expr node"
  shows "source_projection_expr lhs"
  using step
proof (cases rule: source_suffix_transition.cases)
  case (infix_step op tail rhs written)
  then show ?thesis using supported by (cases op; auto simp: expr_node_def infix_ast_assignment
    split: option.splits intro: binary_scope_atom)
next
  case call
  then show ?thesis using supported projection_scope_call(1) by blast
qed (use supported in \<open>auto simp: expr_node_def\<close>)

lemma binary_infix_is_not_arrow [simp]: "infix_spelling b \<noteq> ''=>''"
proof (cases b)
  case (OrdinaryInfix op)
  then show ?thesis by (cases op; simp)
next
  case (AssignmentInfix op)
  then show ?thesis by (cases op; simp add: append_eq_Cons_conv split: bop.splits)
qed

private lemma binary_unary_is_not_arrow [simp]: "unary_text op \<noteq> ''=>''"
  by (cases op; simp)

private lemma binary_path_has_no_arrow [simp]:
  "Atom PunctTok ''=>'' \<notin> set (expression_path_tokens path)"
  using expression_path_other_punctuation[of "''=>''" path] by (simp add: ty_sym_def)

lemma binary_match_no_arrow: "ty_sym ''=>'' \<notin> set (binary_tokens p x)"
proof -
  have inequalities: "''=>'' \<noteq> unary_text u" for u
    by (metis binary_unary_is_not_arrow)
  have infix_no_arrow: "''=>'' \<noteq> infix_spelling f" for f
    by (metis binary_infix_is_not_arrow)
  show ?thesis
    by (induction x arbitrary: p; auto simp: panic_value_tokens_def token_name_def Let_def
        borrow_mode_tokens_def ty_sym_def inequalities infix_no_arrow split: if_splits)
qed


lemma segment_tokens_no_arrow:
  "ty_sym ''=>'' \<notin> set (postfix_segment_tokens (operation_segment tab op))"
proof (cases op)
  case (ProjectField m)
  then show ?thesis by (cases m; simp add: field_segment_def ty_sym_def)
next
  case (CallMethod name label ts args)
  have "ty_sym ''=>'' \<notin> set (method_type_tokens ts)"
    unfolding method_type_tokens_def
    by (cases "ts = []"; simp; rule turbofish_path_tree_no_marker; simp)
  then show ?thesis by (simp add: CallMethod typed_method_segment_def ty_sym_def)
qed (simp_all add: index_segment_def call_segment_def ty_sym_def)

private lemma infix_tree_no_arrow:
  "ty_sym ''=>'' \<notin> set (infix_tree_tokens tab p t)"
proof (induction t arbitrary: p)
  case (TreeBinary f)
  then show ?case by (simp add: binary_match_no_arrow)
next
  case (TreePostfix f ops)
  then show ?case by (simp add: program_tokens_def postfix_chain_tokens_def binary_match_no_arrow
    segment_tokens_no_arrow)
next
  case (TreeInfix op l r)
  have neq: "''=>'' \<noteq> infix_spelling op" by (metis binary_infix_is_not_arrow)
  show ?case using TreeInfix.IH neq
    by (cases "infix_strength op < p"; simp add: ty_sym_def Let_def)
qed

lemma infix_witness_argument:
  assumes witness: "infix_witness tab e"
  obtains a where "source_argument_form tab a e"
    "ty_sym '';'' \<notin> set (argument_tokens a)"
    "expression_tail_tokens (argument_tokens a)"
    "ty_sym ''=>'' \<notin> set (argument_tokens a)"
    "\<not> starts_block_expression (argument_tokens a)"
proof -
  obtain t where valid: "infix_source_valid tab t" and ast: "infix_tree_ast tab t = e"
    by (rule infix_witness_tree[OF witness])
  let ?ts = "infix_tree_tokens tab 0 t"
  let ?xs = "expression_text tab 0 e"
  have zero: "0 \<le> postfix_precedence" by simp
  have tree: "infix_tree_valid tab t" by (rule infix_source_parsable[OF valid])
  have parse: "parses_operand tab 0 ?ts e" using parse_infix_tree[OF tree zero] unfolding ast .
  have scanned: "scanned_expression tab ?xs ?ts" using infix_tree_scan[OF valid zero] unfolding ast .
  obtain n where lex: "scans_as n ?xs ?ts" "n \<le> length ?xs" and first: "?xs \<noteq> []" "\<not> lx_space (hd ?xs)"
    and named: "printed_token_names_known tab ?ts" and clean: "ty_sym '';'' \<notin> set ?ts"
    using scanned unfolding scanned_expression_def by auto
  let ?a = "\<lparr>argument_ast = e, argument_text = ?xs, argument_tokens = ?ts, argument_steps = n\<rparr>"
  have form: "source_argument_form tab ?a e" using lex first named parse infix_tree_last_not_comma[of tab 0 t]
    by (simp add: source_argument_form_def printed_argument_valid_def)
  have head: "expression_tail_tokens ?ts" "\<not> starts_block_expression ?ts"
    using infix_tree_head_tokens[OF tree, of 0 "[]"] by simp_all
  show thesis by (rule that[OF form]; use clean head infix_tree_no_arrow[of tab 0 t] in simp)
qed



lemma read_infix_witness_step:
  assumes step: "source_suffix_transition n tab records p lhs ts node after"
    and scope: "in_infix_scope node"
    and source: "list_all (source_token_valid tab) ts"
    and left: "infix_witness tab lhs"
    and child: "\<And>rec q tokens x rest. read_expr n tab rec q tokens = Some (x,rest) \<Longrightarrow>
       in_infix_scope x \<Longrightarrow> list_all (source_token_valid tab) tokens \<Longrightarrow>
       infix_witness tab x \<and> list_all (source_token_valid tab) rest"
  shows "infix_witness tab node \<and> list_all (source_token_valid tab) after"
proof (cases "source_projection_expr node")
  case True
  have receiver: "source_projection_expr lhs" by (rule projection_step_receiver[OF step True])
  obtain f ops where form: "source_projection_form tab f ops lhs"
    using left receiver unfolding infix_witness_def by auto
  have "\<exists>g gs. source_projection_form tab g gs node \<and> list_all (source_token_valid tab) after"
  proof (rule projection_source_step[OF step True source form])
    fix ts x rest
    assume read: "read_expr n tab True 0 ts = Some (x,rest)" and arg: "source_value_argument x"
      and src: "list_all (source_token_valid tab) ts"
    show "\<exists>f. source_argument_form tab f x \<and> list_all (source_token_valid tab) rest"
      using arg unfolding source_value_argument_def
    proof
      assume inside: "in_infix_scope x"
      have witness: "infix_witness tab x" and after: "list_all (source_token_valid tab) rest"
        using child[OF read inside src] by simp_all
      obtain a where "source_argument_form tab a x" by (rule infix_witness_argument[OF witness])
      then show ?thesis using after by blast
    next
      assume generic: "source_generic_path_value x"
      show ?thesis using read_source_generic_path_argument[OF read generic src] unfolding source_argument_form_def by blast
    qed
  qed
  then show ?thesis unfolding infix_witness_def using True by auto
next
  case False
  have nested: "source_nested_infix node" using scope False by blast
  from step obtain op spelling before rhs where
    input: "ts = Atom PunctTok spelling # before"
    and operator: "infix_supported op" and rhs: "read_expr n tab records (right_binding op) before = Some (rhs,after)"
    and result: "node = infix_ast op lhs rhs"
  proof (cases rule: source_suffix_transition.cases)
    case infix_step
    show thesis by (rule that[OF infix_step(1,3,5,2)])
  next
    case call
    then show thesis using nested nested_infix_not_call by blast
  qed (use nested in \<open>auto simp: expr_node_def\<close>)
  have before: "list_all (source_token_valid tab) before" using source unfolding input by simp
  have right: "infix_witness tab rhs" and after: "list_all (source_token_valid tab) after"
    using child[OF rhs infix_scope_children(2)[OF scope[unfolded result]] before] by simp_all
  obtain l where l: "infix_source_valid tab l" "infix_tree_ast tab l = lhs" by (rule infix_witness_tree[OF left])
  obtain r where r: "infix_source_valid tab r" "infix_tree_ast tab r = rhs" by (rule infix_witness_tree[OF right])
  have "infix_source_valid tab (TreeInfix op l r) \<and> infix_tree_ast tab (TreeInfix op l r) = node"
    using operator l r result by simp
  then show ?thesis using after unfolding infix_witness_def if_not_P[OF False] by blast
qed

lemma read_infix_witness_suffix:
  assumes read: "read_suffix n tab records p lhs tokens = Some (e,rest)"
    and scope: "in_infix_scope e"
    and source: "list_all (source_token_valid tab) tokens"
    and left: "infix_witness tab lhs"
    and child: "\<And>m rec q ts x tail. m < n \<Longrightarrow> read_expr m tab rec q ts = Some (x,tail) \<Longrightarrow>
       in_infix_scope x \<Longrightarrow> list_all (source_token_valid tab) ts \<Longrightarrow>
       infix_witness tab x \<and> list_all (source_token_valid tab) tail"
  shows "infix_witness tab e \<and> list_all (source_token_valid tab) rest"
  using read source left child
proof (induction n arbitrary: lhs tokens)
  case 0
  then show ?case by simp
next
  case (Suc n)
  from read_source_suffix_step[OF Suc.prems(1)] show ?case
  proof (elim disjE exE conjE)
    assume "lhs = e" "tokens = rest"
    with Suc.prems(2,3) show ?thesis by simp
  next
    fix node after
    assume step: "source_suffix_transition n tab records p lhs tokens node after"
      and suffix: "read_suffix n tab records p node after = Some (e,rest)"
    have supported: "in_infix_scope node" by (rule nested_infix_receiver[OF suffix scope])
    have result: "infix_witness tab node \<and> list_all (source_token_valid tab) after"
      by (rule read_infix_witness_step[OF step supported Suc.prems(2,3)];
          rule Suc.prems(4)[OF lessI]; assumption)
    show ?thesis
    proof (rule Suc.IH[OF suffix result[THEN conjunct2] result[THEN conjunct1]])
      fix m rec q ts x tail
      assume size: "m < n" and parse: "read_expr m tab rec q ts = Some (x,tail)"
        and arg: "in_infix_scope x" and valid: "list_all (source_token_valid tab) ts"
      have small: "m < Suc n" using size by simp
      show "infix_witness tab x \<and> list_all (source_token_valid tab) tail"
        by (rule Suc.prems(4)[OF small parse arg valid])
    qed
  qed
qed

lemma read_infix_witness:
  assumes read: "read_expr n tab records p tokens = Some (e,rest)"
    and scope: "in_infix_scope e" and source: "list_all (source_token_valid tab) tokens"
  shows "infix_witness tab e \<and> list_all (source_token_valid tab) rest"
  using assms
proof (induction n arbitrary: records p tokens e rest rule: less_induct)
  case (less n)
  obtain k where n: "n = Suc k" using less.prems(1) by (cases n; auto)
  obtain lhs tail where prefix: "read_prefix k tab records tokens = Some (lhs,tail)"
    and suffix: "read_suffix k tab records p lhs tail = Some (e,rest)"
    using less.prems(1) unfolding n by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have lhs: "in_infix_scope lhs" by (rule nested_infix_receiver[OF suffix less.prems(2)])
  have entry: "infix_witness tab lhs \<and> list_all (source_token_valid tab) tail"
  proof (cases "source_binary_expr lhs")
    case True
    obtain f where f: "expression_form tab f lhs" and tail: "list_all (source_token_valid tab) tail"
      using read_source_binary_prefix_form[OF prefix True less.prems(3)] by blast
    show ?thesis using source_projection_base[OF f] tail
      unfolding infix_witness_def if_P[OF binary_scope_atom[OF True]] by blast
  next
    case False
    obtain node where lhs_node: "lhs = expr_node node" and kind: "suffix_created_node node"
    proof (cases lhs)
      case (Expr k ann)
      have shape: "ann = None \<and> suffix_created_node k"
        using lhs False unfolding Expr by (cases k; cases ann; simp_all)
      show thesis by (rule that[of k]; use Expr shape in \<open>simp add: expr_node_def\<close>)
    qed
    obtain m inside after where k: "k = Suc m" and layout: "tokens = Group Round inside # tail"
      and innermost: "read_expr m tab True 0 inside = Some (lhs,after)"
      using read_source_suffix_created_prefix[OF prefix[unfolded lhs_node] kind] lhs_node by blast
    have inside: "list_all (source_token_valid tab) inside" and tail: "list_all (source_token_valid tab) tail"
      using less.prems(3) unfolding layout by (simp_all add: source_token_valid_def list_all_iff)
    have size: "m < n" unfolding n k by simp
    show ?thesis using less.IH[OF size innermost lhs inside] tail by blast
  qed
  show ?case
  proof (rule read_infix_witness_suffix[OF suffix less.prems(2) entry[THEN conjunct2] entry[THEN conjunct1]])
    fix m rec q ts x tail
    assume size: "m < k" and parse: "read_expr m tab rec q ts = Some (x,tail)"
      and arg: "in_infix_scope x" and valid: "list_all (source_token_valid tab) ts"
    have small: "m < n" using size unfolding n by simp
    show "infix_witness tab x \<and> list_all (source_token_valid tab) tail"
      by (rule less.IH[OF small parse arg valid])
  qed
qed

lemma nonblock_argument_certificate:
  assumes form: "source_argument_form tab a e" and clean: "ty_sym '';'' \<notin> set (argument_tokens a)"
    and tokens: "expression_tail_tokens (argument_tokens a)" and nonblock: "\<not> starts_block_expression (argument_tokens a)"
  obtains head where "printed_block_valid tab head"
    "printed_block_ast head = Body [] (Some e)"
    "printed_token_names_known tab (printed_block_tokens head)"
    "ty_sym '';'' \<notin> set (printed_block_tokens head)"
    "\<not> ty_starts (ty_sym '';'') (printed_block_tokens head)"
    "parses_operand tab 0 (printed_block_tokens head) e"
    "expression_tail_tokens (printed_block_tokens head)"
    "\<not> starts_block_expression (printed_block_tokens head)"
proof -
  let ?ts = "argument_tokens a"
  let ?xs = "argument_text a"
  let ?n = "argument_steps a"
  let ?form = "printed_expression_tail e ?xs ?ts ?n"
  have print: "expression_text tab 0 e = ?xs" and lex: "scans_as ?n ?xs ?ts" "?n \<le> length ?xs"
    and first: "?xs \<noteq> []" "\<not> lx_space (hd ?xs)" and reads: "parses_operand tab 0 ?ts e"
    and named: "printed_token_names_known tab ?ts"
    using form unfolding source_argument_form_def printed_argument_valid_def by auto
  have stmt: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ?ts = Some (e,[])"
    if budget: "4 * weight ?ts + 2 \<le> n" for n
  proof -
    have enough: "4 * weight ?ts + 2 \<le> Suc n" using budget by simp
    have boundary: "operator_boundary 0 []" by simp
    have result: "read_expr (Suc n) tab True 0 (?ts @ []) = Some (e,[])"
      by (rule reads[unfolded parses_operand_def, rule_format, OF enough boundary])
    show ?thesis using result unfolding read_statement_expr_def
      by (simp only: append_Nil2 read_expr.simps(2) nonblock simp_thms if_False)
  qed
  have valid: "printed_block_valid tab ?form"
    by (rule printed_expression_tail_valid[OF print lex first tokens stmt])
  have start: "\<not> ty_starts (ty_sym '';'') ?ts"
  proof -
    have "ty_same_atom (ty_sym '';'') t \<Longrightarrow> t = ty_sym '';''" for t
      by (cases t; simp add: ty_sym_def)
    then show ?thesis using clean by (cases ?ts; auto)
  qed
  show thesis using that[OF valid] named clean start reads tokens nonblock unfolding printed_expression_tail_def by simp
qed

lemma infix_source_certificate:
  assumes "infix_witness tab e"
  obtains head where "printed_block_valid tab head"
    "printed_block_ast head = Body [] (Some e)"
    "printed_token_names_known tab (printed_block_tokens head)"
    "ty_sym '';'' \<notin> set (printed_block_tokens head)"
    "\<not> ty_starts (ty_sym '';'') (printed_block_tokens head)"
    "parses_operand tab 0 (printed_block_tokens head) e"
    "expression_tail_tokens (printed_block_tokens head)"
    "\<not> starts_block_expression (printed_block_tokens head)"
proof -
  obtain a where arg: "source_argument_form tab a e" "ty_sym '';'' \<notin> set (argument_tokens a)"
    "expression_tail_tokens (argument_tokens a)" "\<not> starts_block_expression (argument_tokens a)"
    by (rule infix_witness_argument[OF assms])
  show thesis by (rule nonblock_argument_certificate[OF arg]; rule that)
qed

lemma nested_infix_is_nonblock:
  assumes "source_nested_infix e"
  shows "\<not> block_expression e"
proof (cases e)
  case (Expr k ann)
  then show ?thesis using assms unfolding Expr by (cases k; cases ann; simp_all)
qed

lemma read_source_projection_program:
  assumes read: "read_expr n tab records p tokens = Some (e,rest)"
    and supported: "source_projection_expr e" and input: "list_all (source_token_valid tab) tokens"
  shows "\<exists>f ops. source_projection_form tab f ops e \<and> list_all (source_token_valid tab) rest"
  using read_infix_witness[OF read disjI1[OF supported] input]
  unfolding infix_witness_def if_P[OF supported] by blast

lemma read_source_value_argument:
  assumes read: "read_expr n tab records q ts = Some (e,rest)"
    and shape: "source_value_argument e" and source: "list_all (source_token_valid tab) ts"
  shows "\<exists>a. source_argument_form tab a e \<and> ty_sym '';'' \<notin> set (argument_tokens a) \<and>
    list_all (source_token_valid tab) rest"
  using shape unfolding source_value_argument_def
proof
  assume covered: "in_infix_scope e"
  have witness: "infix_witness tab e" and rest: "list_all (source_token_valid tab) rest"
    using read_infix_witness[OF read covered source] by simp_all
  obtain a where "source_argument_form tab a e" "ty_sym '';'' \<notin> set (argument_tokens a)"
    by (rule infix_witness_argument[OF witness])
  then show ?thesis using rest by blast
next
  assume generic: "source_generic_path_value e"
  show ?thesis using read_source_generic_path_argument[OF read generic source] unfolding source_argument_form_def by blast
qed

lemma prepend_parsed_expression_statement:
  assumes head: "printed_block_valid tab head"
    and ast: "printed_block_ast head = Body [] (Some e)"
    and parser: "parses_operand tab 0 (printed_block_tokens head) e"
    and tokens: "expression_tail_tokens (printed_block_tokens head)"
    and nonblock: "\<not> starts_block_expression (printed_block_tokens head)"
    and tail: "printed_block_valid tab tail"
  shows "printed_block_valid tab (prepend_statement_fragment (SExpr e True)
     (printed_block_content head) (printed_block_tokens head) (printed_block_steps head) tail)"
proof -
  let ?text = "printed_block_content head"
  let ?ts = "printed_block_tokens head"
  let ?steps = "printed_block_steps head"
  have print: "statement_text tab (SExpr e True) = ?text @ '';''"
  proof -
    have "braces (expression_text tab 0 e) = braces ?text"
      using print_printed_block[OF head] unfolding ast by simp
    then show ?thesis by (simp add: braces_injective)
  qed
  have body: "?text \<noteq> []" "\<not> lx_space (hd ?text)"
    "scans_as ?steps ?text ?ts"
    using head tokens unfolding printed_block_valid_def expression_tail_tokens_def
    by (auto split: if_splits)
  have reads: "read_rust_block (Suc n) tab (?ts @ ty_sym '';'' # after) = Some (Body (SExpr e True # ss) tail)"
    if fuel: "4 * weight ?ts + 2 \<le> n"
      and after: "read_rust_block n tab after = Some (Body ss tail)"
    for n after ss tail
  proof -
    let ?edge = "ty_sym '';'' # after"
    have budget: "4 * weight ?ts + 2 \<le> Suc n" using fuel by simp
    have edge: "operator_boundary 0 ?edge" by (simp add: ty_sym_def)
    have replay: "read_expr (Suc n) tab True 0 (?ts @ ?edge) = Some (e,?edge)"
      by (rule parser[unfolded parses_operand_def, rule_format, OF budget edge])
    obtain first following where layout: "?ts = first # following"
      using tokens unfolding expression_tail_tokens_def by (cases ?ts; auto)
    have not_block: "\<not> starts_block_expression (?ts @ ?edge)"
    proof (cases first)
      case (Atom k s)
      then show ?thesis using nonblock unfolding layout Atom by (cases k; simp)
    next
      case (Group d body)
      then show ?thesis using nonblock unfolding layout Group by (cases d; simp)
    qed
    have actual: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) (?ts @ ?edge)
        = Some (e,?edge)"
      using replay unfolding read_statement_expr_def
      by (simp only: read_expr.simps(2) not_block simp_thms if_False)
    show ?thesis by (rule read_expression_statement_at_semicolon[OF actual tokens after])
  qed
  show ?thesis by (rule prepend_statement_fragment_valid[OF print body(1,2) printed_block_fuel[OF head] body(3) reads tail])
qed

end

end
