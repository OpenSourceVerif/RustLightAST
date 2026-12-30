theory Roundtrip_Mixed_Infix
  imports Roundtrip_Projection_Statements
begin

context begin

lemma postfix_chain_count:
  assumes "list_all (postfix_segment_valid tab) segments"
  shows "length segments \<le> weight (postfix_chain_tokens segments)"
  using assms
proof (induction segments)
  case Nil
  then show ?case by (simp add: postfix_chain_tokens_def)
next
  case (Cons segment segments)
  let ?head = "postfix_segment_tokens segment"
  have "?head \<noteq> []" using Cons.prems by (simp add: postfix_segment_valid_def)
  then obtain first tail where "?head = first # tail" by (cases ?head; simp)
  then have head: "0 < weight ?head" by (cases first; simp)
  have tail: "length segments \<le> weight (postfix_chain_tokens segments)"
    using Cons.prems by (simp add: Cons.IH)
  show ?case using head tail by (simp add: postfix_chain_tokens_def; arith)
qed

lemma postfix_program_count:
  assumes "list_all (operation_valid tab) ops"
  shows "length ops \<le> weight (program_tokens tab base ops)"
proof -
  have valid: "list_all (postfix_segment_valid tab) (map (operation_segment tab) ops)"
    using assms by (auto simp: list_all_iff intro: operation_segment_valid)
  have count: "length ops \<le> weight (postfix_chain_tokens (map (operation_segment tab) ops))"
    using postfix_chain_count[OF valid] by simp
  then show ?thesis by (simp add: program_tokens_def)
qed

lemma read_postfix_program_then_suffix:
  assumes base: "binary_tree_valid tab e" and ops: "list_all (operation_valid tab) ops"
    and nonempty: "ops \<noteq> []"
    and ready: "postfix_chain_ready (binary_ast e) (map (operation_segment tab) ops) rest"
    and prec: "p \<le> postfix_precedence"
    and fuel: "4 * weight (program_tokens tab e ops) + 2 \<le> n"
  shows "read_expr n tab True p (program_tokens tab e ops @ rest) =
      read_suffix (n - Suc (length ops)) tab True p (program_ast tab e ops) rest"
proof -
  let ?segments = "map (operation_segment tab) ops"
  let ?tail = "postfix_chain_tokens ?segments"
  let ?head = "binary_tokens postfix_precedence e"
  obtain k where n: "n = Suc k" using fuel by (cases n; auto)
  have edge: "postfix_prefix_boundary (?tail @ rest)"
  proof (cases ops)
    case Nil
    with nonempty show ?thesis by simp
  next
    case (Cons op more)
    show ?thesis unfolding Cons postfix_chain_tokens_def list.map concat.simps
      by (cases op; simp add: postfix_prefix_boundary_def field_segment_def index_segment_def
          call_segment_def typed_method_segment_def)
  qed
  have bound: "4 * weight ?head \<le> k" and tail_bound: "4 * weight ?tail + 1 \<le> k"
    using fuel unfolding program_tokens_def weight_append n by arith+
  have head: "read_prefix k tab True (?head @ (?tail @ rest)) = Some (binary_ast e,?tail @ rest)"
    by (rule read_binary_receiver[OF base bound edge])
  have valid: "list_all (postfix_segment_valid tab) ?segments"
    using ops by (auto simp: list_all_iff intro: operation_segment_valid)
  have ast: "fold postfix_segment_ast ?segments (binary_ast e) = program_ast tab e ops"
    by (simp add: program_ast_def fold_map)
  show ?thesis unfolding n program_tokens_def read_expr.simps(2)
    by (simp only: append_assoc head Option.bind.simps prod.case read_postfix_chain[OF valid ready prec tail_bound]
      ast length_map diff_Suc_Suc)
qed

lemma postfix_operator_boundary:
  assumes "operator_boundary p rest"
  shows "\<not> ty_starts (ty_sym ''::'') rest" "\<And>b tail. rest \<noteq> Group Round b # tail"
proof -
  show "\<not> ty_starts (ty_sym ''::'') rest"
    using assms by (cases rest; auto simp: ty_sym_def assignment_tokens_def read_operator_def operators_code
      split: lexeme.splits lex_kind.splits)
  show "\<And>b tail. rest \<noteq> Group Round b # tail" using assms by auto
qed

lemma postfix_program_parses_operand:
  assumes e: "binary_tree_valid tab e" and ops: "list_all (operation_valid tab) ops" "ops \<noteq> []"
    and receivers: "projection_receivers tab (binary_ast e) ops"
    and p: "p \<le> postfix_precedence"
  shows "parses_operand tab p (program_tokens tab e ops) (program_ast tab e ops)"
  unfolding parses_operand_def
proof (intro allI impI)
  fix n rest
  assume fuel: "4 * weight (program_tokens tab e ops) + 2 \<le> n"
    and rest: "operator_boundary p rest"
  have ready: "postfix_chain_ready (binary_ast e) (map (operation_segment tab) ops) rest"
    by (rule projection_program_ready_at_boundary[OF receivers postfix_operator_boundary[OF rest]])
  show "read_expr n tab True p (program_tokens tab e ops @ rest) = Some (program_ast tab e ops,rest)"
    unfolding read_postfix_program_then_suffix[OF e ops ready p fuel]
    by (rule operator_stop[OF rest])
qed

lemma print_infix_with_safe_left:
  assumes left: "\<not> ends_in_cast l"
  shows "expression_text tab p (infix_ast op l r) =
    parenthesize p (infix_strength op)
      (expression_text tab (left_binding op) l @ '' '' @ infix_spelling op @ '' '' @
       expression_text tab (right_binding op) r)"
proof (cases op)
  case (OrdinaryInfix b)
  then show ?thesis using left by (cases b; simp add: expr_node_def lhs_precedence_def)
next
  case (AssignmentInfix b)
  then show ?thesis by (cases b; simp add: expr_node_def)
qed

lemma infix_binding_below_postfix:
  "left_binding op \<le> postfix_precedence" "right_binding op \<le> postfix_precedence"
proof -
  have "left_binding op \<le> postfix_precedence \<and> right_binding op \<le> postfix_precedence"
  proof (cases op)
    case (OrdinaryInfix b)
    then show ?thesis by (cases b; simp add: lhs_precedence_def postfix_precedence_def)
  next
    case (AssignmentInfix b)
    then show ?thesis by (simp add: postfix_precedence_def)
  qed
  then show "left_binding op \<le> postfix_precedence" "right_binding op \<le> postfix_precedence" by simp_all
qed

lemma program_ast_no_cast:
  "\<not> ends_in_cast (program_ast tab e ops)"
proof (cases ops rule: rev_cases)
  case Nil
  then show ?thesis by (simp add: program_ast_def binary_no_cast)
next
  case (snoc previous op)
  let ?base = "program_ast tab e previous"
  have final: "program_ast tab e ops = postfix_segment_ast (operation_segment tab op) ?base"
    unfolding snoc program_ast_def by (simp add: fold_append)
  have call: "\<not> ends_in_cast (expr_node (call_node tab x ys))" for x ys
    using call_node_cases[of tab x ys] by (elim disjE exE; simp add: expr_node_def)
  show ?thesis unfolding final
    by (cases op; simp add: field_segment_def index_segment_def typed_method_segment_def call_segment_def
        expr_node_def call[unfolded expr_node_def])
qed

lemma infix_strength_below_postfix:
  "infix_strength op < postfix_precedence"
proof (cases op)
  case (OrdinaryInfix b)
  then show ?thesis by (cases b; simp add: postfix_precedence_def)
next
  case (AssignmentInfix b)
  then show ?thesis by (simp add: postfix_precedence_def)
qed

lemma infix_left_binding_bounds:
  "infix_strength op \<le> left_binding op" "2 \<le> left_binding op"
proof -
  have "infix_strength op \<le> left_binding op \<and> 2 \<le> left_binding op"
  proof (cases op)
    case (OrdinaryInfix b)
    then show ?thesis by (cases b; simp add: lhs_precedence_def)
  next
    case (AssignmentInfix b)
    then show ?thesis by simp
  qed
  then show "infix_strength op \<le> left_binding op" "2 \<le> left_binding op" by simp_all
qed

lemma spine_tokens_append:
  "spine_tokens (xs @ ys) = spine_tokens xs @ spine_tokens ys"
  by (induction xs; auto split: prod.splits)

lemma binary_expression_head:
  assumes "binary_tree_valid tab e"
  shows "expression_tail_tokens (binary_tokens p e @ rest) \<and>
    \<not> starts_block_expression (binary_tokens p e @ rest)"
  using assms
proof (induction e arbitrary: p rest)
  case (InfixValue op l r)
  have left: "binary_tree_valid tab l" using InfixValue.prems by simp
  show ?case using InfixValue.IH(1)[OF left, of "left_binding op"]
    by (cases "infix_strength op < p"; simp add: expression_tail_tokens_def ty_sym_def Let_def append_assoc)
next
  case (PathValue path)
  have path: "expression_path_valid tab path" using PathValue.prems by simp
  show ?case
  proof (cases path)
    case (RelativeExpressionPath head more)
    have name: "ty_ident (fst head)"
      using path by (cases head; simp add: RelativeExpressionPath expression_path_valid_def written_path_names_def)
    then show ?thesis by (simp add: RelativeExpressionPath ty_ident_def ty_sym_def expression_tail_tokens_def)
  next
    case (AbsoluteExpressionPath root head more)
    then show ?thesis by (simp add: ty_sym_def expression_tail_tokens_def)
  qed
qed (auto simp: expression_tail_tokens_def unary_precedence_def ty_ident_def token_name_def
      ty_sym_def Let_def borrow_mode_tokens_def panic_value_tokens_def split: if_splits)

lemma infix_ast_assignment:
  "infix_ast (AssignmentInfix b) l r =
      expr_node (case b of None \<Rightarrow> EAssign l r | Some op \<Rightarrow> EAssignOp op l r)"
  by (cases b; simp)

private lemma segment_tokens_no_semicolon:
  "ty_sym '';'' \<notin> set (postfix_segment_tokens (operation_segment tab op))"
proof (cases op)
  case (ProjectField m)
  then show ?thesis by (cases m; simp add: field_segment_def ty_sym_def)
next
  case (CallMethod name label ts args)
  then show ?thesis
    by (simp add: typed_method_segment_def method_type_tokens_def turbofish_path_tree_no_semicolon ty_sym_def
        turbofish_path_tree_no_semicolon[unfolded ty_sym_def])
qed (simp_all add: index_segment_def call_segment_def ty_sym_def)

lemma program_tokens_no_semicolon:
  "ty_sym '';'' \<notin> set (program_tokens tab f ops)"
  unfolding program_tokens_def postfix_chain_tokens_def
  by (simp add: expression_no_semicolons segment_tokens_no_semicolon)

definition binary_operand_at :: "nat \<Rightarrow> binary_tree \<Rightarrow> printed_argument" where
  "binary_operand_at p f =
     \<lparr>argument_ast = binary_ast f, argument_text = binary_text p f,
      argument_tokens = binary_tokens p f, argument_steps = binary_steps p f\<rparr>"

definition postfix_operand_at :: "symtab \<Rightarrow> nat \<Rightarrow> binary_tree \<Rightarrow> postfix_operation list \<Rightarrow> printed_argument" where
  "postfix_operand_at tab p f ops =
    (if ops = [] then binary_operand_at p f
     else \<lparr>argument_ast = program_ast tab f ops, argument_text = program_text f ops,
      argument_tokens = program_tokens tab f ops, argument_steps = program_steps f ops\<rparr>)"

definition rendered_infix_operand :: "symtab \<Rightarrow> nat \<Rightarrow> printed_argument \<Rightarrow> bool" where
  "rendered_infix_operand tab p a =
    (expression_text tab p (argument_ast a) = argument_text a \<and>
     scans_as (argument_steps a) (argument_text a) (argument_tokens a) \<and>
     argument_steps a \<le> length (argument_text a) \<and>
     (\<exists>c cs. argument_text a = c # cs \<and> \<not> lx_space c) \<and>
     parses_operand tab p (argument_tokens a) (argument_ast a) \<and>
     printed_token_names_known tab (argument_tokens a) \<and>
     ty_sym '';'' \<notin> set (argument_tokens a))"

lemma render_projection_operand_at:
  assumes form: "source_projection_form tab f ops e"
    and p: "p \<le> postfix_precedence"
  shows "argument_ast (postfix_operand_at tab p f ops) = e"
    "rendered_infix_operand tab p (postfix_operand_at tab p f ops)"
proof -
  have base: "binary_tree_valid tab f" and names: "printed_token_names_known tab (binary_tokens 0 f)"
    and ops: "list_all (operation_valid tab) ops"
    and segment_names: "list_all (printed_token_names_known tab \<circ> postfix_segment_tokens \<circ> operation_segment tab) ops"
    and receivers: "projection_receivers tab (binary_ast f) ops"
    and ast: "program_ast tab f ops = e"
    using form unfolding source_projection_form_def by simp_all
  show "argument_ast (postfix_operand_at tab p f ops) = e"
    using ast by (cases ops; simp add: postfix_operand_at_def binary_operand_at_def program_ast_def)
  show "rendered_infix_operand tab p (postfix_operand_at tab p f ops)"
  proof (cases ops)
    case Nil
    have reads: "parses_operand tab p (binary_tokens p f) (binary_ast f)"
      using binary_parses[OF base] by (blast intro: expr_from_parts)
    have names: "printed_token_names_known tab (binary_tokens p f)"
      unfolding binary_tokens_know_context[of tab p f] by (rule names)
    show ?thesis using print_binary[OF base, of p] binary_lexes[OF base, of p]
      binary_fuel[OF base, of p] binary_start[OF base, of p] reads names expression_no_semicolons[of p f]
      unfolding Nil postfix_operand_at_def binary_operand_at_def rendered_infix_operand_def by simp
  next
    case (Cons op more)
    have nonempty: "ops \<noteq> []" unfolding Cons by simp
    have limit: "program_steps f ops \<le> length (program_text f ops)"
      using printed_block_fuel[OF projection_program_tail_valid[OF base ops receivers nonempty
        projection_program_received[OF receivers]]]
      by (simp add: printed_expression_tail_def)
    obtain c cs where starts: "binary_text postfix_precedence f = c # cs" "\<not> lx_space c"
      using binary_start[OF base, of postfix_precedence] by blast
    have first: "\<exists>c cs. program_text f ops = c # cs \<and> \<not> lx_space c"
      using starts unfolding program_text_def by auto
    have names: "printed_token_names_known tab (program_tokens tab f ops)"
    proof -
      have base_names: "printed_token_names_known tab (binary_tokens postfix_precedence f)"
        using names binary_tokens_know_context by blast
      have "printed_token_names_known tab (postfix_chain_tokens (map (operation_segment tab) ops))"
        using segment_names by (induction ops; simp add: postfix_chain_tokens_def
          printed_token_names_known_def list_all_append)
      then show ?thesis using base_names unfolding program_tokens_def
        by (simp add: printed_token_names_known_def list_all_append)
    qed
    show ?thesis using print_projection_program[OF base ops receivers nonempty p]
      scan_program_expression[OF base ops] limit first postfix_program_parses_operand[OF base ops nonempty receivers p]
      names program_tokens_no_semicolon[of tab f ops] unfolding postfix_operand_at_def rendered_infix_operand_def
      by (simp only: nonempty if_False printed_argument.select_convs simp_thms)
  qed
qed

section \<open>Reading a prefix followed by infix operators\<close>

datatype expression_head =
    BinaryHead nat binary_tree
  | PostfixHead binary_tree "postfix_operation list"
  | GroupedHead "lexeme list" expr

fun head_tokens where
  "head_tokens tab (BinaryHead p f) = prefix_tokens p f"
| "head_tokens tab (PostfixHead f ops) = program_tokens tab f ops"
| "head_tokens tab (GroupedHead ts _) = [Group Round ts]"

fun head_ast where
  "head_ast tab (BinaryHead p f) = first_ast p f"
| "head_ast tab (PostfixHead f ops) = program_ast tab f ops"
| "head_ast tab (GroupedHead _ e) = e"

fun head_cost where
  "head_cost (PostfixHead f ops) = Suc (length ops)"
| "head_cost _ = 1"

fun expression_head_valid where
  "expression_head_valid tab (BinaryHead p f) = prefix_ready tab p f"
| "expression_head_valid tab (PostfixHead f ops) =
     (binary_tree_valid tab f \<and> list_all (operation_valid tab) ops \<and> ops \<noteq> [] \<and>
      projection_receivers tab (binary_ast f) ops)"
| "expression_head_valid tab (GroupedHead ts e) =
     (parses_operand tab 0 ts e \<and> ts \<noteq> [] \<and> last ts \<noteq> ty_sym '','')"

lemma expression_head_cost_bound:
  "expression_head_valid tab h \<Longrightarrow> head_cost h \<le> Suc (weight (head_tokens tab h))"
  by (cases h; simp add: postfix_program_count)

lemma read_head_then_suffix:
  assumes valid: "expression_head_valid tab h" and p: "p \<le> postfix_precedence"
    and ending: "operator_boundary postfix_precedence rest"
    and fuel: "4 * weight (head_tokens tab h) + 2 \<le> n"
  shows "read_expr n tab True p (head_tokens tab h @ rest) =
    read_suffix (n - head_cost h) tab True p (head_ast tab h) rest"
proof (cases h)
  case (BinaryHead q f)
  have ready: "prefix_ready tab q f" using valid unfolding BinaryHead by simp
  have enough: "4 * weight (prefix_tokens q f) + 2 \<le> n" using fuel unfolding BinaryHead by simp
  obtain k where n: "n = Suc k" using enough by (cases n; auto)
  have budget: "4 * weight (prefix_tokens q f) \<le> k" using enough unfolding n by arith
  have boundary: "expression_prefix_boundary q rest"
    using operator_prefix_safe[OF ending] unfolding expression_prefix_boundary_def by blast
  have read: "read_prefix k tab True (prefix_tokens q f @ rest) = Some (first_ast q f,rest)"
    by (rule ready[unfolded prefix_ready_def, rule_format, OF budget boundary])
  show ?thesis unfolding BinaryHead n by (simp only: head_tokens.simps head_ast.simps head_cost.simps
    read_expr.simps(2) read Option.bind.simps prod.case diff_Suc_Suc diff_zero One_nat_def)
next
  case (PostfixHead f ops)
  have base: "binary_tree_valid tab f" and ops: "list_all (operation_valid tab) ops"
    and nonempty: "ops \<noteq> []" and receivers: "projection_receivers tab (binary_ast f) ops"
    using valid unfolding PostfixHead by simp_all
  have boundary: "postfix_chain_ready (binary_ast f) (map (operation_segment tab) ops) rest"
    by (rule projection_program_ready_at_boundary[OF receivers postfix_operator_boundary[OF ending]])
  have budget: "4 * weight (program_tokens tab f ops) + 2 \<le> n" using fuel unfolding PostfixHead by simp
  show ?thesis unfolding PostfixHead head_tokens.simps head_ast.simps head_cost.simps
    by (rule read_postfix_program_then_suffix[OF base ops nonempty boundary p budget])
next
  case (GroupedHead ts e)
  have width: "weight [Group Round ts] = Suc (weight ts)" by (simp add: weight_def)
  have enough: "4 * Suc (weight ts) + 2 \<le> n" using fuel unfolding GroupedHead by (simp only: head_tokens.simps width)
  have parse: "parses_operand tab 0 ts e" and ts: "ts \<noteq> []" "last ts \<noteq> ty_sym '',''"
    using valid unfolding GroupedHead by simp_all
  obtain k where n: "n = Suc (Suc k)" using enough by (cases n; cases "n - 1"; auto)
  have budget: "4 * weight ts + 2 \<le> k" using enough unfolding n by arith
  have ending: "operator_boundary 0 []" by simp
  have body: "read_expr k tab True 0 (ts @ []) = Some (e,[])"
    by (rule parse[unfolded parses_operand_def, rule_format, OF budget ending])
  have prefix: "read_prefix (Suc k) tab True (Group Round ts # rest) = Some (e,rest)"
    by (rule grouped_prefix[OF body[unfolded append_Nil2] ts])
  show ?thesis unfolding GroupedHead n
    by (simp only: head_tokens.simps head_ast.simps head_cost.simps append_Cons append_Nil read_expr.simps(2)
      prefix Option.bind.simps prod.case diff_Suc_Suc diff_zero One_nat_def)
qed

lemma parse_expression_spine:
  assumes valid: "expression_head_valid tab h" and p: "p \<le> postfix_precedence"
    and ops: "list_all (\<lambda>(op,ts,r). infix_supported op \<and> p \<le> infix_strength op \<and>
          parses_operand tab (right_binding op) ts r) bs"
    and order: "descending postfix_precedence bs"
  shows "parses_operand tab p (head_tokens tab h @ spine_tokens bs)
    (foldl (\<lambda>l (op,ts,r). infix_ast op l r) (head_ast tab h) bs)"
  unfolding parses_operand_def
proof (intro allI impI)
  fix n rest
  let ?head = "head_tokens tab h"
  let ?spine = "spine_tokens bs"
  assume fuel: "4 * weight (?head @ ?spine) + 2 \<le> n" and rest: "operator_boundary p rest"
  have count: "head_cost h \<le> Suc (weight ?head)" by (rule expression_head_cost_bound[OF valid])
  have total: "4 * weight ?spine + (4 * weight ?head + 2) \<le> n"
    using fuel unfolding weight_append by (simp only: distrib_left add.assoc add.commute add.left_commute)
  have prefix_budget: "4 * weight ?head + 2 \<le> n" using total by arith
  have count_weight: "weight ?head \<le> 4 * weight ?head" by arith
  have steps: "head_cost h + 1 \<le> 4 * weight ?head + 2"
  proof -
    have "head_cost h \<le> Suc (4 * weight ?head)"
      by (rule order_trans[OF count Suc_le_mono[THEN iffD2, OF count_weight]])
    then show ?thesis by simp
  qed
  have added: "4 * weight ?spine + (head_cost h + 1) \<le> 4 * weight ?spine + (4 * weight ?head + 2)"
    by (rule add_left_mono[OF steps])
  have sum: "(4 * weight ?spine + 1) + head_cost h \<le> n"
    using order_trans[OF added total] by (simp only: add.assoc add.commute add.left_commute)
  have consumed: "head_cost h \<le> n" using sum by (rule order_trans[rotated]; simp)
  have suffix_budget: "4 * weight ?spine + 1 \<le> n - head_cost h"
    using sum by (simp only: le_diff_conv2[OF consumed])
  have supported: "list_all (\<lambda>(op,ts,e). infix_supported op) bs"
    using ops by (auto simp: list_all_iff split: prod.splits)
  have ending: "operator_boundary postfix_precedence rest"
    using rest p by (cases rest; auto split: lexeme.splits lex_kind.splits)
  have boundary: "operator_boundary postfix_precedence (?spine @ rest)"
    by (rule after_operand[OF order ending supported])
  show "read_expr n tab True p ((?head @ ?spine) @ rest) =
    Some (foldl (\<lambda>l (op,ts,r). infix_ast op l r) (head_ast tab h) bs,rest)"
    unfolding append_assoc read_head_then_suffix[OF valid p boundary prefix_budget]
    by (rule parse_spine[OF ops order rest suffix_budget])
qed

section \<open>Precedence and parentheses in nested expressions\<close>

datatype infix_tree =
    TreeBinary binary_tree
  | TreePostfix binary_tree "postfix_operation list"
  | TreeInfix infix_form infix_tree infix_tree

fun infix_tree_valid where
  "infix_tree_valid tab (TreeBinary f) = binary_tree_valid tab f"
| "infix_tree_valid tab (TreePostfix f ops) =
    (binary_tree_valid tab f \<and> list_all (operation_valid tab) ops \<and> ops \<noteq> [] \<and>
     projection_receivers tab (binary_ast f) ops)"
| "infix_tree_valid tab (TreeInfix op l r) =
    (infix_supported op \<and> infix_tree_valid tab l \<and> infix_tree_valid tab r)"

fun infix_tree_ast where
  "infix_tree_ast tab (TreeBinary f) = binary_ast f"
| "infix_tree_ast tab (TreePostfix f ops) = program_ast tab f ops"
| "infix_tree_ast tab (TreeInfix op l r) = infix_ast op (infix_tree_ast tab l) (infix_tree_ast tab r)"

fun infix_tree_tokens where
  "infix_tree_tokens tab p (TreeBinary f) = binary_tokens p f"
| "infix_tree_tokens tab p (TreePostfix f ops) = program_tokens tab f ops"
| "infix_tree_tokens tab p (TreeInfix op l r) =
    (let ts = infix_tree_tokens tab (left_binding op) l @
             ty_sym (infix_spelling op) # infix_tree_tokens tab (right_binding op) r
     in if infix_strength op < p then [Group Round ts] else ts)"

fun infix_tree_head where
  "infix_tree_head tab p (TreeBinary f) = BinaryHead p f"
| "infix_tree_head tab p (TreePostfix f ops) = PostfixHead f ops"
| "infix_tree_head tab p (TreeInfix op l r) =
    (if infix_strength op < p then
       GroupedHead (infix_tree_tokens tab 0 (TreeInfix op l r)) (infix_tree_ast tab (TreeInfix op l r))
     else infix_tree_head tab (left_binding op) l)"

fun infix_tree_spine where
  "infix_tree_spine tab p (TreeBinary f) = binary_spine p f"
| "infix_tree_spine tab p (TreePostfix f ops) = []"
| "infix_tree_spine tab p (TreeInfix op l r) =
    (if infix_strength op < p then []
     else infix_tree_spine tab (left_binding op) l @
       [(op, infix_tree_tokens tab (right_binding op) r, infix_tree_ast tab r)])"

lemma infix_tree_token_parts:
  "infix_tree_tokens tab p f = head_tokens tab (infix_tree_head tab p f) @
      spine_tokens (infix_tree_spine tab p f)"
  by (induction f arbitrary: p; simp add: tokens_split Let_def spine_tokens_append)

lemma infix_tree_ast_parts:
  "infix_tree_ast tab f =
    foldl (\<lambda>l (op,ts,r). infix_ast op l r) (head_ast tab (infix_tree_head tab p f)) (infix_tree_spine tab p f)"
proof (induction f arbitrary: p)
  case (TreeBinary f)
  show ?case by (simp only: infix_tree_ast.simps ast_split[of f p] infix_tree_head.simps head_ast.simps infix_tree_spine.simps)
next
  case (TreePostfix f ops)
  then show ?case by simp
next
  case (TreeInfix op l r)
  show ?case
  proof (cases "infix_strength op < p")
    case True
    then show ?thesis by simp
  next
    case False
    show ?thesis using TreeInfix.IH(1)[of "left_binding op"] False
      by (simp only: infix_tree_ast.simps infix_tree_head.simps infix_tree_spine.simps if_False foldl_append
          foldl_Cons foldl_Nil prod.case)
  qed
qed

lemma infix_tree_spine_minimum:
  "list_all (\<lambda>x. p \<le> infix_strength (fst x)) (infix_tree_spine tab p t)"
proof (induction t arbitrary: p)
  case (TreeBinary f)
  show ?case by (simp only: infix_tree_spine.simps spine_minimum)
next
  case (TreePostfix f ops)
  show ?case by simp
next
  case (TreeInfix op l r)
  show ?case
  proof (cases "infix_strength op < p")
    case True
    then show ?thesis by simp
  next
    case False
    have strength: "p \<le> infix_strength op" using False by simp
    have bound: "p \<le> left_binding op" by (rule order_trans[OF strength infix_left_binding_bounds(1)])
    have prefix: "list_all (\<lambda>x. p \<le> infix_strength (fst x)) (infix_tree_spine tab (left_binding op) l)"
      using TreeInfix.IH(1)[of "left_binding op"] bound by (fastforce simp: list_all_iff intro: order_trans)
    show ?thesis using False strength prefix by (simp add: list_all_append)
  qed
qed

lemma descending_mono:
  "p \<le> q \<Longrightarrow> descending p bs \<Longrightarrow> descending q bs"
  by (cases bs; auto split: prod.splits simp: less_le_trans)

lemma infix_tree_spine_order:
  "descending postfix_precedence (infix_tree_spine tab p t)"
proof (induction t arbitrary: p)
  case (TreeBinary f)
  have bound: "11 \<le> postfix_precedence" by (simp add: postfix_precedence_def)
  show ?case using descending_mono[OF bound spine_order[of p f]] by simp
next
  case (TreePostfix f ops)
  show ?case by simp
next
  case (TreeInfix op l r)
  let ?spine = "infix_tree_spine tab (left_binding op) l"
  have order: "list_all (\<lambda>(c,us,e). infix_strength op < right_binding c) ?spine"
    unfolding list_all_iff
  proof (intro ballI)
    fix item assume member: "item \<in> set ?spine"
    obtain c us e where item: "item = (c,us,e)" by (cases item; auto)
    have "left_binding op \<le> infix_strength (fst item)"
      by (rule bspec[OF infix_tree_spine_minimum[of "left_binding op" tab l, unfolded list_all_iff] member])
    then have lower: "left_binding op \<le> infix_strength c" unfolding item by simp
    have "infix_strength op < right_binding c"
    proof (cases c)
      case (OrdinaryInfix b)
      then show ?thesis using lower infix_left_binding_bounds(1)[of op] by simp
    next
      case (AssignmentInfix b)
      then show ?thesis using lower infix_left_binding_bounds(2)[of op] by simp
    qed
    then show "(\<lambda>(c,us,e). infix_strength op < right_binding c) item" unfolding item by simp
  qed
  show ?case using descending_append[OF TreeInfix.IH(1) infix_strength_below_postfix order] by simp
qed

lemma infix_tree_nonempty [simp]:
  "infix_tree_tokens tab p t \<noteq> []"
  by (cases t; simp add: program_tokens_def Let_def)

lemma infix_tree_last_not_comma:
  "last (infix_tree_tokens tab p t) \<noteq> ty_sym '',''"
proof (induction t arbitrary: p)
  case (TreeBinary f)
  have ne: "binary_tokens p f \<noteq> []" by simp
  show ?case unfolding infix_tree_tokens.simps
  proof
    assume eq: "last (binary_tokens p f) = ty_sym '',''"
    from last_in_set[OF ne, unfolded eq] tokens_no_comma[of p f] show False by contradiction
  qed
next
  case (TreePostfix f ops)
  then show ?case by (simp add: postfix_argument_end)
next
  case (TreeInfix op l r)
  then show ?case by (cases "infix_strength op < p"; simp add: Let_def ty_sym_def)
qed

definition infix_tree_parts_valid where
  "infix_tree_parts_valid tab p t =
    (expression_head_valid tab (infix_tree_head tab p t) \<and>
     list_all (\<lambda>(op,ts,r). infix_supported op \<and> p \<le> infix_strength op \<and>
       parses_operand tab (right_binding op) ts r) (infix_tree_spine tab p t))"

lemma parse_infix_tree_parts:
  assumes parts: "infix_tree_parts_valid tab p t" and p: "p \<le> postfix_precedence"
  shows "parses_operand tab p (infix_tree_tokens tab p t) (infix_tree_ast tab t)"
proof -
  have valid: "expression_head_valid tab (infix_tree_head tab p t)"
    and ready: "list_all (\<lambda>(op,ts,r). infix_supported op \<and> p \<le> infix_strength op \<and>
           parses_operand tab (right_binding op) ts r) (infix_tree_spine tab p t)"
    using parts unfolding infix_tree_parts_valid_def by simp_all
  show ?thesis
    unfolding infix_tree_token_parts[of tab p t] infix_tree_ast_parts[of tab t p]
    by (rule parse_expression_spine[OF valid p ready infix_tree_spine_order])
qed

lemma infix_tree_parts:
  assumes valid: "infix_tree_valid tab t" and p: "p \<le> postfix_precedence"
  shows "infix_tree_parts_valid tab p t"
  using assms
proof (induction t arbitrary: p)
  case (TreeBinary f)
  have valid: "binary_tree_valid tab f" using TreeBinary.prems by simp
  have prefix: "prefix_ready tab p f" and spine: "spine_ready tab p f" using binary_parses[OF valid] by blast+
  have ops: "list_all (\<lambda>(op,ts,r). infix_supported op \<and> p \<le> infix_strength op \<and>
       parses_operand tab (right_binding op) ts r) (binary_spine p f)"
    using spine[unfolded spine_ready_def] spine_minimum[of p f] by (auto simp: list_all_iff split: prod.splits)
  show ?case using prefix ops by (simp add: infix_tree_parts_valid_def)
next
  case (TreePostfix f ops)
  then show ?case by (simp add: infix_tree_parts_valid_def)
next
  case (TreeInfix op l r)
  let ?tree = "TreeInfix op l r"
  let ?p = "left_binding op"
  let ?q = "right_binding op"
  have op: "infix_supported op" and valid: "infix_tree_valid tab l" "infix_tree_valid tab r"
    using TreeInfix.prems by simp_all
  have ready: "infix_tree_parts_valid tab ?p l"
    by (rule TreeInfix.IH(1)[OF valid(1) infix_binding_below_postfix(1)])
  have right: "parses_operand tab ?q (infix_tree_tokens tab ?q r) (infix_tree_ast tab r)"
    by (rule parse_infix_tree_parts[OF TreeInfix.IH(2)[OF valid(2) infix_binding_below_postfix(2)]
          infix_binding_below_postfix(2)])
  have ungrouped: "infix_tree_parts_valid tab ctx ?tree"
    if ctx: "ctx \<le> infix_strength op" for ctx
  proof -
    have hi: "\<not> infix_strength op < ctx" using ctx by simp
    have left: "ctx \<le> ?p" by (rule order_trans[OF ctx infix_left_binding_bounds(1)])
    have combined: "list_all (\<lambda>(op,ts,r). infix_supported op \<and> ctx \<le> infix_strength op \<and>
       parses_operand tab (right_binding op) ts r) (infix_tree_spine tab ?p l)"
    proof -
      have eligible: "list_all (\<lambda>(op,ts,r). infix_supported op \<and> ?p \<le> infix_strength op \<and>
         parses_operand tab (right_binding op) ts r) (infix_tree_spine tab ?p l)"
        using ready unfolding infix_tree_parts_valid_def by blast
      show ?thesis using eligible left
        by (auto simp: list_all_iff split: prod.splits intro: order_trans)
    qed
    show ?thesis using hi ready ctx op right combined
      by (simp add: infix_tree_parts_valid_def list_all_append)
  qed
  show ?case
  proof (cases "infix_strength op < p")
    case False
    then show ?thesis by (intro ungrouped; simp)
  next
    case True
    have parse: "parses_operand tab 0 (infix_tree_tokens tab 0 ?tree) (infix_tree_ast tab ?tree)"
      by (rule parse_infix_tree_parts[OF ungrouped]; simp)
    show ?thesis using True parse infix_tree_last_not_comma[of tab 0 ?tree] infix_tree_nonempty[of tab 0 ?tree]
      unfolding infix_tree_parts_valid_def
      by (simp only: infix_tree_spine.simps infix_tree_head.simps expression_head_valid.simps
        list_all_simps if_True simp_thms)
  qed
qed

lemma parse_infix_tree:
  "infix_tree_valid tab t \<Longrightarrow> p \<le> postfix_precedence \<Longrightarrow>
   parses_operand tab p (infix_tree_tokens tab p t) (infix_tree_ast tab t)"
  by (intro parse_infix_tree_parts infix_tree_parts; assumption)

section \<open>Scanning the printed operands\<close>

fun infix_source_valid where
  "infix_source_valid tab (TreeBinary f) = source_projection_form tab f [] (binary_ast f)"
| "infix_source_valid tab (TreePostfix f ops) =
     (ops \<noteq> [] \<and> source_projection_form tab f ops (program_ast tab f ops))"
| "infix_source_valid tab (TreeInfix op l r) =
     (infix_supported op \<and> infix_source_valid tab l \<and> infix_source_valid tab r)"

lemma infix_source_parsable:
  "infix_source_valid tab t \<Longrightarrow> infix_tree_valid tab t"
  by (induction t; simp add: source_projection_form_def)

lemma infix_tree_no_cast:
  "\<not> ends_in_cast (infix_tree_ast tab t)"
proof (induction t)
  case (TreeBinary f)
  then show ?case by (simp add: binary_no_cast)
next
  case (TreePostfix f ops)
  then show ?case by (simp add: program_ast_no_cast)
next
  case (TreeInfix op l r)
  then show ?case by (cases op; simp add: expr_node_def infix_ast_assignment split: option.splits)
qed

definition scanned_expression where
  "scanned_expression tab xs ts =
    ((\<exists>n. scans_as n xs ts \<and> n \<le> length xs) \<and>
     (\<exists>c cs. xs = c # cs \<and> \<not> lx_space c) \<and>
     printed_token_names_known tab ts \<and> ty_sym '';'' \<notin> set ts)"

lemma scanned_projection:
  "rendered_infix_operand tab p a \<Longrightarrow>
    scanned_expression tab (expression_text tab p (argument_ast a)) (argument_tokens a)"
  unfolding scanned_expression_def rendered_infix_operand_def by auto

lemma scanned_operator:
  assumes left: "scanned_expression tab x xs" and right: "scanned_expression tab y ys"
    and operator: "infix_supported op"
  shows "scanned_expression tab (x @ '' '' @ infix_spelling op @ '' '' @ y)
    (xs @ ty_sym (infix_spelling op) # ys)"
proof -
  obtain l where l: "scans_as l x xs" "l \<le> length x"
    using left unfolding scanned_expression_def by blast
  obtain r where r: "scans_as r y ys" "r \<le> length y"
    using right unfolding scanned_expression_def by blast
  have first: "\<exists>c cs. y = c # cs \<and> \<not> lx_space c" using right unfolding scanned_expression_def by blast
  have length_op: "1 \<le> length (infix_spelling op)"
    using infix_spelling_nonempty[of op] by (cases "infix_spelling op"; simp)
  have fuel: "l + r + 3 \<le> length (x @ '' '' @ infix_spelling op @ '' '' @ y)"
    using length_op l(2) r(2) by (simp; arith)
  have sep: "infix_spelling op \<noteq> '';''"
  proof (cases op)
    case (OrdinaryInfix b)
    then show ?thesis by (cases b; simp)
  next
    case (AssignmentInfix b)
    then show ?thesis by (cases b; simp split: bop.splits)
  qed
  have scan: "\<exists>n. scans_as n (x @ '' '' @ infix_spelling op @ '' '' @ y) (xs @ ty_sym (infix_spelling op) # ys)
             \<and> n \<le> length (x @ '' '' @ infix_spelling op @ '' '' @ y)"
    by (rule exI[of _ "l + r + 3"]; rule conjI[OF scans_as_operator[OF l(1) r(1) operator first] fuel])
  show ?thesis using scan left right sep unfolding scanned_expression_def
    by (auto simp: printed_token_names_known_def list_all_append ty_sym_def)
qed

lemma scanned_round:
  assumes body: "scanned_expression tab x xs"
  shows "scanned_expression tab (parens x) [Group Round xs]"
proof -
  obtain n where scan: "scans_as n x xs" and fuel: "n \<le> length x"
    using body unfolding scanned_expression_def by blast
  have grouped: "scans_as (n + 2) (parens x) [Group Round xs]"
    using scans_as_round[OF scan] by (simp add: parens_def enclosure_def)
  have bound: "n + 2 \<le> length (parens x)" using fuel by (simp add: parens_def enclosure_def)
  have start: "\<exists>c cs. parens x = c # cs \<and> \<not> lx_space c" by (simp add: parens_def enclosure_def lx_space_def)
  show ?thesis using body grouped bound start
    unfolding scanned_expression_def by (auto simp: printed_token_names_known_def ty_sym_def)
qed

lemma infix_tree_scan:
  assumes "infix_source_valid tab t" "p \<le> postfix_precedence"
  shows "scanned_expression tab (expression_text tab p (infix_tree_ast tab t)) (infix_tree_tokens tab p t)"
  using assms
proof (induction t arbitrary: p)
  case (TreeBinary f)
  have form: "source_projection_form tab f [] (binary_ast f)" using TreeBinary.prems by simp
  show ?case using scanned_projection[OF render_projection_operand_at(2)[OF form TreeBinary.prems(2)]]
    by (simp add: postfix_operand_at_def binary_operand_at_def)
next
  case (TreePostfix f ops)
  have form: "source_projection_form tab f ops (program_ast tab f ops)" and ne: "ops \<noteq> []"
    using TreePostfix.prems by simp_all
  show ?case using scanned_projection[OF render_projection_operand_at(2)[OF form TreePostfix.prems(2)]]
    by (simp add: postfix_operand_at_def ne)
next
  case (TreeInfix op l r)
  have op: "infix_supported op" and children: "infix_source_valid tab l" "infix_source_valid tab r"
    using TreeInfix.prems by simp_all
  note left = TreeInfix.IH(1)[OF children(1) infix_binding_below_postfix(1)[of op]]
  note right = TreeInfix.IH(2)[OF children(2) infix_binding_below_postfix(2)[of op]]
  note scan = scanned_operator[OF left right op]
  show ?case using scan scanned_round[OF scan]
    by (cases "infix_strength op < p"; simp only: infix_tree_ast.simps infix_tree_tokens.simps
       print_infix_with_safe_left[OF infix_tree_no_cast] parenthesize_def Let_def if_True if_False)
qed

lemma infix_tree_head_tokens:
  assumes "infix_tree_valid tab t"
  shows "expression_tail_tokens (infix_tree_tokens tab p t @ rest) \<and>
    \<not> starts_block_expression (infix_tree_tokens tab p t @ rest)"
  using assms
proof (induction t arbitrary: p rest)
  case (TreeBinary f)
  then show ?case by (simp add: binary_expression_head)
next
  case (TreePostfix f ops)
  have base: "binary_tree_valid tab f" using TreePostfix.prems by simp
  show ?case unfolding infix_tree_tokens.simps program_tokens_def append_assoc by (rule binary_expression_head[OF base])
next
  case (TreeInfix op l r)
  have left: "infix_tree_valid tab l" using TreeInfix.prems by simp
  show ?case
  proof (cases "infix_strength op < p")
    case True
    then show ?thesis by (simp add: expression_tail_tokens_def ty_sym_def Let_def)
  next
    case False
    show ?thesis unfolding infix_tree_tokens.simps Let_def if_not_P[OF False] append_assoc
      by (rule TreeInfix.IH(1)[OF left])
  qed
qed

end

end
