theory Roundtrip_Expression_Continuations
  imports Roundtrip_Source_Infix Roundtrip_Source_Casts
begin

context begin

text \<open>A subexpression printed at precedence p can be followed by a
  weaker operator. A left operand of an ordinary binary operator can also
  be followed by an operator of the same precedence. Assignment associates
  to the right, so its left operand is printed at precedence two.\<close>

definition continuation_limit :: "nat \<Rightarrow> nat" where
  "continuation_limit p = (if p \<le> 1 then p else Suc p)"

definition cast_separator where
  "cast_separator rest =
    (\<forall>tail. rest \<noteq> ty_sym ''<'' # tail \<and> rest \<noteq> ty_sym ''<<'' # tail)"

definition continuation_allowed where
  "continuation_allowed p e rest =
    ((operator_boundary (continuation_limit p) rest \<and>
        (p \<le> cast_precedence \<and> ends_in_cast e \<longrightarrow> cast_separator rest)) \<or>
      (p = postfix_precedence \<and> postfix_prefix_boundary rest \<and>
        (\<forall>body tail. rest = Group Round body # tail \<longrightarrow> direct_call_receiver e)))"

text \<open>Reading the printed operand at any enclosing precedence q up
  to p reaches the suffix reader with exactly the original subtree. The
  bound on the number of steps consumed lets the same fact be reused when
  another operator is appended to the operand.\<close>
definition reads_to_suffix where
  "reads_to_suffix tab p ts e =
    (\<exists>cost \<le> Suc (weight ts). \<forall>n q rest.
       4 * weight ts + 2 \<le> n \<longrightarrow> q \<le> p \<longrightarrow> continuation_allowed p e rest \<longrightarrow>
       read_expr n tab True q (ts @ rest) = read_suffix (n - cost) tab True q e rest)"

lemma operator_boundary_weaken:
  assumes "operator_boundary p rest" "p \<le> q"
  shows "operator_boundary q rest"
  using assms by (cases rest; auto split: lexeme.splits lex_kind.splits)

lemma continuation_prefix_boundary:
  assumes "continuation_allowed p e rest"
  shows "expression_prefix_boundary p rest"
  using assms operator_prefix_safe[of "continuation_limit p" rest]
  by (auto simp: continuation_allowed_def expression_prefix_boundary_def unary_precedence_def postfix_precedence_def)

lemma zero_continuation:
  "operator_boundary 0 rest \<Longrightarrow> continuation_allowed 0 e rest"
  by (drule zero_binding_boundary; auto simp: continuation_allowed_def continuation_limit_def cast_separator_def ty_sym_def)

lemma reads_to_suffix_operand:
  assumes read: "reads_to_suffix tab 0 ts e"
  shows "parses_operand tab 0 ts e"
proof (unfold parses_operand_def, intro allI impI)
  fix n rest
  assume n: "4 * weight ts + 2 \<le> n" and rest: "operator_boundary 0 rest"
  obtain cost where
    "read_expr n tab True 0 (ts @ rest) = read_suffix (n - cost) tab True 0 e rest"
    using read n zero_continuation[OF rest, of e] unfolding reads_to_suffix_def by blast
  then show "read_expr n tab True 0 (ts @ rest) = Some (e,rest)" using operator_stop[OF rest] by simp
qed

lemma prefix_reads_to_suffix:
  assumes read: "\<And>k rest. 4 * weight ts \<le> k \<Longrightarrow> continuation_allowed p e rest \<Longrightarrow>
      read_prefix k tab True (ts @ rest) = Some (e,rest)"
  shows "reads_to_suffix tab p ts e"
  unfolding reads_to_suffix_def
proof (intro exI[of _ 1] conjI allI impI)
  fix n q rest
  assume n: "4 * weight ts + 2 \<le> n" and "q \<le> p" and rest: "continuation_allowed p e rest"
  obtain k where k: "n = Suc k" "4 * weight ts \<le> k" using n by (cases n; auto)
  show "read_expr n tab True q (ts @ rest) = read_suffix (n - 1) tab True q e rest"
    unfolding k(1) by (simp only: read_expr.simps(2) read[OF k(2) rest] Option.bind.simps prod.case diff_Suc_1)
qed simp

lemma grouped_reads_to_suffix:
  assumes nonempty: "ts \<noteq> []" and last: "last ts \<noteq> ty_sym '',''"
    and read: "parses_operand tab 0 ts e"
  shows "reads_to_suffix tab p [Group Round ts] e"
proof (rule prefix_reads_to_suffix)
  fix k rest
  assume "4 * weight [Group Round ts] \<le> k"
  then obtain n where k: "k = Suc n" and n: "4 * weight ts + 2 \<le> n"
    by (cases k; auto simp: weight_def)
  have parsed: "read_expr n tab True 0 ts = Some (e,[])"
    using read[unfolded parses_operand_def, rule_format, OF n, of "[]"] by simp
  show "read_prefix k tab True ([Group Round ts] @ rest) = Some (e,rest)"
    unfolding k by (simp only: append_Cons append_Nil grouped_prefix[OF parsed nonempty last])
qed

fun printed_left_binding where
  "printed_left_binding (OrdinaryInfix b) e =
     (if (b = OpLt \<or> b = OpShl) \<and> ends_in_cast e then Suc cast_precedence else lhs_precedence b)"
| "printed_left_binding (AssignmentInfix _) _ = 2"

lemma print_infix_expression:
  "expression_text tab p (infix_ast op l r) =
    parenthesize p (infix_strength op)
      (expression_text tab (printed_left_binding op l) l @ '' '' @ infix_spelling op @ '' '' @
       expression_text tab (right_binding op) r)"
proof (cases op)
  case (OrdinaryInfix b)
  then show ?thesis by (cases b; simp add: expr_node_def lhs_precedence_def)
next
  case (AssignmentInfix b)
  then show ?thesis by (cases b; simp add: expr_node_def)
qed

lemma printed_binding_range:
  "infix_strength op \<le> printed_left_binding op l"
  "printed_left_binding op l \<le> postfix_precedence"
  "infix_strength op < cast_precedence"
proof -
  have "infix_strength op \<le> printed_left_binding op l \<and>
        printed_left_binding op l \<le> postfix_precedence \<and> infix_strength op < cast_precedence"
  proof (cases op)
    case (OrdinaryInfix b)
    then show ?thesis by (cases b; simp add: lhs_precedence_def cast_precedence_def postfix_precedence_def)
  next
    case (AssignmentInfix b)
    then show ?thesis by (simp add: cast_precedence_def postfix_precedence_def)
  qed
  then show "infix_strength op \<le> printed_left_binding op l"
    "printed_left_binding op l \<le> postfix_precedence" "infix_strength op < cast_precedence" by blast+
qed

lemma infix_left_continuation:
  assumes "infix_supported op"
  shows "continuation_allowed (printed_left_binding op l) l (ty_sym (infix_spelling op) # ts)"
proof (cases op)
  case (OrdinaryInfix b)
  have edge: "operator_boundary (continuation_limit (printed_left_binding op l)) (ty_sym (infix_spelling op) # ts)"
    unfolding OrdinaryInfix operator_boundary.simps ty_sym_def infix_spelling.simps
    using read_write_operator[of b]
    by (cases b; auto simp: lhs_precedence_def cast_precedence_def continuation_limit_def)
  show ?thesis using edge unfolding continuation_allowed_def OrdinaryInfix
    by (cases b; simp add: cast_separator_def ty_sym_def cast_precedence_def)
next
  case (AssignmentInfix b)
  then show ?thesis using assms
    by (cases b; auto simp: continuation_allowed_def continuation_limit_def
      cast_separator_def ty_sym_def assignment_tokens_def)
qed

private lemma low_boundary_separates_cast:
  assumes "operator_boundary p rest" "p \<le> 1"
  shows "cast_separator rest"
proof -
  have a: "\<not> operator_boundary 1 (ty_sym ''<'' # ts)" and b: "\<not> operator_boundary 1 (ty_sym ''<<'' # ts)" for ts
    by (simp_all add: ty_sym_def assignment_tokens_def read_operator_def operators_code)
  have "operator_boundary 1 rest" by (rule operator_boundary_weaken[OF assms])
  with a b show ?thesis by (cases rest; auto simp only: cast_separator_def list.distinct list.inject)
qed

lemma infix_right_continuation:
  assumes outer: "continuation_allowed p (infix_ast op l r) rest" and tight: "p \<le> infix_strength op"
  shows "operator_boundary (right_binding op) rest"
    "continuation_allowed (right_binding op) r rest"
proof -
  have low: "p < cast_precedence" using tight printed_binding_range(3)[of op] by arith
  have below: "p \<noteq> postfix_precedence" using low by (simp add: cast_precedence_def postfix_precedence_def)
  have edge: "operator_boundary (continuation_limit p) rest" using outer below unfolding continuation_allowed_def by blast
  have limit: "continuation_limit p \<le> right_binding op"
    using tight by (cases op; auto simp: continuation_limit_def)
  show stop: "operator_boundary (right_binding op) rest" by (rule operator_boundary_weaken[OF edge limit])
  have more: "operator_boundary (continuation_limit (right_binding op)) rest"
    by (rule operator_boundary_weaken[OF stop]; simp add: continuation_limit_def)
  have separated: "ends_in_cast r \<Longrightarrow> cast_separator rest"
  proof (cases op)
    case (OrdinaryInfix b)
    assume "ends_in_cast r"
    then have "ends_in_cast (infix_ast op l r)" unfolding OrdinaryInfix by (simp add: expr_node_def)
    with outer low below show ?thesis unfolding continuation_allowed_def by auto
  next
    case (AssignmentInfix b)
    then show ?thesis using low_boundary_separates_cast[OF stop] by simp
  qed
  show "continuation_allowed (right_binding op) r rest"
    unfolding continuation_allowed_def using more separated by blast
qed

lemma reads_to_suffixE:
  assumes "reads_to_suffix tab p ts e"
  obtains cost where "cost \<le> Suc (weight ts)"
    "\<forall>n q rest. 4 * weight ts + 2 \<le> n \<longrightarrow> q \<le> p \<longrightarrow>
       continuation_allowed p e rest \<longrightarrow>
       read_expr n tab True q (ts @ rest) = read_suffix (n - cost) tab True q e rest"
proof -
  obtain cost where count: "cost \<le> Suc (weight ts)" and step:
    "\<forall>n q rest. 4 * weight ts + 2 \<le> n \<longrightarrow> q \<le> p \<longrightarrow> continuation_allowed p e rest \<longrightarrow>
       read_expr n tab True q (ts @ rest) = read_suffix (n - cost) tab True q e rest"
    using assms unfolding reads_to_suffix_def by blast
  show thesis by (rule that[OF count step])
qed

private lemma continuation_budget:
  fixes a b n cost :: nat
  assumes total: "4 * (a + b) + 2 \<le> n" and count: "cost \<le> Suc a"
  shows "4 * b + 1 \<le> n - cost"
proof -
  have room: "4 * b + 1 + cost \<le> n" using total count by arith
  have fits: "cost \<le> n" by (rule order_trans[OF _ room]; simp)
  show ?thesis using room by (simp only: le_diff_conv2[OF fits])
qed

lemma reads_to_suffix_infix:
  assumes valid: "infix_supported op" and tight: "p \<le> infix_strength op"
    and left: "reads_to_suffix tab (printed_left_binding op l) ls l"
    and right: "reads_to_suffix tab (right_binding op) rs r"
  shows "reads_to_suffix tab p (ls @ ty_sym (infix_spelling op) # rs) (infix_ast op l r)"
proof -
  let ?mark = "ty_sym (infix_spelling op)"
  let ?ts = "ls @ ?mark # rs"
  obtain cost where count: "cost \<le> Suc (weight ls)" and read:
    "\<forall>n q rest. 4 * weight ls + 2 \<le> n \<longrightarrow> q \<le> printed_left_binding op l \<longrightarrow>
       continuation_allowed (printed_left_binding op l) l rest \<longrightarrow>
       read_expr n tab True q (ls @ rest) = read_suffix (n - cost) tab True q l rest"
    by (rule reads_to_suffixE[OF left])
  obtain skip where rhs0: "skip \<le> Suc (weight rs)"
    "\<forall>n q rest. 4 * weight rs + 2 \<le> n \<longrightarrow> q \<le> right_binding op \<longrightarrow>
     continuation_allowed (right_binding op) r rest \<longrightarrow>
     read_expr n tab True q (rs @ rest) = read_suffix (n - skip) tab True q r rest"
    by (rule reads_to_suffixE[OF right])
  have weight: "weight ?ts = weight ls + Suc (weight rs)" by (simp add: ty_sym_def)
  have bound: "Suc cost \<le> Suc (weight ?ts)" using count unfolding weight by arith
  show ?thesis unfolding reads_to_suffix_def
  proof (intro exI[of _ "Suc cost"] conjI allI impI)
    show "Suc cost \<le> Suc (weight ?ts)" by (rule bound)
  next
    fix n q rest
    assume n: "4 * weight ?ts + 2 \<le> n" and q: "q \<le> p"
      and edge: "continuation_allowed p (infix_ast op l r) rest"
    have budget: "4 * weight ls + 2 \<le> n" using n unfolding weight by arith
    have positive: "cost < n" using count budget by arith
    obtain k where k: "n - cost = Suc k" using positive by (cases "n - cost"; auto)
    have enough: "4 * weight rs + 2 \<le> k" using continuation_budget[OF n[unfolded weight] count, unfolded k] by simp
    have prec: "q \<le> infix_strength op" using q tight by arith
    have lhs: "q \<le> printed_left_binding op l" by (rule order_trans[OF prec printed_binding_range(1)])
    have r: "read_expr k tab True (right_binding op) (rs @ rest) = Some (r,rest)"
      unfolding rhs0(2)[rule_format, OF enough order_refl infix_right_continuation(2)[OF edge tight]]
      by (rule operator_stop[OF infix_right_continuation(1)[OF edge tight]])
    have tail: "n - Suc cost = k" by (simp add: diff_Suc k)
    show "read_expr n tab True q (?ts @ rest) = read_suffix (n - Suc cost) tab True q (infix_ast op l r) rest"
      by (simp only: append_assoc append_Cons read[rule_format, OF budget lhs infix_left_continuation[OF valid]]
          k tail read_mixed_infix_step[OF prec valid r])
  qed
qed

lemma reads_to_suffix_extend:
  assumes recv: "reads_to_suffix tab binding ts x" and prec: "p \<le> binding"
    and segment: "us \<noteq> []"
    and follows: "\<And>rest. continuation_allowed p e rest \<Longrightarrow> continuation_allowed binding x (us @ rest)"
    and step: "\<And>n q rest. 4 * weight us + 1 \<le> Suc n \<Longrightarrow> q \<le> binding \<Longrightarrow>
      continuation_allowed p e rest \<Longrightarrow>
      read_suffix (Suc n) tab True q x (us @ rest) = read_suffix n tab True q e rest"
  shows "reads_to_suffix tab p (ts @ us) e"
proof -
  obtain cost where count: "cost \<le> Suc (weight ts)" and read:
    "\<forall>n q rest. 4 * weight ts + 2 \<le> n \<longrightarrow> q \<le> binding \<longrightarrow>
       continuation_allowed binding x rest \<longrightarrow>
       read_expr n tab True q (ts @ rest) = read_suffix (n - cost) tab True q x rest"
    by (rule reads_to_suffixE[OF recv])
  obtain first tail where "us = first # tail" using segment by (cases us; auto)
  then have positive: "0 < weight us" by (cases first; simp)
  show ?thesis unfolding reads_to_suffix_def
  proof (intro exI[of _ "Suc cost"] conjI allI impI)
    show "Suc cost \<le> Suc (weight (ts @ us))" using count positive unfolding weight_append by arith
  next
    fix n q rest
    assume n: "4 * weight (ts @ us) + 2 \<le> n" and q: "q \<le> p" and edge: "continuation_allowed p e rest"
    have budget: "4 * weight ts + 2 \<le> n" using n unfolding weight_append by arith
    have enough: "4 * weight us + 1 \<le> n - cost" by (rule continuation_budget[OF n[unfolded weight_append] count])
    obtain k where k: "n - cost = Suc k" using enough by (cases "n - cost"; auto)
    have tail: "n - Suc cost = k" by (simp add: diff_Suc k)
    have le: "q \<le> binding" by (rule order_trans[OF q prec])
    show "read_expr n tab True q ((ts @ us) @ rest) = read_suffix (n - Suc cost) tab True q e rest"
      by (simp only: append_assoc read[rule_format, OF budget le follows[OF edge]] k tail step[OF enough[unfolded k] le edge])
  qed
qed

lemma named_field_continuation:
  assumes edge: "continuation_allowed p (expr_node (EField x (NamedField m))) rest"
  shows "\<not> ty_starts (ty_sym ''::'') rest \<and> (\<forall>b tail. rest \<noteq> Group Round b # tail)"
proof (cases "operator_boundary (continuation_limit p) rest")
  case True
  show ?thesis using postfix_operator_boundary[OF True] by blast
next
  case False
  with edge show ?thesis by (auto simp: continuation_allowed_def postfix_prefix_boundary_def expr_node_def ty_sym_def)
qed

lemma reads_to_suffix_postfix:
  assumes recv: "reads_to_suffix tab postfix_precedence ts x" and prec: "p \<le> postfix_precedence"
    and valid: "operation_valid tab op"
    and field: "\<And>m. op = ProjectField m \<Longrightarrow> canonical_member_valid tab x m"
    and call: "\<And>args. op = CallArguments args \<Longrightarrow> direct_call_receiver x"
  shows "reads_to_suffix tab p (ts @ postfix_segment_tokens (operation_segment tab op))
       (postfix_segment_ast (operation_segment tab op) x)"
proof (rule reads_to_suffix_extend[OF recv prec])
  let ?seg = "operation_segment tab op"
  show "postfix_segment_tokens ?seg \<noteq> []" using operation_segment_valid[OF valid] unfolding postfix_segment_valid_def by blast
  show "continuation_allowed p (postfix_segment_ast ?seg x) rest \<Longrightarrow> continuation_allowed postfix_precedence x (postfix_segment_tokens ?seg @ rest)" for rest
    using call by (cases op; auto simp: continuation_allowed_def postfix_prefix_boundary_def
        field_segment_def index_segment_def call_segment_def typed_method_segment_def ty_sym_def)
  fix n q rest
  assume budget: "4 * weight (postfix_segment_tokens ?seg) + 1 \<le> Suc n"
    and q: "q \<le> postfix_precedence" and edge: "continuation_allowed p (postfix_segment_ast ?seg x) rest"
  have ready: "postfix_segment_ready ?seg x rest"
  proof (cases op)
    case (ProjectField m)
    have ok: "canonical_member_valid tab x m" by (rule field[OF ProjectField])
    show ?thesis using edge ok unfolding ProjectField
      by (cases m; auto simp: field_segment_def dest: named_field_continuation)
  qed (simp_all add: index_segment_def call_segment_def typed_method_segment_def)
  show "read_suffix (Suc n) tab True q x (postfix_segment_tokens ?seg @ rest) =
        read_suffix n tab True q (postfix_segment_ast ?seg x) rest"
    by (rule operation_segment_valid[OF valid, unfolded postfix_segment_valid_def, THEN conjunct2, rule_format,
          OF q budget ready])
qed

lemma cast_type_end:
  assumes rest: "continuation_allowed p (expr_node (ECast x t)) rest" and p: "p \<le> cast_precedence"
  shows "path_end rest" "ty_open_angles rest = None"
proof -
  have low: "p \<noteq> postfix_precedence" using p by (simp add: cast_precedence_def postfix_precedence_def)
  have stop: "operator_boundary (continuation_limit p) rest" and sep: "cast_separator rest"
    using rest p low unfolding continuation_allowed_def by (auto simp: expr_node_def)
  have no_path: "\<not> ty_starts (ty_sym ''::'') rest" by (rule postfix_operator_boundary(1)[OF stop])
  show "path_end rest" using no_path by (cases rest rule: path_end.cases; simp add: ty_sym_def)
  show "ty_open_angles rest = None" using sep
    by (cases rest rule: ty_open_angles.cases; auto simp: cast_separator_def ty_sym_def)
qed

lemma reads_to_suffix_cast:
  assumes recv: "reads_to_suffix tab cast_precedence ts x" and prec: "p \<le> cast_precedence"
    and valid: "type_path_tree_valid tab f"
  shows "reads_to_suffix tab p (ts @ token_name ''as'' # complete_type_prefix_tokens (type_path_tree_prefix f))
       (expr_node (ECast x (type_path_tree_ast tab f)))"
proof (rule reads_to_suffix_extend[OF recv prec])
  let ?ty = "complete_type_prefix_tokens (type_path_tree_prefix f)"
  let ?us = "token_name ''as'' # ?ty"
  let ?t = "type_path_tree_ast tab f"
  let ?e = "expr_node (ECast x ?t)"
  show "?us \<noteq> []" by simp
  show "continuation_allowed p ?e rest \<Longrightarrow> continuation_allowed cast_precedence x (?us @ rest)" for rest
    by (simp add: continuation_allowed_def token_name_def continuation_limit_def cast_precedence_def cast_separator_def ty_sym_def)
  fix n q rest
  assume "4 * weight ?us + 1 \<le> Suc n" and q: "q \<le> cast_precedence"
    and edge: "continuation_allowed p ?e rest"
  have fuel: "2 * weight ?ty \<le> ty_fuel (?us @ rest)"
    unfolding ty_fuel_def weight_def[symmetric] by simp
  have depth: "type_path_tree_depth f \<le> ty_fuel (?us @ rest)"
    by (rule order_trans[OF complete_type_path_tree_weight[OF valid] fuel])
  have read: "read_type (ty_fuel (?us @ rest)) tab (?ty @ rest) = Some (?t,rest)"
    by (rule read_type_path_tree_at_boundary[OF valid depth cast_type_end[OF edge prec]])
  show "read_suffix (Suc n) tab True q x (?us @ rest) = read_suffix n tab True q ?e rest"
    unfolding append_Cons token_name_def
    by (subst read_suffix.simps(2); simp add: Let_def q read[unfolded append_Cons token_name_def] del: read_type.simps read_suffix.simps)
qed

lemma unary_operand_from_suffix:
  assumes read: "reads_to_suffix tab binding ts e"
    and high: "unary_precedence \<le> binding" and low: "p \<le> unary_precedence"
    and edge: "continuation_allowed p node rest"
    and enough: "4 * weight ts + 2 \<le> n"
  shows "read_expr n tab True unary_precedence (ts @ rest) = Some (e,rest)"
proof -
  have boundary: "operand_prefix_boundary rest" using continuation_prefix_boundary[OF edge] low
    unfolding expression_prefix_boundary_def by auto
  have stop: "operator_boundary unary_precedence rest" by (rule unary_operand_boundary[OF boundary])
  have pre: "unary_precedence \<le> continuation_limit binding"
    using high by (simp add: continuation_limit_def)
  have no_cast: "\<not> binding \<le> cast_precedence" using high
    by (simp add: unary_precedence_def cast_precedence_def)
  have ready: "continuation_allowed binding e rest"
    using no_cast operator_boundary_weaken[OF stop pre] unfolding continuation_allowed_def by blast
  obtain cost where step: "\<forall>n q rest. 4 * weight ts + 2 \<le> n \<longrightarrow> q \<le> binding \<longrightarrow>
      continuation_allowed binding e rest \<longrightarrow>
      read_expr n tab True q (ts @ rest) = read_suffix (n - cost) tab True q e rest"
    using read unfolding reads_to_suffix_def by blast
  show ?thesis unfolding step[rule_format, OF enough high ready] by (rule operator_stop[OF stop])
qed

lemma reads_to_suffix_unary:
  assumes read: "reads_to_suffix tab unary_precedence ts e" and low: "p \<le> unary_precedence"
  shows "reads_to_suffix tab p (ty_sym (unary_text op) # ts) (expr_node (EUnOp op e))"
proof (rule prefix_reads_to_suffix)
  fix k rest
  assume k: "4 * weight (ty_sym (unary_text op) # ts) \<le> k"
    and edge: "continuation_allowed p (expr_node (EUnOp op e)) rest"
  obtain n where k: "k = Suc n" and n: "4 * weight ts + 2 \<le> n"
    using k by (cases k; auto simp: ty_sym_def)
  show "read_prefix k tab True ((ty_sym (unary_text op) # ts) @ rest) = Some (expr_node (EUnOp op e),rest)"
    unfolding k append_Cons
    by (rule read_unary_prefix[OF unary_operand_from_suffix[OF read order_refl low edge n]])
qed

lemma reads_to_suffix_borrow:
  assumes read: "reads_to_suffix tab (Suc unary_precedence) ts e" and low: "p \<le> unary_precedence"
    and start: "ts \<noteq> []" "hd ts \<noteq> token_name ''mut''"
  shows "reads_to_suffix tab p (ty_sym ''&'' # borrow_mode_tokens m @ ts) (expr_node (EBorrow m e))"
proof (rule prefix_reads_to_suffix)
  fix k rest
  assume k: "4 * weight (ty_sym ''&'' # borrow_mode_tokens m @ ts) \<le> k"
    and edge: "continuation_allowed p (expr_node (EBorrow m e)) rest"
  obtain n where k: "k = Suc n" and n: "4 * weight ts + 2 \<le> n"
    using k by (cases k; auto simp: ty_sym_def; arith)
  have mode: "take_mut (borrow_mode_tokens m @ ts @ rest) = (m,ts @ rest)"
  proof -
    obtain t tail where ts: "ts = t # tail" using start(1) by (cases ts; auto)
    show ?thesis
    proof (cases t)
      case (Atom kind word)
      show ?thesis using start(2) unfolding ts Atom
        by (cases kind; cases m; auto simp: token_name_def borrow_mode_tokens_def)
    qed (cases m; simp add: ts borrow_mode_tokens_def)
  qed
  show "read_prefix k tab True ((ty_sym ''&'' # borrow_mode_tokens m @ ts) @ rest) = Some (expr_node (EBorrow m e),rest)"
    unfolding k append_Cons append_assoc
    by (rule read_borrow_prefix[OF mode unary_operand_from_suffix[OF read le_SucI[OF order_refl] low edge n]])
qed

end

end
