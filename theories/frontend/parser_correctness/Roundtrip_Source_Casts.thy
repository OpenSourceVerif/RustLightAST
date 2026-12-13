theory Roundtrip_Source_Casts
  imports Roundtrip_Source_Suffixes Roundtrip_Cast_Tails
begin

context begin

definition source_simple_cast where
  "source_simple_cast e =
    (\<exists>lhs t. e = expr_node (ECast lhs t) \<and> source_binary_expr lhs)"

definition source_cast_operand where
  "source_cast_operand e = (source_binary_expr e \<or> source_simple_cast e)"

private lemma source_calls_not_cast_operand:
  "\<not> source_cast_operand (expr_node (call_node tab lhs args))"
  unfolding source_cast_operand_def source_simple_cast_def call_node_def expr_node_def
  by (cases lhs; auto simp: Let_def split: ekind.splits list.splits if_splits)

lemma read_suffix_cast_left:
  assumes read: "read_suffix n tab records p lhs tokens = Some (e,rest)" and target: "source_cast_operand e"
  shows "source_cast_operand lhs"
  apply (rule read_suffix_preserves_receiver_property[where P=source_cast_operand, OF read target])
   apply (simp only: source_calls_not_cast_operand)
  by (auto simp: source_cast_operand_def source_simple_cast_def expr_node_def)

lemma read_cast_suffix_step:
  assumes read: "read_suffix (Suc n) tab records p lhs tokens = Some (e,rest)"
    and target: "source_cast_operand e"
  shows "(lhs = e \<and> tokens = rest) \<or>
    (\<exists>spelling tail op rhs after. tokens = Atom PunctTok spelling # tail \<and>
       infix_supported op \<and> p \<le> infix_strength op \<and>
       read_expr n tab records (right_binding op) tail = Some (rhs,after) \<and>
       read_suffix n tab records p (infix_ast op lhs rhs) after = Some (e,rest)) \<or>
    (\<exists>tail t after. tokens = Atom NameTok ''as'' # tail \<and> p \<le> cast_precedence \<and>
       read_type (ty_fuel tokens) tab tail = Some (t,after) \<and>
       read_suffix n tab records p (expr_node (ECast lhs t)) after = Some (e,rest))"
  using read_source_suffix_step[OF read]
proof (elim disjE exE conjE)
  assume "lhs = e" "tokens = rest"
  then show ?thesis by blast
next
  fix node after
  assume step: "source_suffix_transition n tab records p lhs tokens node after"
    and following: "read_suffix n tab records p node after = Some (e,rest)"
  from step read_suffix_cast_left[OF following target] following show ?thesis
    by (cases rule: source_suffix_transition.cases; simp only: source_calls_not_cast_operand;
      auto simp: source_cast_operand_def source_simple_cast_def expr_node_def)
qed

private lemma source_cast_infix:
  assumes good: "source_cast_operand (infix_ast op lhs rhs)"
  shows "source_binary_expr lhs" "source_binary_expr rhs"
proof -
  have binary: "source_binary_expr (infix_ast op lhs rhs)"
  proof -
    have impossible: "\<not> source_simple_cast (infix_ast op lhs rhs)"
    proof (cases op)
      case (OrdinaryInfix b)
      then show ?thesis by (simp add: expr_node_def source_simple_cast_def)
    next
      case (AssignmentInfix opt)
      then show ?thesis by (cases opt; simp add: expr_node_def source_simple_cast_def)
    qed
    from good[unfolded source_cast_operand_def] impossible show ?thesis by blast
  qed
  have both: "source_binary_expr lhs \<and> source_binary_expr rhs"
  proof (cases op)
    case (OrdinaryInfix b)
    with binary show ?thesis by (simp add: expr_node_def)
  next
    case (AssignmentInfix opt)
    with binary show ?thesis by (cases opt; simp add: expr_node_def)
  qed
  from both show "source_binary_expr lhs" "source_binary_expr rhs" by simp_all
qed

lemma no_suffix_after_cast:
  assumes read: "read_suffix n tab records p (expr_node (ECast lhs ty)) tokens = Some (e,rest)"
    and allowed: "source_cast_operand e"
  shows "e = expr_node (ECast lhs ty)" "rest = tokens"
proof -
  have same: "e = expr_node (ECast lhs ty) \<and> rest = tokens"
  proof (cases n)
    case 0
    then show ?thesis using read by simp
  next
    case (Suc k)
    from read_cast_suffix_step[OF read[unfolded Suc] allowed] consider
      (Same) "expr_node (ECast lhs ty) = e" "tokens = rest"
    | (Infix) op rhs after where "read_suffix k tab records p (infix_ast op (expr_node (ECast lhs ty)) rhs) after = Some (e,rest)"
    | (Cast) t after where "read_suffix k tab records p (expr_node (ECast (expr_node (ECast lhs ty)) t)) after = Some (e,rest)"
      by blast
    then show ?thesis
    proof cases
      case Same
      then show ?thesis by simp
    next
      case (Infix op rhs after)
      from source_cast_infix(1)[OF read_suffix_cast_left[OF Infix allowed]]
      show ?thesis by (simp add: expr_node_def)
    next
      case (Cast t after)
      from read_suffix_cast_left[OF Cast allowed] show ?thesis
        by (auto simp: source_cast_operand_def source_simple_cast_def expr_node_def)
    qed
  qed
  from same show "e = expr_node (ECast lhs ty)" "rest = tokens" by simp_all
qed

private lemma binary_ast_not_cast:
  "binary_ast f \<noteq> expr_node (ECast lhs ty)"
proof -
  have "infix_ast op l r \<noteq> expr_node (ECast lhs ty)" for op l r
  proof (cases op)
    case (OrdinaryInfix b)
    then show ?thesis by (simp add: expr_node_def)
  next
    case (AssignmentInfix opt)
    then show ?thesis by (cases opt; simp add: expr_node_def)
  qed
  then show ?thesis by (cases f; auto simp: expr_node_def)
qed

definition source_cast_form where
  "source_cast_form tab f tf e =
    (\<exists>x t. e = expr_node (ECast x t) \<and> expression_form tab f x \<and>
       compound_type_valid tab tf \<and> compound_type_ast tf = t \<and> source_token_valid tab (Atom NameTok ''as''))"

lemma read_source_cast_suffix:
  assumes read: "read_suffix n tab records p lhs tokens = Some (e,rest)"
    and cast: "source_simple_cast e"
    and src: "list_all (source_token_valid tab) tokens"
    and before: "expression_form tab v lhs"
  shows "\<exists>f tf. source_cast_form tab f tf e \<and> list_all (source_token_valid tab) rest"
  using read src before
proof (induction n arbitrary: lhs tokens v)
  case 0
  have "lhs = e" using "0.prems"(1) by simp
  with cast "0.prems"(3) show ?case
    unfolding expression_form_def source_simple_cast_def using binary_ast_not_cast by blast
next
  case (Suc n)
  have allowed: "source_cast_operand e" using cast unfolding source_cast_operand_def by simp
  from read_cast_suffix_step[OF Suc.prems(1) allowed] consider
    (Stop) "lhs = e"
  | (Infix) spelling tail op rhs after where "tokens = Atom PunctTok spelling # tail" "infix_supported op"
      "read_expr n tab records (right_binding op) tail = Some (rhs,after)"
      "read_suffix n tab records p (infix_ast op lhs rhs) after = Some (e,rest)"
  | (Cast) tail t after where "tokens = Atom NameTok ''as'' # tail"
      "read_type (ty_fuel tokens) tab tail = Some (t,after)"
      "read_suffix n tab records p (expr_node (ECast lhs t)) after = Some (e,rest)"
    by blast
  then show ?case
  proof cases
    case Stop
    with cast Suc.prems(3) show ?thesis
      unfolding expression_form_def source_simple_cast_def using binary_ast_not_cast by blast
  next
    case (Infix spelling tail op rhs after)
    have tail: "list_all (source_token_valid tab) tail" using Suc.prems(2) unfolding Infix(1) by simp
    have rhs: "source_binary_expr rhs"
      by (rule source_cast_infix(2)[OF read_suffix_cast_left[OF Infix(4) allowed]])
    obtain w where form: "expression_form tab w rhs" and after: "list_all (source_token_valid tab) after"
      using read_source_binary_expression_form[OF Infix(3) rhs tail] by blast
    have inner: "expression_form tab (InfixValue op v w) (infix_ast op lhs rhs)"
      by (rule combine_binary_source_forms[OF Suc.prems(3) form Infix(2)])
    show ?thesis by (rule Suc.IH[OF Infix(4) after inner])
  next
    case (Cast tail t after)
    from no_suffix_after_cast[OF Cast(3) allowed] have shape: "e = expr_node (ECast lhs t)" and rest: "rest = after" .
    have tail: "list_all (source_token_valid tab) tail" and key: "source_token_valid tab (Atom NameTok ''as'')"
      using Suc.prems(2) unfolding Cast(1) by simp_all
    obtain tf where type: "compound_type_valid tab tf" "compound_type_ast tf = t"
      "list_all (source_token_valid tab) rest"
      using read_source_compound_type[OF Cast(2) tail] unfolding rest by blast
    have form: "source_cast_form tab v tf e"
      unfolding source_cast_form_def using shape Suc.prems(3) type key by blast
    show ?thesis using form type(3) by blast
  qed
qed


lemma read_source_cast_expression_form:
  assumes read: "read_expr n tab records p tokens = Some (e,rest)"
    and accepted: "source_simple_cast e" and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>f tf. source_cast_form tab f tf e \<and> list_all (source_token_valid tab) rest"
proof -
  have "(\<exists>f tf. source_cast_form tab f tf e) \<and> list_all (source_token_valid tab) rest"
  proof (rule read_source_suffix_expression[where
      shape=source_simple_cast and certificate="\<lambda>e. \<exists>f tf. source_cast_form tab f tf e",
      OF read accepted source])
    fix fuel r prec lhs tail node after
    assume step: "read_suffix fuel tab r prec lhs tail = Some (node,after)"
      and node: "source_simple_cast node" and "\<exists>k. lhs = expr_node k"
    have allowed: "source_cast_operand node" using node unfolding source_cast_operand_def by simp
    show "source_binary_expr lhs \<or> source_simple_cast lhs"
      using read_suffix_cast_left[OF step allowed] unfolding source_cast_operand_def .
  next
    fix lhs
    assume "source_simple_cast lhs"
    then show "\<exists>k. lhs = expr_node k \<and> suffix_created_node k"
      unfolding source_simple_cast_def by auto
  next
    fix fuel r prec lhs tail node after
    assume step: "read_suffix fuel tab r prec lhs tail = Some (node,after)"
      and node: "source_simple_cast node" and child: "source_simple_cast lhs"
    have allowed: "source_cast_operand node" using node unfolding source_cast_operand_def by simp
    obtain x t where lhs: "lhs = expr_node (ECast x t)"
      using child unfolding source_simple_cast_def by blast
    from no_suffix_after_cast[OF step[unfolded lhs] allowed] show "node = lhs \<and> after = tail"
      unfolding lhs by simp
  next
    fix fuel r prec lhs tail before node after
    assume step: "read_suffix fuel tab r prec lhs tail = Some (node,after)"
      and node: "source_simple_cast node" and prefix: "expression_form tab before lhs"
      and source: "list_all (source_token_valid tab) tail"
    show "(\<exists>f tf. source_cast_form tab f tf node) \<and> list_all (source_token_valid tab) after"
      using read_source_cast_suffix[OF step node source prefix] by blast
  qed
  then show ?thesis by blast
qed

end

end
