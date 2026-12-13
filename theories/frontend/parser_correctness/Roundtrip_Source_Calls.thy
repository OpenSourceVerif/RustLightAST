theory Roundtrip_Source_Calls
  imports Roundtrip_Postfix_Calls Roundtrip_Source_Suffixes
begin

context begin

definition source_simple_call where
  "source_simple_call e =
    ((\<exists>x args. e = expr_node (ECall x [] args) \<and> source_binary_expr x \<and> list_all source_binary_expr args)
     \<or> (\<exists>p x. source_binary_expr x \<and>
       (e = expr_node (EIdentity p [] x) \<or> e = expr_node (EBoxNew (Some p) x) \<or> e = expr_node (ERcNew (Some p) x))))"

definition source_call_operand where
  "source_call_operand e =
    (source_binary_expr e \<or> source_simple_call e \<or> (\<exists>p a. e = Expr (EPath p []) a))"

definition source_call_form where
  "source_call_form tab f fs e =
    (binary_tree_valid tab f \<and> printed_token_names_known tab (binary_tokens 0 f) \<and>
     list_all (\<lambda>a. binary_tree_valid tab a \<and> printed_token_names_known tab (binary_tokens 0 a)) fs \<and>
     e = expr_node (call_node tab (binary_ast f) (map binary_ast fs)))"

private lemma call_node_from_scope:
  assumes scope: "source_call_operand (expr_node (call_node tab lhs args))"
  shows "source_call_operand lhs" "list_all source_binary_expr args" "source_simple_call (expr_node (call_node tab lhs args))"
  using scope unfolding call_node_def source_call_operand_def source_simple_call_def
  by (cases lhs; auto simp: Let_def expr_node_def split: ekind.splits list.splits if_splits)+

private lemma simple_call_not_binary:
  "source_simple_call e \<Longrightarrow> \<not> source_binary_expr e"
  unfolding source_simple_call_def by (auto simp: expr_node_def)

private lemma call_infix_components:
  assumes "source_call_operand (infix_ast op lhs rhs)"
  shows "source_binary_expr lhs \<and> source_binary_expr rhs"
proof (cases op)
  case (OrdinaryInfix b)
  then show ?thesis using assms by (simp add: source_call_operand_def source_simple_call_def expr_node_def)
next
  case (AssignmentInfix opt)
  then show ?thesis using assms by (cases opt; simp add: source_call_operand_def source_simple_call_def expr_node_def)
qed

private lemma read_call_left:
  assumes read: "read_suffix n tab records p lhs tokens = Some (e,rest)"
    and scope: "source_call_operand e"
  shows "source_call_operand lhs"
proof (rule read_suffix_preserves_receiver_property[where P=source_call_operand, OF read scope])
  fix x args
  assume "source_call_operand (expr_node (call_node tab x args))"
  then show "source_call_operand x" by (rule call_node_from_scope(1))
qed (auto simp: source_call_operand_def source_simple_call_def expr_node_def)

private lemma read_call_has_no_next_step:
  assumes read: "read_suffix n tab records p value tokens = Some (e,rest)"
    and scope: "source_call_operand e" and start: "source_simple_call value"
  shows "e = value" "rest = tokens"
proof -
  have both: "e = value \<and> rest = tokens"
  proof (cases n)
    case 0
    then show ?thesis using read by simp
  next
    case (Suc k)
    have no_infix: "\<not> source_call_operand (infix_ast op (value) rhs)" for op rhs
    proof
      assume ok: "source_call_operand (infix_ast op (value) rhs)"
      from call_infix_components[OF ok] show False using simple_call_not_binary[OF start] by blast
    qed
    have no_call: "\<not> source_call_operand (expr_node (call_node tab (value) xs))" for xs
    proof
      assume ok: "source_call_operand (expr_node (call_node tab (value) xs))"
      have "source_call_operand value" by (rule call_node_from_scope(1)[OF ok])
      moreover have "call_node tab value xs = ECall value [] xs"
        using start by (auto simp: source_simple_call_def call_node_def expr_node_def)
      ultimately show False using ok simple_call_not_binary[OF start]
        by (auto simp: source_call_operand_def source_simple_call_def expr_node_def)
    qed
    from read_source_suffix_step[OF read[unfolded Suc]] show ?thesis
    proof (elim disjE exE conjE)
      assume "value = e" "tokens = rest"
      then show ?thesis by simp
    next
      fix step after
      assume step: "source_suffix_transition k tab records p value tokens step after"
        and following: "read_suffix k tab records p step after = Some (e,rest)"
      from step read_call_left[OF following scope] show ?thesis
        by (cases rule: source_suffix_transition.cases; simp only: no_call no_infix;
            auto simp: source_call_operand_def source_simple_call_def expr_node_def)
    qed
  qed
  from both show "e = value" "rest = tokens" by simp_all
qed


lemma read_source_call_arguments:
  assumes parse: "whole (delimited_list (Suc (length ts)) (read_expr n tab True 0)) ts = Some args"
    and tokens: "list_all (source_token_valid tab) ts" and args: "list_all source_binary_expr args"
  shows "\<exists>fs. list_all (\<lambda>a. binary_tree_valid tab a \<and> printed_token_names_known tab (binary_tokens 0 a)) fs
     \<and> map binary_ast fs = args"
proof (rule read_complete_delimited_source_images[OF parse tokens args])
  fix ts x more
  assume step: "read_expr n tab True 0 ts = Some (x,more)"
    and shape: "source_binary_expr x" and input: "list_all (source_token_valid tab) ts"
  show "\<exists>f. (binary_tree_valid tab f \<and> printed_token_names_known tab (binary_tokens 0 f)) \<and>
    binary_ast f = x \<and> list_all (source_token_valid tab) more"
    using read_source_binary_expression_form[OF step shape input] unfolding expression_form_def by blast
qed

private lemma binary_form_not_call:
  assumes form: "expression_form tab v x" and call: "source_simple_call x"
  shows False
proof -
  have mine: "\<not> source_simple_call (infix_ast op a b)" for op a b
  proof (cases op)
    case (OrdinaryInfix d)
    then show ?thesis by (simp add: source_simple_call_def expr_node_def)
  next
    case (AssignmentInfix d)
    then show ?thesis by (cases d; simp add: source_simple_call_def expr_node_def)
  qed
  have "source_simple_call (binary_ast v)" using form call unfolding expression_form_def by simp
  with mine show False by (cases v; auto simp: source_simple_call_def expr_node_def)
qed

private lemma read_call_suffix_origin:
  assumes read: "read_suffix (Suc n) tab records p lhs tokens = Some (e,rest)"
    and scope: "source_call_operand e"
  obtains (Stop) "lhs = e"
    | (Infix) op written before rhs after where "tokens = Atom PunctTok written # before" "infix_supported op"
      "read_expr n tab records (right_binding op) before = Some (rhs,after)"
      "read_suffix n tab records p (infix_ast op lhs rhs) after = Some (e,rest)"
    | (Call) inside after args where "tokens = Group Round inside # after"
      "whole (delimited_list (Suc (length inside)) (read_expr n tab True 0)) inside = Some args"
      "read_suffix n tab records p (expr_node (call_node tab lhs args)) after = Some (e,rest)"
proof -
  from read_source_suffix_step[OF read] show thesis
  proof (elim disjE exE conjE)
    assume "lhs = e" then show thesis by (rule Stop)
  next
    fix node after
    assume step: "source_suffix_transition n tab records p lhs tokens node after"
      and following: "read_suffix n tab records p node after = Some (e,rest)"
    have valid: "source_call_operand node" by (rule read_call_left[OF following scope])
    from step valid following show thesis
      by (cases rule: source_suffix_transition.cases;
        auto intro: Infix Call simp: source_call_operand_def source_simple_call_def expr_node_def)
  qed
qed

private lemma read_source_call_suffix_form:
  assumes read: "read_suffix n tab records p lhs tokens = Some (e,rest)"
    and call: "source_simple_call e" and src: "list_all (source_token_valid tab) tokens"
    and lhs: "expression_form tab v lhs"
  shows "\<exists>f fs. source_call_form tab f fs e \<and> list_all (source_token_valid tab) rest"
  using read src lhs
proof (induction n arbitrary: lhs tokens v)
  case 0
  have equal: "lhs = e" using "0.prems"(1) by simp
  show ?case by (rule FalseE[OF binary_form_not_call[OF "0.prems"(3)[unfolded equal] call]])
next
  case (Suc n)
  have scope: "source_call_operand e" using call unfolding source_call_operand_def by simp
  show ?case
  proof (rule read_call_suffix_origin[OF Suc.prems(1) scope])
    assume "lhs = e"
    with Suc.prems(3) call show ?thesis by (blast dest: binary_form_not_call)
  next
    fix op written before rhs after
    assume shape: "tokens = Atom PunctTok written # before" and op: "infix_supported op"
      and rhs: "read_expr n tab records (right_binding op) before = Some (rhs,after)"
      and rest: "read_suffix n tab records p (infix_ast op lhs rhs) after = Some (e,rest)"
    have before: "list_all (source_token_valid tab) before" using Suc.prems(2) unfolding shape by simp
    have supported: "source_binary_expr rhs"
      using call_infix_components[OF read_call_left[OF rest scope]] by simp
    obtain w where w: "expression_form tab w rhs" and after: "list_all (source_token_valid tab) after"
      using read_source_binary_expression_form[OF rhs supported before] by blast
    have form: "expression_form tab (InfixValue op v w) (infix_ast op lhs rhs)"
      by (rule combine_binary_source_forms[OF Suc.prems(3) w op])
    show ?thesis by (rule Suc.IH[OF rest after form])
  next
    fix inside after args
    assume input: "tokens = Group Round inside # after"
      and read_args: "whole (delimited_list (Suc (length inside)) (read_expr n tab True 0)) inside = Some args"
      and follow: "read_suffix n tab records p (expr_node (call_node tab lhs args)) after = Some (e,rest)"
    from call_node_from_scope[OF read_call_left[OF follow scope]]
    have valid: "list_all source_binary_expr args"
      and built: "source_simple_call (expr_node (call_node tab lhs args))" by simp_all
    from read_call_has_no_next_step[OF follow scope built]
    have e: "e = expr_node (call_node tab lhs args)" and rest: "rest = after" .
    have inside: "list_all (source_token_valid tab) inside" and after: "list_all (source_token_valid tab) rest"
      using Suc.prems(2) unfolding input rest by (simp_all add: source_token_valid_def list_all_iff)
    obtain fs where children: "list_all (\<lambda>a. binary_tree_valid tab a \<and> printed_token_names_known tab (binary_tokens 0 a)) fs"
      and args: "map binary_ast fs = args" using read_source_call_arguments[OF read_args inside valid] by blast
    have lhs: "binary_ast v = lhs" using Suc.prems(3) unfolding expression_form_def by simp
    have form: "source_call_form tab v fs e"
      using Suc.prems(3) children unfolding source_call_form_def expression_form_def e lhs args by simp
    show ?thesis using form after by blast
  qed
qed


lemma read_source_call_expression_form:
  assumes read: "read_expr n tab records p tokens = Some (e,rest)"
    and accepted: "source_simple_call e" and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>f fs. source_call_form tab f fs e \<and> list_all (source_token_valid tab) rest"
proof -
  have "(\<exists>f fs. source_call_form tab f fs e) \<and> list_all (source_token_valid tab) rest"
  proof (rule read_source_suffix_expression[where
      shape=source_simple_call and certificate="\<lambda>e. \<exists>f fs. source_call_form tab f fs e",
      OF read accepted source])
    fix fuel r prec lhs tail node after
    assume step: "read_suffix fuel tab r prec lhs tail = Some (node,after)"
      and node: "source_simple_call node" and unannotated: "\<exists>k. lhs = expr_node k"
    have allowed: "source_call_operand node" using node unfolding source_call_operand_def by simp
    show "source_binary_expr lhs \<or> source_simple_call lhs"
      using read_call_left[OF step allowed] unannotated
      by (auto simp: source_call_operand_def expr_node_def)
  next
    fix lhs
    assume "source_simple_call lhs"
    then show "\<exists>k. lhs = expr_node k \<and> suffix_created_node k"
      unfolding source_simple_call_def by auto
  next
    fix fuel r prec lhs tail node after
    assume step: "read_suffix fuel tab r prec lhs tail = Some (node,after)"
      and node: "source_simple_call node" and child: "source_simple_call lhs"
    have allowed: "source_call_operand node" using node unfolding source_call_operand_def by simp
    from read_call_has_no_next_step[OF step allowed child] show "node = lhs \<and> after = tail" by simp
  next
    fix fuel r prec lhs tail before node after
    assume step: "read_suffix fuel tab r prec lhs tail = Some (node,after)"
      and node: "source_simple_call node" and prefix: "expression_form tab before lhs"
      and source: "list_all (source_token_valid tab) tail"
    show "(\<exists>f fs. source_call_form tab f fs node) \<and> list_all (source_token_valid tab) after"
      using read_source_call_suffix_form[OF step node source prefix] by blast
  qed
  then show ?thesis by blast
qed

end

end
