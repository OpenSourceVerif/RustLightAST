theory Roundtrip_Source_Field_Calls
  imports Roundtrip_Source_Infix Roundtrip_Postfix_Field_Calls
begin

context begin

definition source_named_field_call where
  "source_named_field_call e = (\<exists>recv label args.
     e = expr_node (ECall (expr_node (EField recv (NamedField label))) [] args) \<and>
     source_binary_expr recv \<and> list_all source_binary_expr args)"

definition source_field_call_operand where
  "source_field_call_operand e = (source_projection_expr e \<or> source_named_field_call e)"

definition source_field_call_form where
  "source_field_call_form tab f m args e =
    (\<exists>name label. m = WrittenMember name label \<and>
    binary_tree_valid tab f \<and> printed_token_names_known tab (binary_tokens 0 f) \<and>
    canonical_member_valid tab (binary_ast f) m \<and>
    list_all (\<lambda>a. binary_tree_valid tab a \<and> printed_token_names_known tab (binary_tokens 0 a)) args \<and>
    e = expr_node (ECall (expr_node (EField (binary_ast f) (NamedField label))) [] (map binary_ast args)))"

private lemma named_call_node_shape:
  assumes "source_named_field_call (expr_node (call_node tab lhs args))"
  obtains x name where "lhs = expr_node (EField x (NamedField name))"
    "call_node tab lhs args = ECall lhs [] args" "source_binary_expr x" "list_all source_binary_expr args"
  using assms unfolding source_named_field_call_def call_node_def
  by (cases lhs; auto simp: expr_node_def Let_def split: ekind.splits list.splits if_splits)

private lemma read_field_call_receiver:
  assumes read: "read_suffix n tab records p lhs tokens = Some (e,rest)"
    and supported: "source_field_call_operand e"
  shows "source_field_call_operand lhs"
proof (rule read_suffix_preserves_receiver_property[where P=source_field_call_operand, OF read supported])
  fix x args
  assume call: "source_field_call_operand (expr_node (call_node tab x args))"
  from call[unfolded source_field_call_operand_def] show "source_field_call_operand x"
  proof
    assume "source_projection_expr (expr_node (call_node tab x args))"
    then have "source_projection_expr x" by (rule projection_scope_call(1))
    then show ?thesis unfolding source_field_call_operand_def by simp
  next
    assume named: "source_named_field_call (expr_node (call_node tab x args))"
    obtain receiver name where x: "x = expr_node (EField receiver (NamedField name))"
      and binary: "source_binary_expr receiver" by (rule named_call_node_shape[OF named])
    from binary_scope_atom[OF binary] show ?thesis unfolding x source_field_call_operand_def
      by (simp add: expr_node_def)
  qed
qed (auto simp: source_field_call_operand_def source_named_field_call_def expr_node_def
     split: ekind.splits intro: binary_scope_atom)

private lemma field_call_terminal:
  assumes read: "read_suffix n tab records p lhs tokens = Some (e,rest)"
    and supported: "source_field_call_operand e" and call: "source_named_field_call lhs"
  shows "e = lhs \<and> rest = tokens"
proof (cases n)
  case 0
  with read show ?thesis by simp
next
  case (Suc k)
  obtain receiver label args where lhs: "lhs = expr_node (ECall (expr_node (EField receiver (NamedField label))) [] args)"
    using call unfolding source_named_field_call_def by blast
  have not_projected: "\<not> source_projection_expr lhs"
    unfolding lhs by (simp add: expr_node_def)
  have no_call: "\<not> source_field_call_operand (expr_node (call_node tab lhs xs))" for xs
    using named_call_node_shape[of tab lhs xs] projection_scope_call(1)[of tab lhs xs] not_projected
    unfolding lhs source_field_call_operand_def by (auto simp: expr_node_def)
  have no_infix: "\<not> source_field_call_operand (infix_ast op lhs rhs)" for op rhs
  proof (cases op)
    case (OrdinaryInfix b)
    then show ?thesis by (simp add: lhs source_field_call_operand_def source_named_field_call_def expr_node_def)
  next
    case (AssignmentInfix opt)
    then show ?thesis by (cases opt; simp add: lhs source_field_call_operand_def source_named_field_call_def expr_node_def)
  qed
  from read_source_suffix_step[OF read[unfolded Suc]] show ?thesis
  proof (elim disjE exE conjE)
    assume "lhs = e" "tokens = rest"
    then show ?thesis by simp
  next
    fix node after
    assume trans: "source_suffix_transition k tab records p lhs tokens node after"
      and later: "read_suffix k tab records p node after = Some (e,rest)"
    from trans read_field_call_receiver[OF later supported] show ?thesis
      by (cases rule: source_suffix_transition.cases; simp only: no_call no_infix;
        auto simp: lhs source_field_call_operand_def source_named_field_call_def expr_node_def)
  qed
qed

private lemma split_projection_receivers:
  "projection_receivers tab recv (ops @ [op]) \<Longrightarrow>
   projection_receivers tab recv ops \<and>
   operation_receiver tab (fold (postfix_segment_ast \<circ> operation_segment tab) ops recv) op"
  by (induction ops arbitrary: recv; simp)

private lemma name_from_projected_field:
  assumes form: "source_projection_form tab f ops (expr_node (EField x (NamedField label)))"
    and binary: "source_binary_expr x"
  obtains name where "expression_form tab f x" "canonical_member_valid tab x (WrittenMember name label)"
proof (cases ops rule: rev_cases)
  case Nil
  have "binary_ast f = expr_node (EField x (NamedField label))"
    using form unfolding Nil source_projection_form_def program_ast_def by simp
  moreover have "infix_ast op l r \<noteq> expr_node (EField x (NamedField label))" for op l r
  proof (cases op)
    case (OrdinaryInfix b)
    then show ?thesis by (simp add: expr_node_def)
  next
    case (AssignmentInfix opt)
    then show ?thesis by (cases opt; simp add: expr_node_def)
  qed
  ultimately show thesis by (cases f; auto simp: expr_node_def)
next
  case (snoc before op)
  let ?lhs = "program_ast tab f before"
  have node: "postfix_segment_ast (operation_segment tab op) ?lhs = expr_node (EField x (NamedField label))"
    using form unfolding snoc source_projection_form_def program_ast_def by (simp add: fold_append)
  have all: "projection_receivers tab (binary_ast f) (before @ [op])"
    using form unfolding source_projection_form_def snoc by (simp_all add: list_all_append)
  have prior: "projection_receivers tab (binary_ast f) before" and rx: "operation_receiver tab ?lhs op"
    using split_projection_receivers[OF all] unfolding program_ast_def by simp_all
  have source_name: "canonical_member_ast m = NamedField label \<Longrightarrow> \<exists>name. m = WrittenMember name label" for m
    by (cases m; simp)
  obtain name where last: "op = ProjectField (WrittenMember name label)" and e: "?lhs = x"
    using rx node by (cases op; auto simp: field_segment_def index_segment_def call_segment_def
      typed_method_segment_def expr_node_def dest: source_name)
  have field: "canonical_member_valid tab x (WrittenMember name label)" using rx unfolding e last by simp
  have prefix: "source_projection_form tab f before x"
    using form prior e unfolding source_projection_form_def snoc by (simp add: list_all_append)
  show thesis by (rule that[OF projection_form_binary[OF prefix binary] field])
qed


private lemma projection_form_not_called_field:
  assumes form: "source_projection_form tab f ops e"
  shows "\<not> source_named_field_call e"
proof
  assume "source_named_field_call e"
  then obtain x label args where e: "e = expr_node (ECall (expr_node (EField x (NamedField label))) [] args)"
    unfolding source_named_field_call_def by blast
  show False
  proof (cases ops rule: rev_cases)
    case Nil
    have expr: "binary_ast f = expr_node (ECall (expr_node (EField x (NamedField label))) [] args)"
      using form unfolding source_projection_form_def program_ast_def Nil e by simp
    have "infix_ast op a b \<noteq> expr_node (ECall (expr_node (EField x (NamedField label))) [] args)" for op a b
    proof (cases op)
      case (OrdinaryInfix b)
      then show ?thesis by (simp add: expr_node_def)
    next
      case (AssignmentInfix opt)
      then show ?thesis by (cases opt; simp add: expr_node_def)
    qed
    with expr show False by (cases f; auto simp: expr_node_def)
  next
    case (snoc before op)
    have receivers: "projection_receivers tab (binary_ast f) (before @ [op])"
      using form unfolding source_projection_form_def snoc by simp
    have recv: "operation_receiver tab (program_ast tab f before) op"
      using split_projection_receivers[OF receivers] unfolding program_ast_def by simp
    have node: "postfix_segment_ast (operation_segment tab op) (program_ast tab f before) = e"
      using form unfolding snoc source_projection_form_def program_ast_def by (simp add: fold_append)
    show False using recv node unfolding e
      by (cases op; auto simp: expr_node_def field_segment_def index_segment_def call_segment_def typed_method_segment_def)
  qed
qed

private lemma read_source_field_call_suffix:
  assumes read: "read_suffix n tab records p lhs tokens = Some (e,rest)"
    and allowed: "source_named_field_call e" and form: "source_projection_form tab f ops lhs"
    and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>g m args. source_field_call_form tab g m args e \<and> list_all (source_token_valid tab) rest"
  using read form source
proof (induction n arbitrary: lhs tokens f ops)
  case 0
  have same: "lhs = e" using "0.prems"(1) by simp
  show ?case using projection_form_not_called_field[OF "0.prems"(2)[unfolded same]] allowed by blast
next
  case (Suc n)
  have scope: "source_field_call_operand e" using allowed unfolding source_field_call_operand_def by simp
  from read_source_suffix_step[OF Suc.prems(1)] show ?case
  proof (elim disjE exE conjE)
    assume same: "lhs = e" and "tokens = rest"
    show ?thesis using projection_form_not_called_field[OF Suc.prems(2)[unfolded same]] allowed by blast
  next
    fix node after
    assume step: "source_suffix_transition n tab records p lhs tokens node after"
      and later: "read_suffix n tab records p node after = Some (e,rest)"
    have node: "source_field_call_operand node" by (rule read_field_call_receiver[OF later scope])
    from node[unfolded source_field_call_operand_def] show ?thesis
    proof
      assume projection: "source_projection_expr node"
      obtain g gs where f: "source_projection_form tab g gs node" and after: "list_all (source_token_valid tab) after"
        using projection_source_step[OF step projection Suc.prems(3,2)] read_source_value_argument by metis
      show ?thesis by (rule Suc.IH[OF later f after])
    next
      assume call: "source_named_field_call node"
      have no_infix: "\<not> source_named_field_call (infix_ast op x y)" for op x y
      proof (cases op)
        case (OrdinaryInfix b)
        then show ?thesis by (simp add: source_named_field_call_def expr_node_def)
      next
        case (AssignmentInfix opt)
        then show ?thesis by (cases opt; simp add: source_named_field_call_def expr_node_def)
      qed
      from step call obtain inside args where
        input: "tokens = Group Round inside # after"
        and args: "whole (delimited_list (Suc (length inside)) (read_expr n tab True 0)) inside = Some args"
        and eq: "node = expr_node (call_node tab lhs args)"
        by (cases rule: source_suffix_transition.cases; simp only: no_infix;
            auto simp: source_named_field_call_def expr_node_def)
      obtain x label where lhs: "lhs = expr_node (EField x (NamedField label))"
        and call: "call_node tab lhs args = ECall lhs [] args"
        and binary: "source_binary_expr x" and all: "list_all source_binary_expr args"
        by (rule named_call_node_shape[OF call[unfolded eq]])
      have e: "e = expr_node (ECall lhs [] args)" and rest: "rest = after"
        using field_call_terminal[OF later scope] \<open>source_named_field_call node\<close> eq call by simp_all
      obtain name where base: "expression_form tab f x" and m: "canonical_member_valid tab x (WrittenMember name label)"
        by (rule name_from_projected_field[OF Suc.prems(2)[unfolded lhs] binary])
      have inside: "list_all (source_token_valid tab) inside" and after: "list_all (source_token_valid tab) rest"
        using Suc.prems(3) unfolding input rest by (simp_all add: source_token_valid_def list_all_iff)
      obtain fs where args_form: "list_all (\<lambda>a. binary_tree_valid tab a \<and> printed_token_names_known tab (binary_tokens 0 a)) fs"
        and args_ast: "map binary_ast fs = args"
        using read_source_call_arguments[OF args inside all] by blast
      have "source_field_call_form tab f (WrittenMember name label) fs e"
        using base m args_form args_ast unfolding source_field_call_form_def expression_form_def e lhs by auto
      with after show ?thesis by blast
    qed
  qed
qed

lemma read_source_field_call_expression:
  assumes read: "read_expr n tab records p tokens = Some (e,rest)"
    and supported: "source_named_field_call e" and input: "list_all (source_token_valid tab) tokens"
  shows "\<exists>f m args. source_field_call_form tab f m args e \<and> list_all (source_token_valid tab) rest"
  using assms
proof (induction n arbitrary: records p tokens e rest rule: less_induct)
  case (less n)
  obtain k where n: "n = Suc k" using less.prems(1) by (cases n; auto)
  obtain lhs tail where prefix: "read_prefix k tab records tokens = Some (lhs,tail)"
    and suffix: "read_suffix k tab records p lhs tail = Some (e,rest)"
    using less.prems(1) unfolding n by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have scope: "source_field_call_operand e"
    using less.prems(2) unfolding source_field_call_operand_def by simp
  from read_field_call_receiver[OF suffix scope, unfolded source_field_call_operand_def] show ?case
  proof
    assume shape: "source_projection_expr lhs"
    have pref: "read_expr (Suc k) tab records (Suc postfix_precedence) tokens = Some (lhs,tail)"
      by (subst read_expr.simps(2); simp only: prefix Option.bind.simps prod.case stopped_read_suffix[OF high_binding_stops_suffix])
    obtain f ops where form: "source_projection_form tab f ops lhs" and tail: "list_all (source_token_valid tab) tail"
      using read_source_projection_program[OF pref shape less.prems(3)] by blast
    show ?thesis by (rule read_source_field_call_suffix[OF suffix less.prems(2) form tail])
  next
    assume call: "source_named_field_call lhs"
    have same: "e = lhs \<and> rest = tail" by (rule field_call_terminal[OF suffix scope call])
    obtain node where node: "lhs = expr_node node" and kind: "suffix_created_node node"
      using call unfolding source_named_field_call_def by auto
    obtain m inside after where k: "k = Suc m" and tokens: "tokens = Group Round inside # tail"
      and inner: "read_expr m tab True 0 inside = Some (e,after)"
      using read_source_suffix_created_prefix[OF prefix[unfolded node] kind] same node by blast
    have m: "m < n" unfolding n k by simp
    have inside: "list_all (source_token_valid tab) inside" and tail: "list_all (source_token_valid tab) tail"
      using less.prems(3) unfolding tokens by (simp_all add: source_token_valid_def list_all_iff)
    show ?thesis using less.IH[OF m inner less.prems(2) inside] same tail by blast
  qed
qed

end

end
