theory Roundtrip_Postfix_Field_Calls
  imports Roundtrip_Postfix_Calls Roundtrip_Postfix_Members
begin

context begin

definition named_field_call_tokens where
  "named_field_call_tokens e m args =
      [Group Round (binary_field_tokens e m), Group Round (call_argument_tokens args)]"

definition named_field_call_text where
  "named_field_call_text e m args = parens (binary_field_text e m) @ call_argument_text args"

definition named_field_call_steps where
  "named_field_call_steps e args = binary_field_steps e + 2 + call_argument_steps args"

private lemma read_field_before_call:
  assumes binary: "binary_tree_valid tab e" and member: "canonical_member_valid tab (binary_ast e) m"
    and budget: "4 * weight (binary_field_tokens e m) + 2 \<le> n"
  shows "read_expr (Suc n) tab True 0 (binary_field_tokens e m) =
      Some (expr_node (EField (binary_ast e) (canonical_member_ast m)),[])"
proof -
  have flat: "\<not> starts_block_expression (binary_field_tokens e m)"
    unfolding binary_field_tokens_def by (rule binary_receiver_is_nonblock[OF binary])
  show ?thesis using read_binary_field_as_statement[OF binary member budget]
    unfolding read_statement_expr_def
    by (simp only: read_expr.simps(2) flat simp_thms if_False split: prod.split)
qed

lemma read_named_field_call_as_statement:
  assumes binary: "binary_tree_valid tab e"
    and member: "canonical_member_valid tab (binary_ast e) (WrittenMember name label)"
    and args: "list_all (binary_tree_valid tab) args"
    and budget: "4 * weight (named_field_call_tokens e (WrittenMember name label) args) + 2 \<le> n"
  shows "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
      (named_field_call_tokens e (WrittenMember name label) args) =
      Some (expr_node (ECall (expr_node (EField (binary_ast e) (NamedField label))) [] (map binary_ast args)),[])"
proof -
  let ?field = "expr_node (EField (binary_ast e) (NamedField label))"
  let ?ft = "binary_field_tokens e (WrittenMember name label)"
  let ?args = "call_argument_tokens args"
  let ?tail = "[Group Round ?args]"
  let ?result = "expr_node (ECall ?field [] (map binary_ast args))"
  have count: "weight (named_field_call_tokens e (WrittenMember name label) args) =
      Suc (weight ?ft) + Suc (weight ?args)"
    by (simp add: named_field_call_tokens_def weight_def)
  obtain k where n: "n = Suc (Suc k)" using budget by (cases n; cases "n - 1"; auto)
  have left: "4 * weight ?ft + 2 \<le> k" and right: "4 * weight ?args + 2 \<le> Suc k"
    using budget unfolding count n by arith+
  have inner: "read_expr (Suc k) tab True 0 ?ft = Some (?field,[])"
    using read_field_before_call[OF binary member left] by simp
  have shape: "?ft \<noteq> []" "last ?ft \<noteq> ty_sym '',''"
    by (simp_all add: binary_field_tokens_def ty_sym_def)
  have prefix: "read_prefix n tab True (Group Round ?ft # ?tail) = Some (?field,?tail)"
    unfolding n by (rule grouped_prefix[OF inner shape])
  have call_args: "whole (delimited_list (Suc (length ?args)) (read_expr (Suc k) tab True 0)) ?args =
      Some (map binary_ast args)"
    by (rule read_binary_arguments[OF args right])
  have call: "call_node tab ?field (map binary_ast args) = ECall ?field [] (map binary_ast args)"
    by (simp add: call_node_def expr_node_def)
  have stop: "read_suffix (Suc k) tab True 0 ?result [] = Some (?result,[])"
    by (rule stopped_read_suffix; simp)
  have prec: "0 \<le> postfix_precedence" by simp
  have suffix: "read_suffix n tab True 0 ?field ?tail = Some (?result,[])"
    using call_suffix_step[OF prec call_args, of True ?field "[]"] stop unfolding n call by simp
  show ?thesis unfolding named_field_call_tokens_def read_statement_expr_def
    using prefix suffix by (simp only: starts_block_expression.simps Option.bind.simps prod.case simp_thms if_False)
qed

lemma scan_named_field_call:
  assumes binary: "binary_tree_valid tab e" and member: "canonical_member_valid tab (binary_ast e) m"
    and args: "list_all (binary_tree_valid tab) args"
  shows "scans_as (named_field_call_steps e args) (named_field_call_text e m args) (named_field_call_tokens e m args)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n c s a st
  assume "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  let ?field = "binary_field_text e m"
  let ?ft = "binary_field_tokens e m"
  let ?fs = "binary_field_steps e + 2"
  let ?tail = "call_argument_text args"
  let ?inner = "comma_join (map (binary_text 0) args)"
  let ?fuel = "call_argument_steps args + n"
  have head: "lx_scan (?fs + ?fuel) (parens ?field @ ?tail @ c # s) a st =
       lx_scan ?fuel (?tail @ c # s) (Group Round ?ft # a) st"
    using scans_closed_piece_at[OF scan_round_closed_piece[OF binary_field_scans[OF binary member]],
        of ?fuel "CHR ''(''" "?inner @ CHR '')'' # c # s" a st]
    by (simp only: call_argument_text_def parens_def enclosure_def append_Cons append_assoc append_Nil rev.simps)
  have tail: "lx_scan ?fuel (?tail @ c # s) (Group Round ?ft # a) st =
      lx_scan n (c # s) (rev [Group Round (call_argument_tokens args)] @ Group Round ?ft # a) st"
    by (rule scans_closed_piece_at[OF scan_binary_call_arguments[OF args]])
  show "lx_scan (named_field_call_steps e args + n) (named_field_call_text e m args @ c # s) a st =
      lx_scan n (c # s) (rev (named_field_call_tokens e m args) @ a) st"
    using trans[OF head tail] unfolding named_field_call_steps_def named_field_call_text_def named_field_call_tokens_def
    by (simp only: add.assoc append_assoc rev.simps append_Cons append_Nil)
qed


lemma named_field_call_tail_valid:
  assumes binary: "binary_tree_valid tab e"
    and member: "canonical_member_valid tab (binary_ast e) (WrittenMember name label)"
    and args: "list_all (binary_tree_valid tab) args"
  shows "printed_block_valid tab (printed_expression_tail
      (expr_node (ECall (expr_node (EField (binary_ast e) (NamedField label))) [] (map binary_ast args)))
      (named_field_call_text e (WrittenMember name label) args)
      (named_field_call_tokens e (WrittenMember name label) args) (named_field_call_steps e args))"
proof -
  let ?member = "WrittenMember name label"
  let ?field = "expr_node (EField (binary_ast e) (NamedField label))"
  let ?e = "expr_node (ECall ?field [] (map binary_ast args))"
  let ?text = "named_field_call_text e ?member args"
  let ?ts = "named_field_call_tokens e ?member args"
  let ?steps = "named_field_call_steps e args"
  have field: "expression_text tab 0 ?field = binary_field_text e ?member"
    using canonical_member_print[OF member] print_binary[OF binary, of postfix_precedence]
    by (simp add: expr_node_def parenthesize_def binary_field_text_def)
  have arg_text: "map (expression_text tab 0) (map binary_ast args) = map (binary_text 0) args"
    unfolding map_map
  proof (rule map_cong[OF refl])
    fix a
    assume "a \<in> set args"
    with args have "binary_tree_valid tab a" by (simp add: list_all_iff)
    then show "(expression_text tab 0 \<circ> binary_ast) a = binary_text 0 a" by (simp add: print_binary)
  qed
  have render: "expression_text tab 0 ?e = ?text"
    unfolding expr_node_def expression_text.simps expression_kind_text.simps named_field_call_text_def call_argument_text_def
    using field[unfolded expr_node_def] arg_text
    by (simp only: expr.case ekind.case member.case field[unfolded expr_node_def] arg_text
         turbofish_def list.distinct refl if_True append_Nil parenthesize_def not_less_zero if_False
         binary_field_text_def print_binary[OF binary, of postfix_precedence]
         canonical_member_print[OF member, unfolded canonical_member_ast.simps])
  have length: "binary_field_steps e \<le> length (binary_field_text e ?member)"
    using printed_block_fuel[OF binary_field_tail_valid[OF binary member]]
    by (simp add: printed_expression_tail_def)
  have fuel: "?steps \<le> length ?text"
    using length binary_argument_steps_bound[OF args]
    unfolding named_field_call_steps_def named_field_call_text_def parens_def enclosure_def by simp
  have starts: "?text \<noteq> []" "\<not> lx_space (hd ?text)"
    by (simp_all add: named_field_call_text_def parens_def enclosure_def lx_space_def)
  have tokens: "expression_tail_tokens ?ts"
    by (simp add: named_field_call_tokens_def expression_tail_tokens_def ty_sym_def)
  show ?thesis by (rule printed_expression_tail_valid[OF render scan_named_field_call[OF binary member args]
        fuel starts tokens read_named_field_call_as_statement[OF binary member args]])
qed

end

end
