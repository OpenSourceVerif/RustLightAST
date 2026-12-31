theory Roundtrip_Projection_Statements
  imports Roundtrip_Source_Projections Roundtrip_Printed_Statements
begin

context begin

private lemma read_projection_program_before_semicolon:
  assumes base: "binary_tree_valid tab e" and ops: "list_all (operation_valid tab) ops"
    and nonempty: "ops \<noteq> []"
    and ready: "projection_receivers tab (binary_ast e) ops"
    and fuel: "4 * weight (program_tokens tab e ops) + 2 \<le> n"
  shows "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
      (program_tokens tab e ops @ ty_sym '';'' # rest) =
      Some (program_ast tab e ops,ty_sym '';'' # rest)"
proof -
  let ?rest = "ty_sym '';'' # rest"
  have boundary: "\<not> ty_starts (ty_sym ''::'') ?rest" "\<And>b suffix. ?rest \<noteq> Group Round b # suffix"
    by (simp_all add: ty_sym_def)
  have stop: "stopped_suffix 0 ?rest"
    by (simp add: ty_sym_def assignment_tokens_def read_operator_def operators_code)
  have bound: "4 * weight (program_tokens tab e ops) + 1 \<le> n" using fuel by arith
  show ?thesis
    by (rule read_program_expression_before[OF base ops nonempty projection_program_ready_at_boundary[OF ready boundary] stop bound])
qed

lemma read_expression_statement_at_semicolon:
  assumes parsed: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
        (ts @ ty_sym '';'' # after) = Some (e,ty_sym '';'' # after)"
    and tokens: "expression_tail_tokens ts"
    and rest: "read_rust_block n tab after = Some (Body ss tail)"
  shows "read_rust_block (Suc n) tab (ts @ ty_sym '';'' # after) = Some (Body (SExpr e True # ss) tail)"
proof -
  obtain first more where ts: "ts = first # more" and head: "first \<notin>
        {ty_sym '';'', Atom NameTok ''let'', Atom NameTok ''return'', Atom NameTok ''break'',
         Atom NameTok ''continue'', Atom NameTok ''fn''}"
    using tokens unfolding expression_tail_tokens_def by (cases ts; auto)
  have neq: "first \<noteq> ty_sym '';''" "first \<noteq> token_name ''let''" "first \<noteq> token_name ''return''"
    "first \<noteq> token_name ''break''" "first \<noteq> token_name ''continue''" "first \<noteq> token_name ''fn''"
    using head unfolding token_name_def by simp_all
  show ?thesis unfolding ts append_Cons
    by (subst read_rust_block.simps(2); simp only: Let_def list.case neq neq(1)[unfolded ty_sym_def] if_False parsed[unfolded ts append_Cons ty_sym_def]
        Option.bind.simps prod.case simp_thms ty_starts.simps list.distinct ty_same_atom.simps ty_sym_def if_True list.sel rest option.map blk.case)
qed

lemma prepend_printed_projection:
  assumes base: "binary_tree_valid tab e" and ops: "list_all (operation_valid tab) ops"
    and nonempty: "ops \<noteq> []"
    and ready: "projection_receivers tab (binary_ast e) ops"
    and rest: "printed_block_valid tab f"
  shows "printed_block_valid tab (prepend_statement_fragment (SExpr (program_ast tab e ops) True)
    (program_text e ops) (program_tokens tab e ops) (program_steps e ops) f)"
proof -
  let ?form = "printed_expression_tail (program_ast tab e ops)
    (program_text e ops) (program_tokens tab e ops) (program_steps e ops)"
  have body: "printed_block_valid tab ?form"
    by (rule projection_program_tail_valid[OF base ops ready nonempty projection_program_received[OF ready]])
  obtain c cs where head: "binary_text postfix_precedence e = c # cs" "\<not> lx_space c"
    using binary_start[OF base, of postfix_precedence] by blast
  have start: "program_text e ops \<noteq> []" "\<not> lx_space (hd (program_text e ops))"
    using head by (simp_all add: program_text_def)
  have width: "program_steps e ops \<le> length (program_text e ops)"
    using printed_block_fuel[OF body] unfolding printed_expression_tail_def by simp
  have print: "statement_text tab (SExpr (program_ast tab e ops) True) = program_text e ops @ '';''"
    by (simp add: print_projection_program[OF base ops ready nonempty, of 0])
  have shape: "expression_tail_tokens (program_tokens tab e ops)"
    unfolding program_tokens_def by (rule binary_receiver_tail_tokens[OF base])
  have replay: "read_rust_block (Suc n) tab (program_tokens tab e ops @ ty_sym '';'' # after) =
      Some (Body (SExpr (program_ast tab e ops) True # ss) tail)"
    if budget: "4 * weight (program_tokens tab e ops) + 2 \<le> n"
      and after: "read_rust_block n tab after = Some (Body ss tail)"
    for n after ss tail
    by (rule read_expression_statement_at_semicolon[OF read_projection_program_before_semicolon[OF base ops nonempty ready budget] shape after])
  show ?thesis by (rule prepend_statement_fragment_valid[OF print start width scan_program_expression[OF base ops] replay rest])
qed

lemma prepend_printed_binary_call:
  assumes call: "binary_tree_valid tab recv" "list_all (binary_tree_valid tab) args"
    and rest: "printed_block_valid tab f"
  shows "printed_block_valid tab (prepend_statement_fragment
      (SExpr (expr_node (call_node tab (binary_ast recv) (map binary_ast args))) True)
      (binary_call_text recv args) (binary_call_tokens recv args) (binary_call_steps recv args) f)"
proof -
  let ?e = "expr_node (call_node tab (binary_ast recv) (map binary_ast args))"
  let ?text = "binary_call_text recv args"
  let ?ts = "binary_call_tokens recv args"
  let ?steps = "binary_call_steps recv args"
  have tokens: "expression_tail_tokens ?ts"
    unfolding binary_call_tokens_def by (rule binary_receiver_tail_tokens[OF call(1)])
  have width: "?steps \<le> length ?text"
    using binary_argument_steps_bound[OF call(2)] binary_fuel[OF call(1), of postfix_precedence]
    by (simp add: binary_call_steps_def binary_call_text_def)
  obtain c cs where head: "binary_text postfix_precedence recv = c # cs" "\<not> lx_space c"
    using binary_start[OF call(1), of postfix_precedence] by blast
  have start: "?text \<noteq> []" "\<not> lx_space (hd ?text)" using head by (simp_all add: binary_call_text_def)
  have print: "statement_text tab (SExpr ?e True) = ?text @ '';''"
    using binary_call_print[OF call] by simp
  have replay: "read_rust_block (Suc n) tab (?ts @ ty_sym '';'' # after) =
      Some (Body (SExpr ?e True # ss) tail)"
    if fuel: "4 * weight ?ts + 2 \<le> n"
      and after: "read_rust_block n tab after = Some (Body ss tail)" for n after ss tail
  proof -
    have boundary: "stopped_suffix 0 (ty_sym '';'' # after)"
      by (simp add: ty_sym_def assignment_tokens_def read_operator_def operators_code)
    have parsed: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
        (?ts @ ty_sym '';'' # after) = Some (?e,ty_sym '';'' # after)"
      using read_binary_call_before_statement_boundary[OF call(1,2) boundary fuel] .
    show ?thesis by (rule read_expression_statement_at_semicolon[OF parsed tokens after])
  qed
  show ?thesis
    by (rule prepend_statement_fragment_valid[OF print start width binary_call_scans[OF call(1,2)] replay rest])
qed

end

end
