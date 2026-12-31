theory Roundtrip_Assertion_Statements
  imports Roundtrip_Control_Statements Roundtrip_Macro_Items
begin

context begin

definition assertion_form where
  "assertion_form tab m = (macro_shape m \<and>
    (\<exists>s args i. m = MacroInvocation s args \<and> (s = ''assert'' \<or> s = ''assert_eq'') \<and> symbol tab s = Some i))"

lemma read_assertion_statement:
  assumes form: "assertion_form tab m" and room: "0 < n"
    and body: "read_rust_block n tab rest = Some (Body ss tail)"
  shows "read_rust_block (Suc n) tab (macro_tokens m @ rest) = Some (Body (SMacro m # ss) tail)"
proof -
  obtain s args i where m: "m = MacroInvocation s args" and tag: "s = ''assert'' \<or> s = ''assert_eq''"
    and lookup: "symbol tab s = Some i" and shape: "macro_shape m"
    using form unfolding assertion_form_def by blast
  let ?after = "ty_sym ''!'' # Group Round args # ty_sym '';'' # rest"
  let ?toks = "Atom NameTok s # ?after"
  let ?e = "expr_node (EVar (Raw i))"
  obtain k where n: "n = Suc k" using room by (cases n; auto)
  have decl: "ty_ident s" using shape unfolding m
    by (simp add: macro_name_ok_def decl_name_def)
  have path: "read_path tab ?toks = Some ([i], ?after)" using decl lookup by (simp add: ty_sym_def)
  have pre: "read_prefix n tab True ?toks = Some (?e,?after)"
    unfolding n
    apply (subst read_prefix.simps(2))
    apply (simp only: Let_def list.case lexeme.case lex_kind.case path Option.bind.simps prod.case)
    using tag path lookup decl
    by (auto simp: read_lit_def generic_args_def ty_sym_def make_path_expr_def del: read_prefix.simps)
  have op: "read_operator ''!'' = None" by (simp add: read_operator_def operators_code)
  have post: "read_suffix n tab True 0 ?e ?after = Some (?e,?after)"
    unfolding n by (subst read_suffix.simps(2); simp add: ty_sym_def Let_def op del: read_suffix.simps)
  have exact: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ?toks = Some (?e,?after)"
    using tag by (auto simp: read_statement_expr_def pre post del: read_prefix.simps read_suffix.simps read_path.simps)
  have fmt: "read_assertion ?toks = Some (m, rest)"
    using tag shape by (auto simp: read_assertion_def read_macro_def m)
  have extra: "assertion_block (read_rust_block n tab) ?toks = Some (Body (SMacro m # ss) tail)"
    unfolding assertion_block_def by (simp only: fmt body Option.bind.simps prod.case option.map blk.case)
  have front: "Atom NameTok s \<noteq> token_name ''let''" "Atom NameTok s \<noteq> token_name ''return''"
    "Atom NameTok s \<noteq> token_name ''break''" "Atom NameTok s \<noteq> token_name ''continue''"
    "Atom NameTok s \<noteq> token_name ''fn''" "Atom NameTok s \<noteq> ty_sym '';''"
    using tag by (auto simp: token_name_def ty_sym_def)
  have sep: "\<not> ty_starts (ty_sym '';'') ?after" by (simp add: ty_sym_def)
  have not_block: "\<not> block_expression ?e" by (simp add: expr_node_def)
  have tokens: "macro_tokens m @ rest = ?toks" by (simp add: m)
  show ?thesis unfolding tokens
    by (subst read_rust_block.simps(2); simp only: front sep not_block extra exact Let_def list.case
          prod.case Option.bind.simps if_False simp_thms list.distinct)
qed

definition prepend_assertion where
  "prepend_assertion m after =
    \<lparr>printed_block_ast = join_block_statement (SMacro m) (printed_block_ast after),
     printed_block_content = macro_item_text m @ (if printed_block_content after = [] then [] else CHR '' '' # printed_block_content after),
     printed_block_tokens = macro_tokens m @ printed_block_tokens after,
     printed_block_steps = macro_item_steps m + printed_block_steps after + (if printed_block_content after = [] then 0 else 1)\<rparr>"

lemma prepend_assertion_valid:
  assumes good: "assertion_form tab m" and remaining: "printed_block_valid tab after"
  shows "printed_block_valid tab (prepend_assertion m after)"
proof -
  have shape: "macro_shape m" using good unfolding assertion_form_def by blast
  let ?text = "macro_item_text m"
  let ?tokens = "macro_tokens m"
  let ?steps = "macro_item_steps m"
  let ?after = "printed_block_content after"
  let ?after_tokens = "printed_block_tokens after"
  let ?after_steps = "printed_block_steps after"
  let ?print = "?text @ (if ?after = [] then [] else CHR '' '' # ?after)"
  let ?fuel = "?steps + ?after_steps + (if ?after = [] then 0 else 1)"
  obtain ss tail where after: "printed_block_ast after = Body ss tail" by (cases "printed_block_ast after"; auto)
  let ?ast = "Body (SMacro m # ss) tail"
  let ?rest_texts = "map (statement_text tab) ss @ case_option [] (\<lambda>x. [expression_text tab 0 x]) tail"
  have wrapped: "braces (text_join '' '' ?rest_texts) = braces ?after"
    using print_printed_block[OF remaining] unfolding after by (cases tail; simp)
  have rest_text: "text_join '' '' ?rest_texts = ?after"
    using wrapped unfolding braces_def by (cases "text_join '' '' ?rest_texts = []"; cases "?after = []"; simp)
  have empty: "(?rest_texts = []) = (?after = [])"
    using printed_block_empty[OF remaining] unfolding after by (cases ss; cases tail; simp)
  have printing: "block_text tab ?ast = braces ?print"
    using empty rest_text by (cases tail; simp)
  have rest_start: "?after = [] \<or> (\<exists>c cs. ?after = c # cs \<and> \<not> lx_space c)"
    using remaining by (cases ?after; auto simp: printed_block_valid_def)
  have rest_scan: "scans_as ?after_steps ?after ?after_tokens" using remaining by (simp add: printed_block_valid_def)
  have lexes: "scans_as ?fuel ?print (?tokens @ ?after_tokens)"
    by (rule scan_after_closed_block[OF scan_macro_item[OF shape] rest_scan rest_start])
  have bound: "?steps \<le> length ?text" by (rule macro_item_fuel[OF shape])
  have fuel: "?fuel \<le> length ?print" using bound printed_block_fuel[OF remaining] by (cases "?after = []"; simp)
  obtain c cs where start: "?text = c # cs" "\<not> lx_space c"
    using macro_starts[of m] shape by auto
  have not_empty: "?print \<noteq> []" and first: "\<not> lx_space (hd ?print)" by (simp_all add: start)
  have parsed: "read_rust_block n tab (?tokens @ ?after_tokens) = Some ?ast"
    if limit: "4 * weight (?tokens @ ?after_tokens) + 4 \<le> n" for n
  proof -
    obtain k where n: "n = Suc k" using limit by (cases n; auto)
    have positive: "0 < weight ?tokens" by (cases m; simp)
    have enough: "4 * weight ?after_tokens + 4 \<le> k" "0 < k"
      using limit positive unfolding n weight_append by arith+
    have rest: "read_rust_block k tab ?after_tokens = Some (Body ss tail)"
      using remaining enough(1) unfolding printed_block_valid_def after by blast
    show ?thesis unfolding n by (rule read_assertion_statement[OF good enough(2) rest])
  qed
  let ?f = "prepend_assertion m after"
  have f: "printed_block_ast ?f = ?ast" "printed_block_content ?f = ?print"
    "printed_block_tokens ?f = ?tokens @ ?after_tokens" "printed_block_steps ?f = ?fuel"
    unfolding prepend_assertion_def by (simp_all add: after join_block_statement_def)
  show ?thesis unfolding printed_block_valid_def f if_not_P[OF not_empty]
    using printing parsed lexes fuel first by blast
qed

lemma read_assertion_origin:
  assumes read: "read_assertion ts = Some (m,rest)"
    and source: "list_all (source_token_valid tab) ts"
  shows "assertion_form tab m \<and> ts = macro_tokens m @ rest \<and>
         printed_token_names_known tab (macro_tokens m) \<and> list_all (source_token_valid tab) rest"
proof -
  obtain s more where ts: "ts = Atom NameTok s # more"
    and name: "s = ''assert'' \<or> s = ''assert_eq''" and call: "read_macro s more = Some (m,rest)"
    using read unfolding read_assertion_def by (auto split: list.splits lexeme.splits lex_kind.splits if_splits)
  have non: "s \<noteq> ''macro_rules''" using name by auto
  obtain args where args: "m = MacroInvocation s args" "macro_shape m"
    "more = ty_sym ''!'' # Group Round args # ty_sym '';'' # rest"
    using call unfolding read_macro_def
    by (auto simp: non Option.bind_eq_Some_conv split: list.splits lexeme.splits delim.splits if_splits)
  obtain i where "symbol tab s = Some i" using source name unfolding ts
    by (auto simp: source_token_valid_def)
  then have form: "assertion_form tab m" using args(1,2) name unfolding assertion_form_def by blast
  have eq: "ts = macro_tokens m @ rest" unfolding ts args by simp
  show ?thesis using eq form source_prefix_names_known[OF source eq] source[unfolded eq] by (simp add: list_all_append)
qed

end
end
