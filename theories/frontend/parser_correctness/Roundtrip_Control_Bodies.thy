theory Roundtrip_Control_Bodies
  imports Roundtrip_Printed_Blocks Roundtrip_Control_Prefix Roundtrip_Printed_Expression_Arguments
begin

context begin

private lemma bare_block_head:
  assumes "starts_block_expression (t # ts)"
  shows "t \<noteq> ty_sym '';''"
    "t \<noteq> token_name ''let''"
    "t \<noteq> token_name ''return''"
    "t \<noteq> token_name ''break''"
    "t \<noteq> token_name ''continue''"
    "t \<noteq> token_name ''fn''"
proof -
  have shape: "(\<exists>s. t = Atom NameTok s \<and> s \<in> set [''if'', ''match'', ''loop'', ''while''])
      \<or> (\<exists>body. t = Group Curly body)"
  proof (cases t)
    case (Atom k word)
    then show ?thesis using assms by (cases k; simp)
  next
    case (Group d xs)
    then show ?thesis using assms by (cases d; simp)
  qed
  from shape show "t \<noteq> ty_sym '';''"
    "t \<noteq> token_name ''let''" "t \<noteq> token_name ''return''"
    "t \<noteq> token_name ''break''" "t \<noteq> token_name ''continue''" "t \<noteq> token_name ''fn''"
    by (auto simp: token_name_def ty_sym_def)
qed

private lemma read_bare_block_statement_expr:
  assumes starter: "starts_block_expression (t # ts)"
    and prefix: "read_prefix n tab True (t # ts) = Some (e,rest)"
    and stop: "\<not> ty_starts (ty_sym ''.'') rest"
  shows "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) (t # ts) = Some (e,rest)"
  by (simp only: read_statement_expr_def starter prefix Option.bind.simps prod.case stop simp_thms if_True)

lemma read_bare_block_tail:
  assumes starter: "starts_block_expression (t # ts)"
    and prefix: "read_prefix n tab True (t # ts) = Some (e,[])"
  shows "read_rust_block (Suc n) tab (t # ts) = Some (Body [] (Some e))"
proof -
  have stop: "\<not> ty_starts (ty_sym ''.'') []" by simp
  show ?thesis by (subst read_rust_block.simps(2); simp only:
      Let_def list.case bare_block_head[OF starter] simp_thms if_False
      read_bare_block_statement_expr[OF starter prefix stop] Option.bind.simps prod.case if_True)
qed

lemma read_bare_block_with_next_statement:
  assumes starter: "starts_block_expression (t # ts)"
    and prefix: "read_prefix n tab True (t # ts) = Some (e,rest)"
    and stop: "\<not> ty_starts (ty_sym ''.'') rest"
    and nonempty: "rest \<noteq> []"
    and block: "block_expression e"
    and tail: "read_rust_block n tab
          (if ty_starts (ty_sym '';'' ) rest then tl rest else rest) = Some (Body ss tail)"
  shows "read_rust_block (Suc n) tab (t # ts) =
         Some (Body (SExpr e (ty_starts (ty_sym '';'' ) rest) # ss) tail)"
proof (cases "ty_starts (ty_sym '';'' ) rest")
  case True
  show ?thesis by (subst read_rust_block.simps(2); simp only:
      Let_def list.case bare_block_head[OF starter] simp_thms if_False nonempty
      read_bare_block_statement_expr[OF starter prefix stop] Option.bind.simps prod.case
      True if_True tail[simplified True if_True] option.map blk.case)
next
  case False
  show ?thesis by (subst read_rust_block.simps(2); simp only:
      Let_def list.case bare_block_head[OF starter] simp_thms if_False nonempty
      read_bare_block_statement_expr[OF starter prefix stop] Option.bind.simps prod.case
      False block if_True tail[simplified False if_False] option.map blk.case)
qed

lemma printed_block_fuel_applies:
  assumes "printed_block_valid tab b" "4 * weight (printed_block_tokens b) + 4 \<le> n"
  shows "read_rust_block n tab (printed_block_tokens b) = Some (printed_block_ast b)"
  using assms unfolding printed_block_valid_def by blast

definition printed_brace_steps where
  "printed_brace_steps b = (if printed_block_content b = [] then 2 else 4 + printed_block_steps b)"

lemma scan_printed_braces:
  assumes valid: "printed_block_valid tab body_form"
  shows "lx_scan (printed_brace_steps body_form + n)
        (braces (printed_block_content body_form) @ rest) a st =
    lx_scan n rest (Group Curly (printed_block_tokens body_form) # a) st"
proof (cases "printed_block_content body_form = []")
  case True
  have empty: "printed_block_steps body_form = 0" "printed_block_tokens body_form = []"
    using valid True unfolding printed_block_valid_def by simp_all
  show ?thesis using True empty
    by (simp add: printed_brace_steps_def braces_def scan_curly_open scan_curly_close del: lx_scan.simps)
next
  case False
  let ?text = "printed_block_content body_form"
  let ?steps = "printed_block_steps body_form"
  let ?tokens = "printed_block_tokens body_form"
  let ?close = "CHR '' '' # CHR ''}'' # rest"
  let ?frame = "(Curly,a) # st"
  obtain c cs where head: "?text = c # cs" and c: "\<not> lx_space c"
    using False valid unfolding printed_block_valid_def by (cases ?text; auto)
  have initial: "lx_scan (Suc (Suc (?steps + Suc (Suc n)))) (CHR ''{'' # CHR '' '' # ?text @ ?close) a st =
      lx_scan (?steps + Suc (Suc n)) (?text @ ?close) [] ?frame"
    by (simp only: scan_curly_open head append_Cons scan_space[OF c])
  have tokens: "scans_as ?steps ?text ?tokens" using valid unfolding printed_block_valid_def by simp
  have scanned: "lx_scan (?steps + Suc (Suc n)) (?text @ ?close) [] ?frame =
      lx_scan (Suc (Suc n)) ?close (rev ?tokens) ?frame"
    using scans[OF tokens space_ending, of "Suc (Suc n)" "CHR ''}'' # rest" "[]" ?frame]
    by (simp only: append_Nil2)
  have right: "\<not> lx_space (CHR ''}'')" by (simp add: lx_space_def)
  have closed: "lx_scan (Suc (Suc n)) ?close (rev ?tokens) ?frame =
      lx_scan n rest (Group Curly ?tokens # a) st"
    by (simp only: scan_space[OF right] scan_curly_close rev_rev_ident)
  have budget: "printed_brace_steps body_form + n = Suc (Suc (?steps + Suc (Suc n)))"
    using False by (simp add: printed_brace_steps_def)
  show ?thesis unfolding budget braces_def if_not_P[OF False]
    by (simp only: append_Cons append_Nil append_assoc trans[OF initial trans[OF scanned closed]])
qed

definition condition_argument_valid where
  "condition_argument_valid tab f =
    (printed_argument_valid tab f \<and> last (argument_tokens f) \<noteq> ty_sym '','')"

lemma condition_argument_tokens:
  assumes v: "condition_argument_valid tab f"
    and fuel: "4 * weight (argument_tokens f) + 2 \<le> n"
  shows "read_expr n tab True 0 (argument_tokens f) = Some (argument_ast f,[])"
    "argument_tokens f \<noteq> []" "last (argument_tokens f) \<noteq> ty_sym '',''"
proof -
  have parses: "parses_operand tab 0 (argument_tokens f) (argument_ast f)"
    using v by (simp add: condition_argument_valid_def printed_argument_valid_def)
  have e: "operator_boundary 0 []" by simp
  show "read_expr n tab True 0 (argument_tokens f) = Some (argument_ast f,[])"
    using parses[unfolded parses_operand_def, rule_format, OF fuel e] by simp
  show "argument_tokens f \<noteq> []" "last (argument_tokens f) \<noteq> ty_sym '',''"
    using v by (simp_all add: condition_argument_valid_def printed_argument_valid_def)
qed

lemma condition_argument_print:
  assumes "condition_argument_valid tab f"
  shows "expression_text tab 0 (argument_ast f) = argument_text f"
  using assms by (simp add: condition_argument_valid_def printed_argument_valid_def)

lemma condition_argument_lexes:
  assumes "condition_argument_valid tab f"
  shows "scans_as (argument_steps f) (argument_text f) (argument_tokens f)"
  using assms by (simp add: condition_argument_valid_def printed_argument_valid_def)

lemma condition_argument_width:
  assumes "condition_argument_valid tab f"
  shows "argument_steps f \<le> length (argument_text f)"
  using assms by (simp add: condition_argument_valid_def printed_argument_valid_def)

definition printed_while_tokens where
  "printed_while_tokens guard body_form =
   [token_name ''while'', Group Round (argument_tokens guard), Group Curly (printed_block_tokens body_form)]"

definition printed_while_ast where
  "printed_while_ast guard body_form = expr_node (EWhile (argument_ast guard) (printed_block_ast body_form))"

lemma read_printed_while:
  assumes cond: "condition_argument_valid tab guard" and body: "printed_block_valid tab body_form"
    and budget: "4 * weight (printed_while_tokens guard body_form) + 1 \<le> fuel"
  shows "read_prefix fuel tab records (printed_while_tokens guard body_form @ rest) =
     Some (printed_while_ast guard body_form,rest)"
proof -
  let ?c = "argument_tokens guard"
  let ?block = "printed_block_tokens body_form"
  have tokens: "weight (printed_while_tokens guard body_form) = 3 + weight ?c + weight ?block"
    by (simp add: printed_while_tokens_def token_name_def weight_def)
  have bound: "3 \<le> fuel" using budget unfolding tokens by arith
  obtain n where n: "fuel = 3 + n" using bound by (auto simp: le_iff_add)
  have fuel: "fuel = Suc (Suc (Suc n))" unfolding n by simp
  have enough: "4 * weight ?c + 2 \<le> n" and total: "4 * weight ?block + 4 \<le> Suc (Suc n)"
    using budget unfolding tokens fuel by arith+
  have check: "read_expr (Suc (Suc n)) tab False 0 (Group Round ?c # Group Curly ?block # rest) =
      Some (argument_ast guard,Group Curly ?block # rest)"
    by (rule read_grouped_condition[OF condition_argument_tokens[OF cond enough]])
  have run: "read_rust_block (Suc (Suc n)) tab ?block = Some (printed_block_ast body_form)"
    by (rule printed_block_fuel_applies[OF body total])
  show ?thesis unfolding fuel printed_while_tokens_def printed_while_ast_def append_Cons append_Nil
    by (rule read_while_prefix[OF check run])
qed

definition printed_while_text where
  "printed_while_text guard body_form =
    ''while '' @ parens (argument_text guard) @ '' '' @ braces (printed_block_content body_form)"

lemma print_printed_while:
  assumes "condition_argument_valid tab guard" "printed_block_valid tab body_form"
  shows "expression_text tab p (printed_while_ast guard body_form) =
      parenthesize p 0 (printed_while_text guard body_form)"
  by (simp only: printed_while_ast_def printed_while_text_def expr_node_def expression_text.simps
          expression_kind_text.simps condition_argument_print[OF assms(1)] print_printed_block[OF assms(2)])


definition printed_while_steps where
  "printed_while_steps guard body_form =
    argument_steps guard + printed_brace_steps body_form + 5"

lemma scan_printed_while:
  assumes cond: "condition_argument_valid tab guard" and body: "printed_block_valid tab body_form"
  shows "lx_scan (printed_while_steps guard body_form + n)
      (printed_while_text guard body_form @ rest) a st =
    lx_scan n rest (rev (printed_while_tokens guard body_form) @ a) st"
proof -
  let ?guard = "parens (argument_text guard)"
  let ?body = "braces (printed_block_content body_form)"
  let ?g = "argument_steps guard"
  let ?b = "printed_brace_steps body_form"
  let ?groups = "Group Round (argument_tokens guard) # token_name ''while'' # a"
  let ?fuel = "Suc (?b + n)"
  have word: "printed_identifier ''while''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)

  have heading: "lx_scan (Suc (Suc (?g + 2 + ?fuel))) (''while'' @ CHR '' '' # ?guard @ CHR '' '' # ?body @ rest) a st =
     lx_scan (Suc (?g + 2 + ?fuel)) (CHR '' '' # ?guard @ CHR '' '' # ?body @ rest) (token_name ''while'' # a) st"
    unfolding token_name_def
    by (rule scan_printed_identifier_at_separator[OF word]; simp only: simp_thms)

  have enters: "\<not> lx_space (CHR ''('')" by (simp add: lx_space_def)
  have gap: "lx_scan (Suc (?g + 2 + ?fuel)) (CHR '' '' # ?guard @ CHR '' '' # ?body @ rest) (token_name ''while'' # a) st =
      lx_scan (?g + 2 + ?fuel) (?guard @ CHR '' '' # ?body @ rest) (token_name ''while'' # a) st"
    unfolding parens_def enclosure_def by (simp only: append_Cons append_Nil scan_space[OF enters])

  have guard: "lx_scan (?g + 2 + ?fuel) (?guard @ CHR '' '' # ?body @ rest) (token_name ''while'' # a) st =
      lx_scan ?fuel (CHR '' '' # ?body @ rest) ?groups st"
    using scans[OF scans_as_round[OF condition_argument_lexes[OF cond]] space_ending,
          of ?fuel "?body @ rest" "token_name ''while'' # a" st]
    by (simp only: parens_def enclosure_def append_Cons append_Nil rev.simps)

  obtain tail_text where brace: "?body = CHR ''{'' # tail_text"
    by (cases "printed_block_content body_form = []"; auto simp: braces_def)
  have opens: "\<not> lx_space (CHR ''{'')" by (simp add: lx_space_def)

  have block: "lx_scan ?fuel (CHR '' '' # ?body @ rest) ?groups st =
      lx_scan n rest (Group Curly (printed_block_tokens body_form) # ?groups) st"
    using scan_printed_braces[OF body, of n rest ?groups st] unfolding brace
    by (simp only: append_Cons scan_space[OF opens])

  have fuel: "printed_while_steps guard body_form + n = Suc (Suc (?g + 2 + ?fuel))"
    unfolding printed_while_steps_def by arith

  show ?thesis unfolding fuel printed_while_text_def printed_while_tokens_def
    using trans[OF heading trans[OF gap trans[OF guard block]]]
    by (simp only: append_assoc append_Cons append_Nil rev.simps)
qed

end

end
