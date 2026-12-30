theory Roundtrip_Control_Statements
  imports Roundtrip_Control_Expressions
begin

context begin

private lemma normal_lexeme_start:
  "ty_same_atom (ty_sym p) tok \<Longrightarrow> tok = ty_sym p"
  by (cases tok; simp add: ty_sym_def)

private lemma no_dot_for_prefix:
  "read_prefix n tab records (ty_sym ''.'' # ts) = None"
  by (cases n; simp add: ty_sym_def read_lit_def Let_def)

lemma no_dot_for_block:
  assumes "read_rust_block n tab tokens = Some b"
  shows "\<not> ty_starts (ty_sym ''.'') tokens"
proof
  assume start: "ty_starts (ty_sym ''.'') tokens"
  then obtain ts where tokens: "tokens = ty_sym ''.'' # ts"
    by (cases tokens; auto dest: normal_lexeme_start)
  obtain k where n: "n = Suc k" using assms unfolding tokens by (cases n; auto)
  show False
    using assms unfolding n tokens
    by (subst (asm) read_rust_block.simps(2);
        simp add: Let_def read_statement_expr_def no_dot_for_prefix[unfolded ty_sym_def] token_name_def ty_sym_def)
qed

lemma no_dot_for_printed_block:
  "printed_block_valid tab form \<Longrightarrow> \<not> ty_starts (ty_sym ''.'') (printed_block_tokens form)"
  using printed_block_fuel_applies[of tab form "4 * weight (printed_block_tokens form) + 4"]
  by (auto dest: no_dot_for_block)

lemma binary_statement_not_semicolon:
  assumes "statement_valid tab form"
  shows "\<not> ty_starts (ty_sym '';'') (statement_head_tokens form @ rest)"
  using assms
proof (cases form)
  case (ExprStatement e)
  have valid: "binary_tree_valid tab e" using assms unfolding ExprStatement by simp
  show ?thesis unfolding ExprStatement statement_head_tokens.simps binary_tokens_head[of 0 e]
    using binary_first_token(2)[OF valid, of 0] by (auto dest: normal_lexeme_start)
qed (simp_all add: let_form_tokens_def token_name_def ty_sym_def)

lemma binary_block_not_semicolon:
  assumes valid: "binary_block_valid tab ss tail"
  shows "\<not> ty_starts (ty_sym '';'') (binary_block_tokens ss tail)"
proof (cases ss)
  case (Cons s remaining)
  have head: "statement_valid tab s" using valid unfolding Cons binary_block_valid_def by simp
  show ?thesis unfolding Cons binary_block_tokens_simps by (rule binary_statement_not_semicolon[OF head])
next
  case Nil
  show ?thesis
  proof (cases tail)
    case None
    show ?thesis unfolding Nil None by simp
  next
    case (Some e)
    have expr: "statement_valid tab (ExprStatement e)" using valid unfolding Nil Some binary_block_valid_def by simp
    show ?thesis unfolding Nil Some binary_block_tokens_simps
      using binary_statement_not_semicolon[OF expr, of "[]"] by simp
  qed
qed

lemma scan_after_closed_block:
  assumes first: "\<And>fuel after a st.
      lx_scan (k + fuel) (body @ after) a st = lx_scan fuel after (rev bs @ a) st"
    and tail: "scans_as m tail ts"
    and tail_start: "tail = [] \<or> (\<exists>c cs. tail = c # cs \<and> \<not> lx_space c)"
  shows "scans_as (k + m + (if tail = [] then 0 else 1))
   (body @ (if tail = [] then [] else CHR '' '' # tail)) (bs @ ts)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n c s a st
  assume ending: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  let ?layout = "if tail = [] then [] else [CHR '' '']"
  let ?after = "?layout @ tail @ c # s"
  let ?fuel = "m + (if tail = [] then 0 else 1) + n"
  have first_scan: "lx_scan (k + ?fuel) (body @ ?after) a st = lx_scan ?fuel ?after (rev bs @ a) st"
    by (rule first)
  have skip: "lx_scan ?fuel ?after (rev bs @ a) st =
      lx_scan (m + n) (tail @ c # s) (rev bs @ a) st"
  proof (cases "tail = []")
    case True
    then show ?thesis by (simp del: lx_scan.simps)
  next
    case False
    then obtain x xs where t: "tail = x # xs" and x: "\<not> lx_space x" using tail_start by blast
    show ?thesis using False scan_space[OF x, of "m + n" "xs @ c # s" "rev bs @ a" st]
      by (simp add: t add.assoc del: lx_scan.simps)
  qed
  have rest: "lx_scan (m + n) (tail @ c # s) (rev bs @ a) st =
      lx_scan n (c # s) (rev ts @ rev bs @ a) st"
    by (rule scans[OF tail ending])
  show "lx_scan (k + m + (if tail = [] then 0 else 1) + n)
      ((body @ (if tail = [] then [] else CHR '' '' # tail)) @ c # s) a st =
     lx_scan n (c # s) (rev (bs @ ts) @ a) st"
    using trans[OF first_scan trans[OF skip rest]]
    by (cases "tail = []"; simp only: append_assoc append_Cons append_Nil append_Nil2
        if_True if_False rev_append add.assoc)
qed

private lemma else_not_identifier: "\<not> ty_ident ''else''"
  by (simp add: ty_ident_def)

private lemma else_not_path: "read_path tab (token_name ''else'' # rest) = None"
proof -
  have "path_segments tab (Atom NameTok ''else'' # rest) = None"
  proof (cases rest)
    case Nil
    then show ?thesis using else_not_identifier by simp
  next
    case (Cons first tail)
    show ?thesis
    proof (cases tail)
      case Nil
      show ?thesis using else_not_identifier unfolding Cons Nil
        by (cases first; simp split: lex_kind.splits)
    next
      case (Cons second remaining)
      have tokens: "rest = first # second # remaining" using \<open>rest = first # tail\<close> Cons by simp
      show ?thesis
      proof (cases first)
        case (Atom k word)
        show ?thesis
        proof (cases k)
          case PunctTok
          note first = Atom
          show ?thesis
          proof (cases second)
            case (Atom kind2 word2)
            show ?thesis unfolding tokens first PunctTok Atom using else_not_identifier
              by (cases kind2; simp)
          qed (simp add: tokens first PunctTok else_not_identifier)
        qed (simp_all add: tokens Atom else_not_identifier)
      qed (simp add: tokens else_not_identifier)
    qed
  qed
  then show ?thesis by (simp only: token_name_def read_path.simps)
qed

private lemma else_not_expression:
  "read_prefix n tab records (token_name ''else'' # rest) = None"
proof (cases n)
  case 0
  then show ?thesis by simp
next
  case (Suc n)
  show ?thesis unfolding Suc token_name_def
    by (subst read_prefix.simps(2); simp add: Let_def read_lit_def else_not_path[simplified token_name_def read_path.simps]
         del: read_prefix.simps)
qed

lemma read_block_has_no_leading_else:
  assumes read: "read_rust_block n tab tokens = Some b"
  shows "\<not> ty_starts (token_name ''else'') tokens"
proof
  assume start: "ty_starts (token_name ''else'') tokens"
  have exact: "ty_same_atom (token_name ''else'') t \<Longrightarrow> t = token_name ''else''" for t
    by (cases t; simp add: token_name_def)
  obtain rest where tokens: "tokens = token_name ''else'' # rest" using start
    by (cases tokens; auto dest: exact)
  obtain fuel where n: "n = Suc fuel" using read unfolding tokens by (cases n; auto)
  show False using read unfolding n tokens
    by (subst (asm) read_rust_block.simps(2); simp add: Let_def read_statement_expr_def
         else_not_expression[unfolded token_name_def] token_name_def ty_sym_def del: read_rust_block.simps)
qed

lemma printed_block_has_no_leading_else:
  assumes "printed_block_valid tab form"
  shows "\<not> ty_starts (token_name ''else'') (printed_block_tokens form)"
  apply (rule read_block_has_no_leading_else)
  by (rule printed_block_fuel_applies[OF assms le_refl])


definition prepend_printed_control where
  "prepend_printed_control semi expression rest =
    \<lparr>printed_block_ast = join_block_statement (SExpr (printed_control_ast expression) semi) (printed_block_ast rest),
     printed_block_content = printed_control_text expression @ (if semi then '';'' else []) @
       (if printed_block_content rest = [] then [] else CHR '' '' # printed_block_content rest),
     printed_block_tokens = printed_control_tokens expression @ (if semi then [ty_sym '';''] else []) @ printed_block_tokens rest,
     printed_block_steps = printed_control_steps expression + (if semi then 1 else 0) +
       printed_block_steps rest + (if printed_block_content rest = [] then 0 else 1)\<rparr>"

lemma prepend_printed_control_valid:
  assumes head: "printed_control_valid tab expression"
    and rest: "printed_block_valid tab rest"
    and no_semi: "\<not> semi \<Longrightarrow> \<not> ty_starts (ty_sym '';'') (printed_block_tokens rest)"
    and not_last: "\<not> semi \<Longrightarrow> printed_block_ast rest \<noteq> Body [] None"
  shows "printed_block_valid tab (prepend_printed_control semi expression rest)"
proof -
  obtain ss tail where ast: "printed_block_ast rest = Body ss tail"
    by (cases "printed_block_ast rest"; auto)
  let ?wtext = "printed_control_text expression"
  let ?wtoks = "printed_control_tokens expression"
  let ?wsteps = "printed_control_steps expression"
  let ?text = "printed_block_content rest"
  let ?toks = "printed_block_tokens rest"
  let ?steps = "printed_block_steps rest"
  let ?gap = "if ?text = [] then [] else CHR '' '' # ?text"
  let ?end_text = "if semi then '';'' else []"
  let ?end_toks = "if semi then [ty_sym '';''] else []"
  let ?all_text = "?wtext @ ?end_text @ ?gap"
  let ?all_toks = "?wtoks @ ?end_toks @ ?toks"
  let ?all_steps = "?wsteps + (if semi then 1 else 0) + ?steps + (if ?text = [] then 0 else 1)"
  let ?e = "printed_control_ast expression"
  let ?ast = "Body (SExpr ?e semi # ss) tail"
  have start_rest: "?text = [] \<or> (\<exists>c cs. ?text = c # cs \<and> \<not> lx_space c)"
    using rest unfolding printed_block_valid_def by (cases ?text; auto)
  have head_start: "?wtext \<noteq> []" "\<not> lx_space (hd ?wtext)"
    using head unfolding printed_control_valid_def by simp_all
  have start: "\<not> lx_space (hd ?all_text)" and nonempty: "?all_text \<noteq> []"
    using head_start by (cases ?wtext; simp_all)+
  have scans_rest: "scans_as ?steps ?text ?toks" using rest unfolding printed_block_valid_def by simp
  have head_scan: "lx_scan (?wsteps + k) (?wtext @ following) a st =
      lx_scan k following (rev ?wtoks @ a) st" for k following a st
    using head unfolding printed_control_valid_def by blast
  have scans_loop: "scans_as ?wsteps ?wtext ?wtoks"
    unfolding scans_as_def by (simp only: head_scan refl simp_thms)
  have lex: "scans_as ?all_steps ?all_text ?all_toks"
    using scans_as_statement[OF scans_loop scans_rest start_rest]
      scan_after_closed_block[OF head_scan scans_rest start_rest]
    by (cases semi; simp)
  have loop_steps: "?wsteps \<le> length ?wtext" using head unfolding printed_control_valid_def by simp
  have bound: "?all_steps \<le> length ?all_text"
    using loop_steps printed_block_fuel[OF rest] by (cases semi; cases "?text = []"; simp; arith)
  let ?rest_texts = "map (statement_text tab) ss @ case_option [] (\<lambda>x. [expression_text tab 0 x]) tail"
  have wrapped: "braces (text_join '' '' ?rest_texts) = braces ?text"
    using print_printed_block[OF rest] unfolding ast by (cases tail; simp)
  have rest_text: "text_join '' '' ?rest_texts = ?text"
    using wrapped unfolding braces_def by (cases "text_join '' '' ?rest_texts = []"; cases "?text = []"; simp)
  have emptiness: "(?rest_texts = []) = (?text = [])"
    using printed_block_empty[OF rest] unfolding ast by (cases ss; cases tail; simp)
  have printed_head: "expression_text tab 0 ?e = ?wtext"
    using head unfolding printed_control_valid_def parenthesize_def by simp
  have printed: "block_text tab ?ast = braces ?all_text"
    unfolding block_text.simps list.map append_Cons
    using rest_text emptiness printed_head
    by (cases semi; cases tail; auto simp: parenthesize_def split: list.splits)
  have parser: "read_rust_block n tab ?all_toks = Some ?ast"
    if enough: "4 * weight ?all_toks + 4 \<le> n" for n
  proof -
    obtain k where n: "n = Suc k" using enough by (cases n; auto)
    let ?after = "?end_toks @ ?toks"
    have nonempty: "?wtoks \<noteq> []" using head unfolding printed_control_valid_def by simp
    obtain t ts where tokens: "?wtoks = t # ts" using nonempty by (cases ?wtoks; auto)
    have positive: "0 < weight ?wtoks" unfolding tokens by (cases t; simp)
    have weights: "weight ?all_toks = weight ?wtoks + weight ?end_toks + weight ?toks"
      by (simp only: weight_append add.assoc)
    have main: "4 * (weight ?wtoks + weight ?end_toks + weight ?toks) + 4 \<le> Suc k"
      using enough unfolding n weights .
    have guard_budget: "4 * weight ?wtoks + 1 \<le> k" using main by (simp only: add_mult_distrib2; arith)
    have rest_budget: "4 * weight ?toks + 4 \<le> k"
      using main positive by (simp only: add_mult_distrib2; arith)
    have lookahead: "ty_starts (ty_sym '';'') ?after = semi"
      using no_semi by (cases semi; simp add: ty_sym_def)
    have stop: "\<not> ty_starts (ty_sym ''.'') ?after"
      using no_dot_for_printed_block[OF rest] by (cases semi; simp add: ty_sym_def)
    have nonempty: "?after \<noteq> []"
    proof (cases semi)
      case True
      then show ?thesis by simp
    next
      case False
      have "read_rust_block k tab ?toks = Some (printed_block_ast rest)"
        by (rule printed_block_fuel_applies[OF rest rest_budget])
      then show ?thesis using False not_last[OF False]
        by (cases k; auto)
    qed
    have after: "(if ty_starts (ty_sym '';'') ?after then tl ?after else ?after) = ?toks"
      unfolding lookahead by (cases semi; simp)
    have read: "read_rust_block k tab (if ty_starts (ty_sym '';'') ?after then tl ?after else ?after) =
        Some (Body ss tail)"
      unfolding after ast[THEN sym] by (rule printed_block_fuel_applies[OF rest rest_budget])
    have no_else: "\<not> ty_starts (token_name ''else'') ?after"
      using printed_block_has_no_leading_else[OF rest] by (cases semi; simp add: token_name_def ty_sym_def)
    have prefix: "read_prefix k tab True (?wtoks @ ?after) = Some (?e,?after)"
      using head guard_budget no_else unfolding printed_control_valid_def by blast
    have start: "starts_block_expression (?wtoks @ ?after)"
      using head unfolding printed_control_valid_def by blast
    have block: "block_expression ?e" using head unfolding printed_control_valid_def by simp
    show ?thesis
      unfolding n append_assoc tokens append_Cons
      using read_bare_block_with_next_statement[OF
          start[unfolded tokens append_Cons] prefix[unfolded tokens append_Cons] stop nonempty block read]
      unfolding lookahead by simp
  qed
  let ?form = "prepend_printed_control semi expression rest"
  have form_parts: "printed_block_ast ?form = ?ast" "printed_block_content ?form = ?all_text"
    "printed_block_tokens ?form = ?all_toks" "printed_block_steps ?form = ?all_steps"
    unfolding prepend_printed_control_def using ast by (simp_all add: join_block_statement_def)
  show ?thesis unfolding printed_block_valid_def form_parts if_not_P[OF nonempty]
    using start bound lex printed parser by blast
qed


definition block_with_control_tail where
  "block_with_control_tail expression =
    \<lparr>printed_block_ast = Body [] (Some (printed_control_ast expression)),
      printed_block_content = printed_control_text expression,
      printed_block_tokens = printed_control_tokens expression,
      printed_block_steps = printed_control_steps expression\<rparr>"

lemma block_with_control_tail_valid:
  assumes head: "printed_control_valid tab expression"
  shows "printed_block_valid tab (block_with_control_tail expression)"
proof -
  let ?e = "printed_control_ast expression"
  let ?text = "printed_control_text expression"
  let ?tokens = "printed_control_tokens expression"
  let ?steps = "printed_control_steps expression"
  have printed: "block_text tab (Body [] (Some ?e)) = braces ?text"
    using head unfolding printed_control_valid_def parenthesize_def by simp
  have read: "read_rust_block fuel tab ?tokens = Some (Body [] (Some ?e))"
    if budget: "4 * weight ?tokens + 4 \<le> fuel" for fuel
  proof -
    obtain n where fuel: "fuel = Suc n" using budget by (cases fuel; auto)
    have bound: "4 * weight ?tokens + 1 \<le> n" using budget unfolding fuel by arith
    have no_else: "\<not> ty_starts (token_name ''else'') []" by simp
    have prefix: "read_prefix n tab True (?tokens @ []) = Some (?e,[])"
      using head bound no_else unfolding printed_control_valid_def by blast
    have starter: "starts_block_expression (?tokens @ [])"
      using head unfolding printed_control_valid_def by blast
    have nonempty: "?tokens \<noteq> []" using head unfolding printed_control_valid_def by simp
    obtain t ts where tokens: "?tokens = t # ts" using nonempty by (cases ?tokens; auto)
    from starter prefix show ?thesis unfolding fuel tokens append_Nil2
      by (rule read_bare_block_tail)
  qed
  have lex: "scans_as ?steps ?text ?tokens"
    using head unfolding printed_control_valid_def scans_as_def by blast
  have size: "?steps \<le> length ?text" and start: "\<not> lx_space (hd ?text)" and nonempty: "?text \<noteq> []"
    using head unfolding printed_control_valid_def by simp_all
  let ?form = "block_with_control_tail expression"
  have form_parts: "printed_block_ast ?form = Body [] (Some ?e)" "printed_block_content ?form = ?text"
    "printed_block_tokens ?form = ?tokens" "printed_block_steps ?form = ?steps"
    unfolding block_with_control_tail_def by simp_all
  show ?thesis unfolding printed_block_valid_def form_parts if_not_P[OF nonempty]
    using read printed lex size start by blast
qed

private lemma block_parser_empty:
  assumes read: "read_rust_block n tab tokens = Some (Body [] None)"
  shows "tokens = [] \<or> ty_starts (ty_sym '';'') tokens"
proof (cases tokens)
  case Nil
  then show ?thesis by simp
next
  case (Cons t ts)
  show ?thesis
  proof (cases "t = ty_sym '';''")
    case True
    then show ?thesis unfolding Cons by (simp add: ty_sym_def)
  next
    case False
    have prepended_not_empty: "(case b of Body ss tail \<Rightarrow> Body (s # ss) tail) \<noteq> Body [] None"
      for b s by (cases b; simp)
    with read False show ?thesis unfolding Cons
      by (cases n; auto simp: Let_def Option.bind_eq_Some_conv map_option_eq_Some
          split: if_splits prod.splits; metis surj_pair)
  qed
qed

lemma source_block_statement_parts:
  assumes read: "read_rust_block (Suc n) tab tokens = Some (Body (SExpr e semi # ss) tail)"
    and starts: "\<not> ty_starts (ty_sym '';'') tokens"
    and block: "block_expression e"
  obtains rest after where
    "read_prefix n tab True tokens = Some (e,after)"
    "after = (if semi then ty_sym '';'' # rest else rest)"
    "read_rust_block n tab rest = Some (Body ss tail)"
    "\<not> semi \<Longrightarrow> Body ss tail \<noteq> Body [] None"
proof -
  obtain t ts where ts: "tokens = t # ts" using read by (cases tokens; auto)
  have no_semi: "t \<noteq> ty_sym '';''" using starts unfolding ts ty_sym_def by auto
  have not_is_expr:
    "(case b of Body earlier result \<Rightarrow> Body (s # earlier) result) \<noteq> Body (SExpr e semi # ss) tail"
    if "s \<noteq> SExpr e semi" for b s using that by (cases b; simp)
  have dispatch: "t \<notin> set (map token_name [''let'', ''return'', ''break'', ''continue'', ''fn''])"
    using read no_semi unfolding ts
    by (subst (asm) read_rust_block.simps(2); auto simp: Let_def Option.bind_eq_Some_conv
        map_option_eq_Some not_is_expr split: if_splits prod.splits del: read_rust_block.simps; metis surj_pair)
  have explicit:
    "(read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) tokens \<bind> (\<lambda>(exp,more).
      if more = [] then Some (Body [] (Some exp))
      else if ty_starts (ty_sym '';'') more then
        map_option (\<lambda>b. case b of Body earlier result \<Rightarrow> Body (SExpr exp True # earlier) result)
          (read_rust_block n tab (tl more))
      else if block_expression exp then
        map_option (\<lambda>b. case b of Body earlier result \<Rightarrow> Body (SExpr exp False # earlier) result)
          (read_rust_block n tab more)
      else assertion_block (read_rust_block n tab) tokens)) = Some (Body (SExpr e semi # ss) tail)"
    using read no_semi dispatch unfolding ts
    by (subst (asm) read_rust_block.simps(2); simp add: Let_def del: read_rust_block.simps)
  obtain expr after where stmt: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) tokens =
       Some (expr,after)"
    using explicit by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have equal: "expr = e" and same_semi: "semi = ty_starts (ty_sym '';'') after"
    and more: "read_rust_block n tab (if ty_starts (ty_sym '';'') after then tl after else after) =
         Some (Body ss tail)"
    and after: "after \<noteq> []"
    using explicit unfolding stmt
    by (auto simp: map_option_eq_Some split: if_splits blk.splits; metis blk.exhaust)+
  let ?rest = "if semi then tl after else after"
  have pre: "read_prefix n tab True tokens = Some (e,after)"
    by (rule read_statement_block_origin[OF stmt[unfolded equal] block])
  have shape: "after = (if semi then ty_sym '';'' # ?rest else ?rest)"
    using after same_semi by (cases after; auto dest: normal_lexeme_start)
  have rest: "read_rust_block n tab ?rest = Some (Body ss tail)" using more by (simp only: same_semi)
  have not_last: "Body ss tail \<noteq> Body [] None" if no: "\<not> semi"
  proof
    assume empty: "Body ss tail = Body [] None"
    have almost: "read_rust_block n tab after = Some (Body [] None)"
      using rest empty no by simp
    show False using block_parser_empty[OF almost] after no same_semi by blast
  qed
  show thesis by (rule that[OF pre shape rest not_last])
qed

end

end
