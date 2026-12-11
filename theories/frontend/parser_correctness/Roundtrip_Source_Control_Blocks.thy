theory Roundtrip_Source_Control_Blocks
  imports Roundtrip_Local_Functions Roundtrip_Source_Match
begin

context begin

private lemma written_if_tokens:
  assumes parse: "read_prefix (Suc n) tab records tokens = Some (expr_node (EIf c yes alt),rest)"
    and bare: "starts_block_expression tokens"
  obtains ts where "tokens = token_name ''if'' # ts"
proof -
  obtain t ts where ts: "tokens = t # ts" using bare by (cases tokens; auto)
  have starts: "(\<exists>s. t = Atom NameTok s \<and> s \<in> set [''if'', ''match'', ''loop'', ''while''])
       \<or> (\<exists>body. t = Group Curly body)"
  proof (cases t)
    case (Group d args)
    then show ?thesis using bare unfolding ts by (cases d; simp)
  next
    case (Atom k word)
    then show ?thesis using bare unfolding ts by (cases k; simp)
  qed
  from starts show thesis
  proof (elim disjE exE conjE)
    fix s
    assume head: "t = Atom NameTok s" and word: "s \<in> set [''if'', ''match'', ''loop'', ''while'']"
    have list: "tokens = Atom NameTok s # ts" unfolding ts head ..
    show thesis
    proof (cases "s = ''if''")
      case True
      show thesis by (rule that[of ts]; simp only: list True token_name_def)
    next
      case False
      then have "s = ''match'' \<or> s = ''loop'' \<or> s = ''while''" using word by auto
      with parse show thesis unfolding list
        by (subst (asm) read_prefix.simps(2); auto simp: read_lit_def Let_def expr_node_def
            Option.bind_eq_Some_conv split: prod.splits if_splits del: read_prefix.simps)
    qed
  next
    fix body
    assume "t = Group Curly body"
    with parse show thesis unfolding ts
      by (subst (asm) read_prefix.simps(2); auto simp: read_lit_def Let_def expr_node_def
           map_option_eq_Some del: read_prefix.simps)
  qed
qed

lemma source_if_condition_parts:
  assumes read: "read_prefix fuel tab records tokens = Some (expr_node (EIf condition yes alt),rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and cond: "source_binary_expr condition"
  obtains n ys after guard rem where
    "n < fuel" "read_rust_block n tab ys = Some yes" "list_all (source_token_valid tab) ys"
    "expression_form tab guard condition"
    "printed_token_names_known tab [token_name ''if'']"
    "read_if_else n tab after = Some (alt,rem)" "list_all (source_token_valid tab) after"
    "rem = rest \<or> list_all (source_token_valid tab) rest"
proof -
  let ?if = "expr_node (EIf condition yes alt)"
  have block: "block_expression ?if" by (simp add: expr_node_def)
  obtain m records' ts rem where m: "m \<le> fuel" and started: "starts_block_expression ts"
    and parsed: "read_prefix m tab records' ts = Some (?if,rem)"
    and source: "list_all (source_token_valid tab) ts"
    and remaining: "rem = rest \<or> list_all (source_token_valid tab) rest"
    using source_written_block_prefix[OF read source block] by blast
  obtain n where m_suc: "m = Suc n" using parsed by (cases m; auto)
  have small: "n < fuel" using m unfolding m_suc by arith
  obtain input where input: "ts = token_name ''if'' # input"
    by (rule written_if_tokens[OF parsed[unfolded m_suc] started])
  obtain ys after where condition: "read_expr n tab False 0 input = Some (condition,Group Curly ys # after)"
    and body: "read_rust_block n tab ys = Some yes" and alt: "read_if_else n tab after = Some (alt,rem)"
    by (rule source_boolean_if[OF parsed[unfolded m_suc input]])
  have input_source: "list_all (source_token_valid tab) input" using source unfolding input by simp
  obtain guard where guard: "expression_form tab guard condition"
    and after: "list_all (source_token_valid tab) (Group Curly ys # after)"
    using read_source_binary_expression_form[OF condition cond input_source] by blast
  have yes: "source_token_valid tab (Group Curly ys)" and after: "list_all (source_token_valid tab) after"
    using after by simp_all
  have inner: "list_all (source_token_valid tab) ys" by (rule source_valid_curly[OF yes])
  have split: "ts = [token_name ''if''] @ input" unfolding input by simp
  have keyword: "printed_token_names_known tab [token_name ''if'']"
    by (rule source_prefix_names_known[OF source split])
  show thesis by (rule that[OF small body inner guard keyword alt after remaining])
qed

private lemma if_does_not_return_block_node:
  "read_if_condition fuel tab c clause tokens = Some (branch,after) \<Longrightarrow>
       branch yes alt \<noteq> EBlock b"
  unfolding read_if_condition_def
  by (auto simp: Let_def apfst_def map_option_eq_Some split: if_splits option.splits prod.splits)

private lemma read_prefix_if_not_curly_block:
  "read_prefix n tab True (token_name ''if'' # ts) \<noteq> Some (expr_node (EBlock b),rest)"
proof (cases n)
  case 0
  then show ?thesis by simp
next
  case (Suc n)
  have bad: "read_if_condition (ty_fuel (token_name ''if'' # ts)) tab
       (read_expr n tab False 0) (read_expr n tab False 4) ts = Some (branch,after) \<Longrightarrow>
       branch yes alt \<noteq> EBlock b" for branch after yes alt
    by (rule if_does_not_return_block_node)
  show ?thesis unfolding Suc
    apply (subst read_prefix.simps(2))
    using bad[unfolded token_name_def]
    by (auto simp: token_name_def read_lit_def Let_def Option.bind_eq_Some_conv expr_node_def
        split: prod.splits del: read_prefix.simps)
qed

lemma source_if_no_alternate:
  "read_if_else n tab tokens = Some (None,rest) \<Longrightarrow> tokens = rest"
  by (cases n; auto simp: Let_def map_option_eq_Some split: list.splits lexeme.splits delim.splits
      prod.splits option.splits if_splits)

lemma source_if_alternate_curly:
  assumes read: "read_if_else n tab tokens = Some (Some (expr_node (EBlock b)),rest)"
    and source: "list_all (source_token_valid tab) tokens"
  obtains k body where "k < n" "read_rust_block k tab body = Some b"
    "list_all (source_token_valid tab) body"
    "printed_token_names_known tab [token_name ''else'']" "list_all (source_token_valid tab) rest"
proof -
  obtain k where n: "n = Suc k" using read by (cases n; auto)
  have starts: "ty_starts (token_name ''else'') tokens"
    using read unfolding n by (subst (asm) read_if_else.simps(2); auto split: if_splits)
  have exact: "ty_same_atom (token_name ''else'') t \<Longrightarrow> t = token_name ''else''" for t
    by (cases t; simp add: token_name_def)
  obtain after where tokens: "tokens = token_name ''else'' # after"
    using starts by (cases tokens; auto dest: exact)
  have prefix: "read_prefix k tab True more \<noteq> Some (expr_node (EBlock b),rest)"
    if front: "ty_starts (token_name ''if'') more" for more
  proof -
    have exact: "ty_same_atom (token_name ''if'') t \<Longrightarrow> t = token_name ''if''" for t
      by (cases t; simp add: token_name_def)
    obtain tail where more: "more = token_name ''if'' # tail"
      using front by (cases more; auto dest: exact)
    show ?thesis unfolding more by (rule read_prefix_if_not_curly_block)
  qed
  obtain body where body: "after = Group Curly body # rest" "read_rust_block k tab body = Some b"
    using read unfolding n tokens
    apply (subst (asm) read_if_else.simps(2))
    using prefix[of after] prefix[of "tl (token_name ''else'' # after)"]
    by (cases after; auto simp: token_name_def map_option_eq_Some expr_node_def apfst_def
        split: lexeme.splits delim.splits if_splits prod.splits del: read_if_else.simps)
  have group: "source_token_valid tab (Group Curly body)" and rest: "list_all (source_token_valid tab) rest"
    using source unfolding tokens body(1) by simp_all
  have split: "tokens = [token_name ''else''] @ after" unfolding tokens by simp
  have word: "printed_token_names_known tab [token_name ''else'']"
    by (rule source_prefix_names_known[OF source split])
  have small: "k < n" unfolding n by simp
  show thesis by (rule that[OF small body(2) source_valid_curly[OF group] word rest])
qed

lemma source_if_alternate_nested:
  assumes read: "read_if_else n tab tokens = Some (Some e,rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and not_block: "\<And>b. e \<noteq> expr_node (EBlock b)"
  obtains k ts where "k < n" "read_prefix k tab True ts = Some (e,rest)"
    "list_all (source_token_valid tab) ts" "ty_starts (token_name ''if'') ts"
    "printed_token_names_known tab [token_name ''else'']"
proof -
  obtain k where n: "n = Suc k" using read by (cases n; auto)
  have starts: "ty_starts (token_name ''else'') tokens"
    using read unfolding n by (subst (asm) read_if_else.simps(2); auto split: if_splits)
  have exact: "ty_same_atom (token_name ''else'') t \<Longrightarrow> t = token_name ''else''" for t
    by (cases t; simp add: token_name_def)
  obtain ts where tokens: "tokens = token_name ''else'' # ts"
    using starts by (cases tokens; auto dest: exact)
  have first: "ty_starts (token_name ''if'') ts"
    and prefix: "read_prefix k tab True ts = Some (e,rest)"
    using read not_block unfolding n tokens
    by (subst (asm) read_if_else.simps(2);
      auto simp: token_name_def map_option_eq_Some apfst_def split: list.splits lexeme.splits delim.splits
      if_splits prod.splits del: read_if_else.simps read_prefix.simps)+
  have tail: "list_all (source_token_valid tab) ts" using source unfolding tokens by simp
  have at: "tokens = [token_name ''else''] @ ts" unfolding tokens by simp
  have keyword: "printed_token_names_known tab [token_name ''else'']"
    by (rule source_prefix_names_known[OF source at])
  show thesis by (rule that[OF _ prefix tail first keyword]; simp add: n)
qed

private lemma written_if_let_tokens:
  assumes parse: "read_prefix (Suc n) tab records tokens = Some (expr_node (EIfLet p c yes alt),rest)"
    and bare: "starts_block_expression tokens"
  obtains ts where "tokens = token_name ''if'' # ts"
proof -
  obtain t ts where ts: "tokens = t # ts" using bare by (cases tokens; auto)
  have starts: "(\<exists>s. t = Atom NameTok s \<and> s \<in> set [''if'', ''match'', ''loop'', ''while''])
       \<or> (\<exists>body. t = Group Curly body)"
  proof (cases t)
    case (Group d args)
    then show ?thesis using bare unfolding ts by (cases d; simp)
  next
    case (Atom k word)
    then show ?thesis using bare unfolding ts by (cases k; simp)
  qed
  from starts show thesis
  proof (elim disjE exE conjE)
    fix s
    assume head: "t = Atom NameTok s" and word: "s \<in> set [''if'', ''match'', ''loop'', ''while'']"
    have list: "tokens = Atom NameTok s # ts" unfolding ts head ..
    show thesis
    proof (cases "s = ''if''")
      case True
      show thesis by (rule that[of ts]; simp only: list True token_name_def)
    next
      case False
      then have "s = ''match'' \<or> s = ''loop'' \<or> s = ''while''" using word by auto
      with parse show thesis unfolding list
        by (subst (asm) read_prefix.simps(2); auto simp: read_lit_def Let_def expr_node_def
            Option.bind_eq_Some_conv split: prod.splits if_splits del: read_prefix.simps)
    qed
  next
    fix body
    assume "t = Group Curly body"
    with parse show thesis unfolding ts
      by (subst (asm) read_prefix.simps(2); auto simp: read_lit_def Let_def expr_node_def
           map_option_eq_Some del: read_prefix.simps)
  qed
qed

lemma source_pattern_if:
  assumes parsed: "read_prefix (Suc n) tab records (token_name ''if'' # tokens) =
      Some (expr_node (EIfLet p c b alt),rest)"
  obtains body after payload where
    "tokens = token_name ''let'' # payload"
    "read_if_let (ty_fuel (token_name ''if'' # tokens)) tab (read_expr n tab False 0) payload =
          Some ((p,c),Group Curly body # after)"
    "read_rust_block n tab body = Some b"
    "read_if_else n tab after = Some (alt,rest)"
proof -
  let ?condition = "read_if_condition (ty_fuel (token_name ''if'' # tokens)) tab
     (read_expr n tab False 0) (read_expr n tab False 4)"
  have dispatch: "(?condition tokens \<bind> (\<lambda>(branch,more). take_block more \<bind> (\<lambda>(body,after).
          read_rust_block n tab body \<bind> (\<lambda>y. read_if_else n tab after \<bind> (\<lambda>(choice,end).
          Some (expr_node (branch y choice),end)))))) = Some (expr_node (EIfLet p c b alt),rest)"
    using parsed by (subst (asm) read_prefix.simps(2); simp add: Let_def read_lit_def token_name_def del: read_prefix.simps)
  obtain branch tokens' body after y choice where branch: "?condition tokens = Some (branch,tokens')"
    and take: "take_block tokens' = Some (body,after)" and body: "read_rust_block n tab body = Some y"
    and alt: "read_if_else n tab after = Some (choice,rest)"
    and eq: "branch y choice = EIfLet p c b alt"
    using dispatch by (auto simp: Option.bind_eq_Some_conv expr_node_def split: prod.splits)
  have shape: "tokens' = Group Curly body # after" using take
    by (cases tokens'; auto simp: take_block_def split: lexeme.splits delim.splits)
  have regular: "branch = EIfLet p c" "b = y" "alt = choice"
    using branch eq unfolding read_if_condition_def
    by (auto simp: Let_def map_option_eq_Some apfst_def split: option.splits prod.splits if_splits)+
  obtain payload where tokens: "tokens = token_name ''let'' # payload"
    and condition: "read_if_let (ty_fuel (token_name ''if'' # tokens)) tab (read_expr n tab False 0) payload =
       Some ((p,c),Group Curly body # after)"
    by (rule source_if_let_condition[OF branch[unfolded regular(1) shape]])
  show thesis by (rule that[unfolded regular(2,3), OF tokens condition body alt])
qed

private lemma if_let_pieces_form_input:
  "split_plain sep tokens = (ls,rs) \<Longrightarrow> tokens = ls @ rs"
proof (induction tokens arbitrary: ls rs)
  case Nil
  then show ?case by simp
next
  case (Cons t tokens)
  obtain head tail where split: "split_plain sep tokens = (head,tail)"
    by (cases "split_plain sep tokens")
  show ?case
  proof (cases "ty_same_atom sep t")
    case True
    then show ?thesis using Cons.prems by simp
  next
    case False
    have parts: "ls = t # head" "rs = tail"
      using Cons.prems False by (simp_all add: split apfst_def)
    show ?thesis unfolding parts Cons.IH[OF split] by simp
  qed
qed

private lemma invert_if_let_payload:
  assumes "read_if_let n tab rhs payload = Some ((p,c),rest)"
  obtains pat expr where "payload = pat @ ty_sym ''='' # expr"
    "read_pattern n tab pat = Some p" "rhs expr = Some (c,rest)"
proof -
  obtain ls rs where split: "split_plain (ty_sym ''='') payload = (ls,rs)"
    by (cases "split_plain (ty_sym ''='') payload")
  obtain expr where pat: "read_pattern n tab ls = Some p"
    and symbol: "after_token (ty_sym ''='') rs = Some expr" and expr: "rhs expr = Some (c,rest)"
    using assms unfolding read_if_let_def split Let_def
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits)
  have same: "ty_same_atom (ty_sym ''='') t \<Longrightarrow> t = ty_sym ''=''" for t
    by (cases t; simp add: ty_sym_def)
  have rs: "rs = ty_sym ''='' # expr" using symbol
    by (cases rs; auto simp: after_token_def split: if_splits dest: same)
  show thesis by (rule that[OF if_let_pieces_form_input[OF split, unfolded rs] pat expr])
qed

lemma source_if_let_parts:
  assumes read: "read_prefix fuel tab records tokens = Some (expr_node (EIfLet pat condition yes alt),rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and cond: "source_binary_expr condition" and pattern: "source_parameter_head pat"
  obtains n ys after guard p rem where
    "n < fuel" "read_rust_block n tab ys = Some yes" "list_all (source_token_valid tab) ys"
    "expression_form tab guard condition"
    "parameter_head_valid tab p" "parameter_pattern p = pat"
    "printed_token_names_known tab (if_let_head_tokens p)"
    "read_if_else n tab after = Some (alt,rem)" "list_all (source_token_valid tab) after"
    "rem = rest \<or> list_all (source_token_valid tab) rest"
proof -
  let ?if = "expr_node (EIfLet pat condition yes alt)"
  have block: "block_expression ?if" by (simp add: expr_node_def)
  obtain m records' ts rem where m: "m \<le> fuel" and started: "starts_block_expression ts"
    and parsed: "read_prefix m tab records' ts = Some (?if,rem)"
    and source: "list_all (source_token_valid tab) ts"
    and remaining: "rem = rest \<or> list_all (source_token_valid tab) rest"
    using source_written_block_prefix[OF read source block] by blast
  obtain n where m_suc: "m = Suc n" using parsed by (cases m; auto)
  have small: "n < fuel" using m unfolding m_suc by arith
  obtain input where input: "ts = token_name ''if'' # input"
    by (rule written_if_let_tokens[OF parsed[unfolded m_suc] started])
  obtain ys after payload where test: "input = token_name ''let'' # payload"
    "read_if_let (ty_fuel (token_name ''if'' # input)) tab (read_expr n tab False 0) payload =
       Some ((pat,condition),Group Curly ys # after)"
    and body: "read_rust_block n tab ys = Some yes" and alternate: "read_if_else n tab after = Some (alt,rem)"
    by (rule source_pattern_if[OF parsed[unfolded m_suc input]])
  obtain lhs rhs where tokens: "payload = lhs @ ty_sym ''='' # rhs"
    and pattern_read: "read_pattern (ty_fuel (token_name ''if'' # input)) tab lhs = Some pat"
    and condition: "read_expr n tab False 0 rhs = Some (condition,Group Curly ys # after)"
    by (rule invert_if_let_payload[OF test(2)])
  have lhs: "list_all (source_token_valid tab) lhs" and rhs: "list_all (source_token_valid tab) rhs"
    using source unfolding input test(1) tokens by (simp_all add: list_all_append)
  obtain guard where guard: "expression_form tab guard condition"
    and after: "list_all (source_token_valid tab) (Group Curly ys # after)"
    using read_source_binary_expression_form[OF condition cond rhs] by blast
  obtain p where p: "parameter_head_valid tab p" "parameter_pattern p = pat"
    "printed_token_names_known tab (parameter_head_tokens p)"
    using read_source_parameter_head[OF pattern_read lhs pattern] by blast
  have yes: "source_token_valid tab (Group Curly ys)" and after: "list_all (source_token_valid tab) after"
    using after by simp_all
  have inner: "list_all (source_token_valid tab) ys" by (rule source_valid_curly[OF yes])
  have split: "ts = [token_name ''if'', token_name ''let''] @ payload" unfolding input test(1) by simp
  have names: "printed_token_names_known tab [token_name ''if'', token_name ''let'']"
    by (rule source_prefix_names_known[OF source split])
  have tokens_known: "printed_token_names_known tab (if_let_head_tokens p)"
    using names p(3) by (simp add: if_let_head_tokens_def printed_token_names_known_def list_all_append ty_sym_def)
  show thesis by (rule that[OF small body inner guard p(1,2) tokens_known alternate after remaining])
qed

definition source_chain_clause where
  "source_chain_clause c = (source_binary_expr (snd c) \<and> all_opt source_parameter_head (fst c))"

definition source_chain_clause_form where
  "source_chain_clause_form tab f c =
    (expression_form tab (snd f) (snd c) \<and> all_opt (parameter_head_valid tab) (fst f) \<and>
     map_option parameter_pattern (fst f) = fst c \<and>
     (case fst f of None \<Rightarrow> True | Some head \<Rightarrow>
        printed_token_names_known tab (token_name ''let'' # parameter_head_tokens head)))"

lemma read_source_if_chain_clause:
  assumes parsed: "read_if_clause n tab (read_expr k tab False 4) tokens = Some (c,rest)"
    and source: "list_all (source_token_valid tab) tokens" and form: "source_chain_clause c"
  shows "\<exists>f. source_chain_clause_form tab f c \<and> list_all (source_token_valid tab) rest"
proof -
  obtain p e where c: "c = (p,e)" by (cases c)
  have e: "source_binary_expr e" and supported: "all_opt source_parameter_head p"
    using form unfolding c source_chain_clause_def by simp_all
  show ?thesis
  proof (cases "ty_starts (token_name ''let'') tokens")
    case False
    have p: "p = None" and parse: "read_expr k tab False 4 tokens = Some (e,rest)"
      using parsed unfolding c read_if_clause_def using False
      by (auto simp: map_option_eq_Some apfst_def split: prod.splits)+
    obtain expr where expr: "expression_form tab expr e" "list_all (source_token_valid tab) rest"
      using read_source_binary_expression_form[OF parse e source] by blast
    show ?thesis using expr unfolding c p
      by (intro exI[of _ "(None,expr)"]; simp add: source_chain_clause_form_def all_opt_def)
  next
    case True
    have exact: "ty_same_atom (token_name ''let'') t \<Longrightarrow> t = token_name ''let''" for t
      by (cases t; simp add: token_name_def)
    obtain payload where shape: "tokens = token_name ''let'' # payload"
      using True by (cases tokens; auto dest: exact)
    obtain pat where p: "p = Some pat" and parse:
      "read_if_let n tab (read_expr k tab False 4) payload = Some ((pat,e),rest)"
      using parsed unfolding c read_if_clause_def True if_True shape
      by (auto simp: token_name_def map_option_eq_Some apfst_def split: prod.splits)
    obtain lhs rhs where payload: "payload = lhs @ ty_sym ''='' # rhs"
      and lhs: "read_pattern n tab lhs = Some pat" and rhs: "read_expr k tab False 4 rhs = Some (e,rest)"
      by (rule invert_if_let_payload[OF parse])
    have head: "source_parameter_head pat" using supported unfolding p all_opt_def by simp
    have lhs_src: "list_all (source_token_valid tab) lhs" and rhs_src: "list_all (source_token_valid tab) rhs"
      using source unfolding shape payload by (simp_all add: list_all_append)
    obtain h where h: "parameter_head_valid tab h" "parameter_pattern h = pat"
      "printed_token_names_known tab (parameter_head_tokens h)"
      using read_source_parameter_head[OF lhs lhs_src head] by blast
    obtain expr where expr: "expression_form tab expr e" "list_all (source_token_valid tab) rest"
      using read_source_binary_expression_form[OF rhs e rhs_src] by blast
    have kw: "printed_token_names_known tab [token_name ''let'']"
    proof (rule source_prefix_names_known[OF source])
      show "tokens = [token_name ''let''] @ payload" unfolding shape by simp
    qed
    show ?thesis using expr h kw unfolding c p
      by (intro exI[of _ "(Some h,expr)"]; simp add: source_chain_clause_form_def all_opt_def printed_token_names_known_def)
  qed
qed

lemma read_source_if_chain_forms:
  assumes read: "read_if_chain count (read_if_clause n tab (read_expr k tab False 4)) tokens = Some (cs,rest)"
    and source: "list_all (source_token_valid tab) tokens" and cs: "list_all source_chain_clause cs"
  shows "\<exists>fs. list_all2 (source_chain_clause_form tab) fs cs \<and> list_all (source_token_valid tab) rest"
  using read source cs
proof (induction count arbitrary: tokens cs rest)
  case 0
  then show ?case by simp
next
  case (Suc count)
  let ?reader = "read_if_clause n tab (read_expr k tab False 4)"
  obtain c after where c: "?reader tokens = Some (c,after)"
    using Suc.prems(1) by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have action: "(if ty_starts (ty_sym ''&&'') after then
       map_option (apfst ((#) c)) (read_if_chain count ?reader (tl after)) else Some ([c],after)) = Some (cs,rest)"
    using Suc.prems(1) unfolding read_if_chain.simps(2) c Option.bind.simps prod.case .
  show ?case
  proof (cases "ty_starts (ty_sym ''&&'') after")
    case False
    have cs: "cs = [c]" and remaining: "rest = after" using action False by simp_all
    have ok: "source_chain_clause c" using Suc.prems(3) unfolding cs by simp
    obtain f where f: "source_chain_clause_form tab f c" "list_all (source_token_valid tab) after"
      using read_source_if_chain_clause[OF c Suc.prems(2) ok] by blast
    show ?thesis using f unfolding cs remaining by (intro exI[of _ "[f]"]; simp)
  next
    case True
    obtain xs where xs: "cs = c # xs"
      and tail: "read_if_chain count ?reader (tl after) = Some (xs,rest)"
      using action True by (auto simp: map_option_eq_Some apfst_def split: prod.splits)
    have ok: "source_chain_clause c" and all: "list_all source_chain_clause xs"
      using Suc.prems(3) unfolding xs by simp_all
    obtain f where f: "source_chain_clause_form tab f c" "list_all (source_token_valid tab) after"
      using read_source_if_chain_clause[OF c Suc.prems(2) ok] by blast
    have rest: "list_all (source_token_valid tab) (tl after)" using f(2) by (cases after; simp)
    obtain fs where fs: "list_all2 (source_chain_clause_form tab) fs xs" "list_all (source_token_valid tab) rest"
      using Suc.IH[OF tail rest all] by blast
    show ?thesis using f fs unfolding xs by (intro exI[of _ "f # fs"]; simp)
  qed
qed

private lemma if_chain_builder_shapes:
  "EIfLetChain xs = EIfLetChain ys \<Longrightarrow> xs = ys"
  "EIf e \<noteq> EIfLetChain xs"
  "EIfLet p e \<noteq> EIfLetChain xs"
proof -
  assume eq: "EIfLetChain xs = EIfLetChain ys"
  have "EIfLetChain xs (Body [] None) None = EIfLetChain ys (Body [] None) None"
    by (rule fun_cong[OF fun_cong[OF eq]])
  then show "xs = ys" by simp
next
  show "EIf e \<noteq> EIfLetChain xs"
  proof
    assume eq: "EIf e = EIfLetChain xs"
    have "EIf e (Body [] None) None = EIfLetChain xs (Body [] None) None"
      by (rule fun_cong[OF fun_cong[OF eq]])
    then show False by simp
  qed
next
  show "EIfLet p e \<noteq> EIfLetChain xs"
  proof
    assume eq: "EIfLet p e = EIfLetChain xs"
    have "EIfLet p e (Body [] None) None = EIfLetChain xs (Body [] None) None"
      by (rule fun_cong[OF fun_cong[OF eq]])
    then show False by simp
  qed
qed

lemma source_if_let_chain_condition:
  assumes read: "read_if_condition n tab weak strong tokens = Some (EIfLetChain cs,rest)"
  shows "read_if_chain (Suc (length tokens)) (read_if_clause n tab strong) tokens = Some (cs,rest)"
    and "1 < length cs" "list_ex (\<lambda>(p,_). p \<noteq> None) cs"
  using read unfolding read_if_condition_def
  by (auto simp: Let_def apfst_def map_option_eq_Some if_chain_builder_shapes(2,3)
      dest: if_chain_builder_shapes(1) split: option.splits prod.splits if_splits)+

lemma source_if_let_chain_dispatch:
  assumes parsed: "read_prefix (Suc fuel) tab records (token_name ''if'' # tokens) =
      Some (expr_node (EIfLetChain cs b alt),rest)"
  obtains body after where
     "read_if_chain (Suc (length tokens))
        (read_if_clause (ty_fuel (token_name ''if'' # tokens)) tab (read_expr fuel tab False 4))
        tokens = Some (cs,Group Curly body # after)"
     "read_rust_block fuel tab body = Some b"
     "read_if_else fuel tab after = Some (alt,rest)"
     "1 < length cs" "list_ex (\<lambda>(p,_). p \<noteq> None) cs"
proof -
  let ?condition = "read_if_condition (ty_fuel (token_name ''if'' # tokens)) tab
     (read_expr fuel tab False 0) (read_expr fuel tab False 4)"
  have dispatch: "(?condition tokens \<bind> (\<lambda>(branch,more). take_block more \<bind> (\<lambda>(body,after).
          read_rust_block fuel tab body \<bind> (\<lambda>y. read_if_else fuel tab after \<bind> (\<lambda>(choice,tail).
          Some (expr_node (branch y choice),tail)))))) = Some (expr_node (EIfLetChain cs b alt),rest)"
    using parsed by (subst (asm) read_prefix.simps(2);
      simp add: Let_def read_lit_def token_name_def del: read_prefix.simps)
  obtain branch more body after y choice where branch: "?condition tokens = Some (branch,more)"
    and take: "take_block more = Some (body,after)" and body: "read_rust_block fuel tab body = Some y"
    and alt: "read_if_else fuel tab after = Some (choice,rest)"
    and eq: "branch y choice = EIfLetChain cs b alt"
    using dispatch by (auto simp: Option.bind_eq_Some_conv expr_node_def split: prod.splits)
  have shape: "more = Group Curly body # after" using take
    by (cases more; auto simp: take_block_def split: lexeme.splits delim.splits)
  have clause: "branch = EIfLetChain cs" "b = y" "alt = choice"
    using branch eq unfolding read_if_condition_def
    by (auto simp: Let_def map_option_eq_Some apfst_def split: option.splits prod.splits if_splits)+
  note result = source_if_let_chain_condition[OF branch[unfolded clause(1) shape]]
  show thesis by (rule that[unfolded clause(2,3), OF result(1) body alt result(2,3)])
qed

private lemma written_if_chain_tokens:
  assumes parse: "read_prefix (Suc n) tab records tokens = Some (expr_node (EIfLetChain cs yes alt),rest)"
    and bare: "starts_block_expression tokens"
  obtains ts where "tokens = token_name ''if'' # ts"
proof -
  obtain t ts where ts: "tokens = t # ts" using bare by (cases tokens; auto)
  have starts: "(\<exists>s. t = Atom NameTok s \<and> s \<in> set [''if'', ''match'', ''loop'', ''while''])
       \<or> (\<exists>body. t = Group Curly body)"
  proof (cases t)
    case (Group d args)
    then show ?thesis using bare unfolding ts by (cases d; simp)
  next
    case (Atom k word)
    then show ?thesis using bare unfolding ts by (cases k; simp)
  qed
  from starts show thesis
  proof (elim disjE exE conjE)
    fix s
    assume head: "t = Atom NameTok s" and word: "s \<in> set [''if'', ''match'', ''loop'', ''while'']"
    have list: "tokens = Atom NameTok s # ts" unfolding ts head ..
    show thesis
    proof (cases "s = ''if''")
      case True
      show thesis by (rule that[of ts]; simp only: list True token_name_def)
    next
      case False
      then have "s = ''match'' \<or> s = ''loop'' \<or> s = ''while''" using word by auto
      with parse show thesis unfolding list
        by (subst (asm) read_prefix.simps(2); auto simp: read_lit_def Let_def expr_node_def
            Option.bind_eq_Some_conv split: prod.splits if_splits del: read_prefix.simps)
    qed
  next
    fix body
    assume "t = Group Curly body"
    with parse show thesis unfolding ts
      by (subst (asm) read_prefix.simps(2); auto simp: read_lit_def Let_def expr_node_def
           map_option_eq_Some del: read_prefix.simps)
  qed
qed

private lemma chain_forms_match:
  assumes "list_all2 (source_chain_clause_form tab) fs clauses"
  shows "list_all (chain_clause_valid tab) fs"
    "map chain_clause_ast fs = clauses"
    "printed_token_names_known tab (printed_if_chain_tokens fs)"
proof -
  have clause:
    "chain_clause_valid tab f \<and> chain_clause_ast f = c \<and> printed_token_names_known tab (chain_clause_tokens f)"
    if "source_chain_clause_form tab f c" for f c
    using that unfolding source_chain_clause_form_def expression_form_def
      chain_clause_valid_def chain_clause_ast_def chain_clause_tokens_def chain_clause_prefix_tokens_def
    by (cases f; cases c; cases "fst f"; simp add: printed_token_names_known_def list_all_append ty_sym_def)
  from assms show "list_all (chain_clause_valid tab) fs" "map chain_clause_ast fs = clauses"
    by (induction rule: list_all2_induct; auto dest: clause)+
  from assms show "printed_token_names_known tab (printed_if_chain_tokens fs)"
    unfolding printed_if_chain_tokens_def
  proof (induction rule: list_all2_induct)
    case Nil
    show ?case by (simp add: printed_token_names_known_def)
  next
    case (Cons f c fs cs)
    have name: "printed_token_names_known tab (chain_clause_tokens f)" using clause[OF Cons.hyps(1)] by blast
    show ?case using name Cons.IH
      by (cases fs; simp add: printed_token_names_known_def list_all_append ty_sym_def)
  qed
qed

lemma source_if_chain_parts:
  assumes read: "read_prefix fuel tab records tokens = Some (expr_node (EIfLetChain clauses yes alt),rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and clauses: "list_all source_chain_clause clauses"
  obtains n ys after fs rem where
    "n < fuel" "read_rust_block n tab ys = Some yes" "list_all (source_token_valid tab) ys"
    "list_all (chain_clause_valid tab) fs" "map chain_clause_ast fs = clauses"
    "1 < length fs" "list_ex (\<lambda>(p,_). p \<noteq> None) (map chain_clause_ast fs)"
    "printed_token_names_known tab (printed_if_chain_tokens fs)"
    "printed_token_names_known tab [token_name ''if'']"
    "read_if_else n tab after = Some (alt,rem)" "list_all (source_token_valid tab) after"
    "rem = rest \<or> list_all (source_token_valid tab) rest"
proof -
  let ?if = "expr_node (EIfLetChain clauses yes alt)"
  have block: "block_expression ?if" by (simp add: expr_node_def)
  obtain m records' ts rem where m: "m \<le> fuel" and started: "starts_block_expression ts"
    and parsed: "read_prefix m tab records' ts = Some (?if,rem)"
    and lexed: "list_all (source_token_valid tab) ts"
    and remaining: "rem = rest \<or> list_all (source_token_valid tab) rest"
    using source_written_block_prefix[OF read source block] by blast
  obtain n where m_suc: "m = Suc n" using parsed by (cases m; auto)
  have small: "n < fuel" using m unfolding m_suc by arith
  obtain input where input: "ts = token_name ''if'' # input"
    by (rule written_if_chain_tokens[OF parsed[unfolded m_suc] started])
  obtain ys after where chain:
    "read_if_chain (Suc (length input))
     (read_if_clause (ty_fuel (token_name ''if'' # input)) tab (read_expr n tab False 4))
       input = Some (clauses, Group Curly ys # after)"
    and body: "read_rust_block n tab ys = Some yes" and alternate: "read_if_else n tab after = Some (alt,rem)"
    and count: "1 < length clauses" and bind: "list_ex (\<lambda>(p,_). p \<noteq> None) clauses"
    by (rule source_if_let_chain_dispatch[OF parsed[unfolded m_suc input]])
  have input_source: "list_all (source_token_valid tab) input" using lexed unfolding input by simp
  obtain fs where form: "list_all2 (source_chain_clause_form tab) fs clauses"
    and rest: "list_all (source_token_valid tab) (Group Curly ys # after)"
    using read_source_if_chain_forms[OF chain input_source clauses] by blast
  have inside: "list_all (source_token_valid tab) ys" and after: "list_all (source_token_valid tab) after"
    using rest by (simp_all add: source_token_valid_def list_all_iff)
  have first: "ts = [token_name ''if''] @ input" unfolding input by simp
  have if_word: "printed_token_names_known tab [token_name ''if'']"
    by (rule source_prefix_names_known[OF lexed first])
  note forms = chain_forms_match[OF form]
  have more: "1 < length fs" using count unfolding forms(2)[symmetric] by simp
  show thesis by (rule that[OF small body inside forms(1,2) more bind[folded forms(2)] forms(3) if_word alternate after remaining])
qed

definition else_branch_kind where
  "else_branch_kind e = (if_branch_ast e \<or> (\<exists>b. e = expr_node (EBlock b)))"

fun source_control_block_supported and source_control_statement_supported and source_closed_control_supported where
  "source_control_block_supported (Body ss tail) =
    (list_all source_control_statement_supported ss \<and>
       (case tail of None \<Rightarrow> True | Some e \<Rightarrow> source_binary_expr e \<or> source_closed_control_supported e))"
| "source_control_statement_supported s =
    (source_statement_form_supported s \<or>
      (case s of SExpr e _ \<Rightarrow> source_closed_control_supported e
       | SLocalFn (FnDecl attrs v (FnSig i gs args ret ws) body) \<Rightarrow>
           attrs = [] \<and> v = Priv \<and> gs = [] \<and> ws = [] \<and>
           list_all source_parameter_supported args \<and> all_opt source_compound_type ret \<and>
           source_control_block_supported body
       | _ \<Rightarrow> False))"
| "source_closed_control_supported (Expr k annotation) =
    (annotation = None \<and> (case k of EWhile c b \<Rightarrow> source_binary_expr c \<and> source_control_block_supported b
       | ELoop b \<Rightarrow> source_control_block_supported b
       | EBlock b \<Rightarrow> source_control_block_supported b
       | EIf c yes alt \<Rightarrow> source_binary_expr c \<and> source_control_block_supported yes \<and>
           (case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)
       | EIfLet p c yes alt \<Rightarrow> source_parameter_head p \<and> source_binary_expr c \<and> source_control_block_supported yes \<and>
           (case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)
       | EIfLetChain cs yes alt \<Rightarrow> list_all source_chain_clause cs \<and> source_control_block_supported yes \<and>
           (case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)
       | EMatch c arms \<Rightarrow> source_binary_expr c \<and>
           list_all (\<lambda>a. case a of Arm p g r \<Rightarrow> source_match_pattern p \<and> all_opt source_binary_expr g \<and>
               (source_binary_expr r \<or> source_closed_control_supported r)) arms
       | _ \<Rightarrow> False))"

private lemma supported_is_block:
  "source_closed_control_supported e \<Longrightarrow> block_expression e"
  by (cases e; simp split: ekind.splits)

definition source_printed_body_form where
  "source_printed_body_form tab form b =
    (printed_block_valid tab form \<and> printed_block_ast form = b \<and>
       printed_token_names_known tab (printed_block_tokens form) \<and>
       \<not> ty_starts (ty_sym '';'' ) (printed_block_tokens form))"

lemma read_source_control_block:
  assumes read: "read_rust_block fuel tab tokens = Some b"
    and source: "list_all (source_token_valid tab) tokens"
    and supported: "source_control_block_supported b"
  shows "\<exists>form. source_printed_body_form tab form b"
  using read source supported
proof (induction fuel arbitrary: tokens b rule: less_induct)
  case (less fuel)
  obtain ss tail where b: "b = Body ss tail" by (cases b; auto)
  have ss: "list_all source_control_statement_supported ss" using less.prems(3) unfolding b by simp
  note body_IH = less.IH
  have closed_form:
    "\<exists>form. printed_control_valid tab form \<and> printed_control_ast form = e \<and>
       printed_token_names_known tab (printed_control_tokens form) \<and>
       \<not> ty_starts (ty_sym '';'') (printed_control_tokens form) \<and>
       (if_branch_ast e \<longrightarrow> ty_starts (token_name ''if'') (printed_control_tokens form)) \<and>
       list_all (source_token_valid tab) rest"
    if budget: "n < fuel" and prefix: "read_prefix n tab True ts = Some (e,rest)"
      and tokens: "list_all (source_token_valid tab) ts" and e: "source_closed_control_supported e"
    for n ts e rest
    using budget prefix tokens e
  proof (induction n arbitrary: ts e rest rule: less_induct)
    case (less n)
    note budget = less.prems(1) and prefix = less.prems(2) and tokens = less.prems(3) and e = less.prems(4)
    have alternate_form: "\<exists>f. all_opt (printed_alternate_valid tab) f \<and> map_option printed_else_ast f = alt \<and>
       printed_token_names_known tab (case_option [] printed_else_tokens f) \<and> list_all (source_token_valid tab) rem"
      if inner: "k < n" and choice: "(case alt of None \<Rightarrow> True | Some a \<Rightarrow>
        else_branch_kind a \<and> source_closed_control_supported a)"
      and after: "read_if_else k tab after = Some (alt,rem)" "list_all (source_token_valid tab) after"
      for k alt after rem
    proof (cases alt)
      case None
      have rem: "after = rem" by (rule source_if_no_alternate[OF after(1)[unfolded None]])
      show ?thesis using after(2) unfolding None rem
        by (intro exI[of _ None]; simp add: all_opt_def printed_token_names_known_def)
    next
      case (Some a)
      have supported: "source_closed_control_supported a" and kind: "else_branch_kind a"
        using choice unfolding Some by simp_all
      show ?thesis
      proof (cases "\<exists>b. a = expr_node (EBlock b)")
        case True
        then obtain b where a: "a = expr_node (EBlock b)" by blast
        have b: "source_control_block_supported b" using supported unfolding a expr_node_def by simp
        obtain f ts where f: "f < k" "read_rust_block f tab ts = Some b" "list_all (source_token_valid tab) ts"
          and else_word: "printed_token_names_known tab [token_name ''else'']"
          and remaining: "list_all (source_token_valid tab) rem"
          by (rule source_if_alternate_curly[OF after(1)[unfolded Some a] after(2)])
        obtain candidate where candidate: "source_printed_body_form tab candidate b"
          using body_IH[OF less_trans[OF f(1) less_trans[OF inner budget]] f(2,3) b] by blast
        show ?thesis using candidate else_word remaining unfolding source_printed_body_form_def
          by (intro exI[of _ "Some (ElseBlock candidate)"]; simp add: Some a all_opt_def
              printed_else_tokens_def printed_token_names_known_def list_all_append)
      next
        case False
        have is_if: "if_branch_ast a" using kind False unfolding else_branch_kind_def by blast
        have not_block: "a \<noteq> expr_node (EBlock b)" for b using False by blast
        obtain f ts where f: "f < k" "read_prefix f tab True ts = Some (a,rem)"
          "list_all (source_token_valid tab) ts"
          and else_word: "printed_token_names_known tab [token_name ''else'']"
          using source_if_alternate_nested[OF after(1)[unfolded Some] after(2) not_block] by blast
        have below: "f < n" by (rule less_trans[OF f(1) inner])
        obtain candidate where candidate: "printed_control_valid tab candidate" "printed_control_ast candidate = a"
          "printed_token_names_known tab (printed_control_tokens candidate)"
          "ty_starts (token_name ''if'') (printed_control_tokens candidate)"
          and remaining: "list_all (source_token_valid tab) rem"
          using less.IH[OF below less_trans[OF below budget] f(2,3) supported] is_if by blast
        show ?thesis using candidate else_word remaining is_if
          by (intro exI[of _ "Some (ElseIf candidate)"]; simp add: Some all_opt_def
              printed_else_tokens_def printed_token_names_known_def list_all_append)
      qed
    qed
    have shape:
      "(\<exists>c b. e = expr_node (EWhile c b) \<and> source_binary_expr c \<and> source_control_block_supported b) \<or>
       (\<exists>repeat b. e = expr_node (native_block_node repeat b) \<and> source_control_block_supported b) \<or>
       (\<exists>c yes alt. e = expr_node (EIf c yes alt) \<and> source_binary_expr c \<and>
           source_control_block_supported yes \<and> (case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)) \<or>
       (\<exists>p c yes alt. e = expr_node (EIfLet p c yes alt) \<and> source_parameter_head p \<and> source_binary_expr c \<and>
           source_control_block_supported yes \<and> (case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)) \<or>
       (\<exists>cs yes alt. e = expr_node (EIfLetChain cs yes alt) \<and> list_all source_chain_clause cs \<and>
           source_control_block_supported yes \<and> (case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)) \<or>
       (\<exists>c arms. e = expr_node (EMatch c arms) \<and> source_binary_expr c \<and>
          list_all (\<lambda>a. case a of Arm p g r \<Rightarrow> source_match_pattern p \<and> all_opt source_binary_expr g \<and>
             (source_binary_expr r \<or> source_closed_control_supported r)) arms)"
    proof (cases e)
      case (Expr k annotation)
      show ?thesis
      proof (cases k)
        case (ELoop b)
        have "annotation = None" "source_control_block_supported b" using e unfolding Expr ELoop by simp_all
        then show ?thesis unfolding Expr ELoop expr_node_def
          by (intro disjI2 disjI1 exI[of _ True] exI[of _ b]; simp add: native_block_node_def)
      next
        case (EBlock b)
        have "annotation = None" "source_control_block_supported b" using e unfolding Expr EBlock by simp_all
        then show ?thesis unfolding Expr EBlock expr_node_def
          by (intro disjI2 disjI1 exI[of _ False] exI[of _ b]; simp add: native_block_node_def)
      qed (use e in \<open>auto simp: Expr expr_node_def\<close>)

    qed
    from shape show ?case
    proof (elim disjE)
      assume "\<exists>c b. e = expr_node (EWhile c b) \<and> source_binary_expr c \<and> source_control_block_supported b"
      then obtain c b where e: "e = expr_node (EWhile c b)" and cond: "source_binary_expr c"
        and body: "source_control_block_supported b" by blast
      obtain k inner g where k: "k < n" "read_rust_block k tab inner = Some b"
        "list_all (source_token_valid tab) inner"
        and g: "expression_form tab g c" and kw: "printed_token_names_known tab [token_name ''while'']"
        and rest: "list_all (source_token_valid tab) rest"
        using source_while_parts[OF prefix[unfolded e] tokens cond] by blast
      obtain f where f: "source_printed_body_form tab f b"
        using body_IH[OF less_trans[OF k(1) budget] k(2,3) body] by blast
      have form: "printed_block_valid tab f" "printed_block_ast f = b"
        "printed_token_names_known tab (printed_block_tokens f)"
        using f unfolding source_printed_body_form_def by simp_all
      have guard: "binary_tree_valid tab g" "binary_ast g = c"
        "printed_token_names_known tab (binary_tokens 0 g)"
        using g unfolding expression_form_def by simp_all
      let ?form = "while_block_expression g f"
      have valid: "printed_control_valid tab ?form" by (rule while_block_expression_valid[OF guard(1) form(1)])
      have names: "printed_token_names_known tab (printed_control_tokens ?form)"
        using kw guard(3) form(3)
        by (simp add: while_block_expression_def printed_while_tokens_def printed_token_names_known_def)
      have equal: "printed_control_ast ?form = e"
        using guard(2) form(2) by (simp add: e while_block_expression_def printed_while_ast_def)
      have start: "\<not> ty_starts (ty_sym '';'') (printed_control_tokens ?form)"
        by (simp add: while_block_expression_def printed_while_tokens_def token_name_def ty_sym_def)
      have non_if: "\<not> if_branch_ast e" by (simp add: e if_branch_ast_def expr_node_def)
      show ?thesis using valid names rest equal start non_if by blast
    next
      assume "\<exists>repeat b. e = expr_node (native_block_node repeat b) \<and> source_control_block_supported b"
      then obtain repeat b where e: "e = expr_node (native_block_node repeat b)"
        and body: "source_control_block_supported b" by blast
      obtain k inner where k: "k < n" "read_rust_block k tab inner = Some b"
        "list_all (source_token_valid tab) inner"
        and kw: "repeat \<Longrightarrow> printed_token_names_known tab [token_name ''loop'']"
        and rest: "list_all (source_token_valid tab) rest"
        using source_native_block_parts[OF prefix[unfolded e] tokens] by blast
      obtain f where f: "source_printed_body_form tab f b"
        using body_IH[OF less_trans[OF k(1) budget] k(2,3) body] by blast
      have form: "printed_block_valid tab f" "printed_block_ast f = b"
        "printed_token_names_known tab (printed_block_tokens f)"
        using f unfolding source_printed_body_form_def by simp_all
      let ?form = "native_block_expression repeat f"
      have valid: "printed_control_valid tab ?form" by (rule native_block_expression_valid[OF form(1)])
      have names: "printed_token_names_known tab (printed_control_tokens ?form)"
        using kw form(3)
        by (cases repeat; simp add: native_block_expression_def native_block_tokens_def
            printed_token_names_known_def)
      have equal: "printed_control_ast ?form = e"
        using form(2) by (simp add: e native_block_expression_def)
      have start: "\<not> ty_starts (ty_sym '';'') (printed_control_tokens ?form)"
        by (cases repeat; simp add: native_block_expression_def native_block_tokens_def token_name_def ty_sym_def)
      have non_if: "\<not> if_branch_ast e"
        by (cases repeat; simp add: e native_block_node_def if_branch_ast_def expr_node_def)
      show ?thesis using valid names rest equal start non_if by blast
    next
      assume "\<exists>c yes alt. e = expr_node (EIf c yes alt) \<and> source_binary_expr c \<and>
           source_control_block_supported yes \<and> (case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)"
      then obtain c yes alt where e: "e = expr_node (EIf c yes alt)" and cond: "source_binary_expr c"
        and yes: "source_control_block_supported yes"
        and choice: "(case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)" by blast
      obtain k ys after g rem where k: "k < n" "read_rust_block k tab ys = Some yes" "list_all (source_token_valid tab) ys"
        and g: "expression_form tab g c" and kw: "printed_token_names_known tab [token_name ''if'']"
        and after: "read_if_else k tab after = Some (alt,rem)" "list_all (source_token_valid tab) after"
        and outer: "rem = rest \<or> list_all (source_token_valid tab) rest"
        by (rule source_if_condition_parts[OF prefix[unfolded e] tokens cond])
      obtain then_form where then_form: "source_printed_body_form tab then_form yes"
        using body_IH[OF less_trans[OF k(1) budget] k(2,3) yes] by blast
      have branch: "printed_block_valid tab then_form" "printed_block_ast then_form = yes"
        "printed_token_names_known tab (printed_block_tokens then_form)"
        using then_form unfolding source_printed_body_form_def by simp_all
      have guard: "binary_tree_valid tab g" "binary_ast g = c"
        "printed_token_names_known tab (binary_tokens 0 g)"
        using g unfolding expression_form_def by simp_all
      obtain else_form where else_form: "all_opt (printed_alternate_valid tab) else_form"
        "map_option printed_else_ast else_form = alt"
        "printed_token_names_known tab (case_option [] printed_else_tokens else_form)"
        and rest: "list_all (source_token_valid tab) rem"
        using alternate_form[OF k(1) choice after] by blast
      let ?f = "if_block_expression g then_form else_form"
      have valid: "printed_control_valid tab ?f" by (rule if_block_expression_valid[OF guard(1) branch(1) else_form(1)])
      have equal: "printed_control_ast ?f = e"
        using guard(2) branch(2) else_form(2) by (simp add: if_block_expression_def e)
      have names: "printed_token_names_known tab (printed_control_tokens ?f)"
        using kw guard(3) branch(3) else_form(3)
        by (simp add: if_block_expression_def guarded_block_tokens_def printed_token_names_known_def list_all_append)
      have start: "\<not> ty_starts (ty_sym '';'') (printed_control_tokens ?f)"
        by (simp add: if_block_expression_def guarded_block_tokens_def token_name_def ty_sym_def)
      have condition_head: "ty_starts (token_name ''if'') (printed_control_tokens ?f)"
        by (simp add: if_block_expression_def guarded_block_tokens_def token_name_def)
      show ?thesis using valid equal names start rest outer condition_head by blast
    next
      assume "\<exists>p c yes alt. e = expr_node (EIfLet p c yes alt) \<and> source_parameter_head p \<and> source_binary_expr c \<and>
           source_control_block_supported yes \<and> (case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)"
      then obtain p c yes alt where e: "e = expr_node (EIfLet p c yes alt)" and pat: "source_parameter_head p" and cond: "source_binary_expr c"
        and yes: "source_control_block_supported yes"
        and choice: "(case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)" by blast
      obtain k ys after g p_form rem where k: "k < n" "read_rust_block k tab ys = Some yes" "list_all (source_token_valid tab) ys"
        and g: "expression_form tab g c" and p_form: "parameter_head_valid tab p_form" "parameter_pattern p_form = p"
        and kw: "printed_token_names_known tab (if_let_head_tokens p_form)"
        and after: "read_if_else k tab after = Some (alt,rem)" "list_all (source_token_valid tab) after"
        and outer: "rem = rest \<or> list_all (source_token_valid tab) rest"
        by (rule source_if_let_parts[OF prefix[unfolded e] tokens cond pat])
      obtain then_form where then_form: "source_printed_body_form tab then_form yes"
        using body_IH[OF less_trans[OF k(1) budget] k(2,3) yes] by blast
      have branch: "printed_block_valid tab then_form" "printed_block_ast then_form = yes"
        "printed_token_names_known tab (printed_block_tokens then_form)"
        using then_form unfolding source_printed_body_form_def by simp_all
      have guard: "binary_tree_valid tab g" "binary_ast g = c"
        "printed_token_names_known tab (binary_tokens 0 g)"
        using g unfolding expression_form_def by simp_all
      obtain else_form where else_form: "all_opt (printed_alternate_valid tab) else_form"
        "map_option printed_else_ast else_form = alt"
        "printed_token_names_known tab (case_option [] printed_else_tokens else_form)"
        and rest: "list_all (source_token_valid tab) rem"
        using alternate_form[OF k(1) choice after] by blast
      let ?f = "if_let_expression p_form g then_form else_form"
      have valid: "printed_control_valid tab ?f" by (rule if_let_expression_valid[OF p_form(1) guard(1) branch(1) else_form(1)])
      have equal: "printed_control_ast ?f = e"
        using p_form(2) guard(2) branch(2) else_form(2) by (simp add: if_let_expression_def e)
      have names: "printed_token_names_known tab (printed_control_tokens ?f)"
        using kw guard(3) branch(3) else_form(3)
        by (simp add: if_let_expression_def if_let_block_tokens_def printed_token_names_known_def list_all_append)
      have start: "\<not> ty_starts (ty_sym '';'') (printed_control_tokens ?f)"
        by (simp add: if_let_expression_def if_let_block_tokens_def if_let_head_tokens_def token_name_def ty_sym_def)
      have condition_head: "ty_starts (token_name ''if'') (printed_control_tokens ?f)"
        by (simp add: if_let_expression_def if_let_block_tokens_def if_let_head_tokens_def token_name_def)
      show ?thesis using valid equal names start rest outer condition_head by blast
    next
      assume "\<exists>cs yes alt. e = expr_node (EIfLetChain cs yes alt) \<and> list_all source_chain_clause cs \<and>
           source_control_block_supported yes \<and> (case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)"
      then obtain cs yes alt where e: "e = expr_node (EIfLetChain cs yes alt)"
        and cs: "list_all source_chain_clause cs" and yes: "source_control_block_supported yes"
        and choice: "(case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)" by blast
      obtain k ys after fs rem where k: "k < n" "read_rust_block k tab ys = Some yes" "list_all (source_token_valid tab) ys"
        and fs: "list_all (chain_clause_valid tab) fs" "map chain_clause_ast fs = cs"
        "1 < length fs" "list_ex (\<lambda>(p,_). p \<noteq> None) (map chain_clause_ast fs)"
        "printed_token_names_known tab (printed_if_chain_tokens fs)"
        and kw: "printed_token_names_known tab [token_name ''if'']"
        and after: "read_if_else k tab after = Some (alt,rem)" "list_all (source_token_valid tab) after"
        and outer: "rem = rest \<or> list_all (source_token_valid tab) rest"
        by (rule source_if_chain_parts[OF prefix[unfolded e] tokens cs])
      obtain then_form where then_form: "source_printed_body_form tab then_form yes"
        using body_IH[OF less_trans[OF k(1) budget] k(2,3) yes] by blast
      have branch: "printed_block_valid tab then_form" "printed_block_ast then_form = yes"
        "printed_token_names_known tab (printed_block_tokens then_form)"
        using then_form unfolding source_printed_body_form_def by simp_all
      obtain else_form where else_form: "all_opt (printed_alternate_valid tab) else_form"
        "map_option printed_else_ast else_form = alt"
        "printed_token_names_known tab (case_option [] printed_else_tokens else_form)"
        and rest: "list_all (source_token_valid tab) rem"
        using alternate_form[OF k(1) choice after] by blast
      let ?f = "if_chain_expression fs then_form else_form"
      have valid: "printed_control_valid tab ?f" by (rule if_chain_expression_valid[OF fs(1,3,4) branch(1) else_form(1)])
      have equal: "printed_control_ast ?f = e"
        using fs(2) branch(2) else_form(2) by (simp add: if_chain_expression_def e)
      have names: "printed_token_names_known tab (printed_control_tokens ?f)"
        using kw fs(5) branch(3) else_form(3)
        by (simp add: if_chain_expression_def if_chain_block_tokens_def printed_token_names_known_def list_all_append)
      have start: "\<not> ty_starts (ty_sym '';'') (printed_control_tokens ?f)"
        by (simp add: if_chain_expression_def if_chain_block_tokens_def token_name_def ty_sym_def)
      have condition_head: "ty_starts (token_name ''if'') (printed_control_tokens ?f)"
        by (simp add: if_chain_expression_def if_chain_block_tokens_def token_name_def)
      show ?thesis using valid equal names start rest outer condition_head by blast
    next
      assume "\<exists>c arms. e = expr_node (EMatch c arms) \<and> source_binary_expr c \<and>
          list_all (\<lambda>a. case a of Arm p g r \<Rightarrow> source_match_pattern p \<and> all_opt source_binary_expr g \<and>
             (source_binary_expr r \<or> source_closed_control_supported r)) arms"
      then obtain c arms where match: "e = expr_node (EMatch c arms)" and cond: "source_binary_expr c"
        and arms: "list_all (\<lambda>a. case a of Arm p g r \<Rightarrow> source_match_pattern p \<and> all_opt source_binary_expr g \<and>
             (source_binary_expr r \<or> source_closed_control_supported r)) arms" by blast
      have from_body: "\<exists>f. match_rendered_result_valid tab f \<and> match_result_ast f = r \<and>
         printed_token_names_known tab (match_result_tokens f) \<and> list_all (source_token_valid tab) after"
        if k: "k < n" and scope: "source_binary_expr r \<or> source_closed_control_supported r"
          and expr: "read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0) ts = Some (r,after)"
          and source: "list_all (source_token_valid tab) ts" for k r ts after
      proof (cases "source_binary_expr r")
        case True
        have expr: "read_expr (Suc k) tab True 0 ts = Some (r,after)"
          by (rule ordinary_statement_reads_as_expression[OF expr True])
        obtain f where f: "expression_form tab f r" and after: "list_all (source_token_valid tab) after"
          using read_source_binary_expression_form[OF expr True source] by blast
        have ready: "binary_tree_valid tab f" "binary_ast f = r" "printed_token_names_known tab (binary_tokens 0 f)"
          using f unfolding expression_form_def by simp_all
        have valid: "match_rendered_result_valid tab (match_binary_result f)" by (rule match_binary_result_valid[OF ready(1)])
        show ?thesis using valid ready(2,3) after
          by (intro exI[of _ "match_binary_result f"]; simp add: match_binary_result_def)
      next
        case False
        have control: "source_closed_control_supported r" using False scope by blast
        have pref: "read_prefix k tab True ts = Some (r,after)"
          by (rule read_statement_block_origin[OF expr supported_is_block[OF control]])
        obtain f where f: "printed_control_valid tab f" "printed_control_ast f = r"
          "printed_token_names_known tab (printed_control_tokens f)" "list_all (source_token_valid tab) after"
          using less.IH[OF k less_trans[OF k budget] pref source control] by blast
        have valid: "match_rendered_result_valid tab (match_control_result f)" by (rule match_control_result_valid[OF f(1)])
        show ?thesis using valid f(2-4)
          by (intro exI[of _ "match_control_result f"]; simp add: match_control_result_def)
      qed
      have forms: "\<exists>f. printed_control_valid tab f \<and> printed_control_ast f = e \<and>
        printed_token_names_known tab (printed_control_tokens f) \<and>
        \<not> ty_starts (ty_sym '';'') (printed_control_tokens f) \<and> list_all (source_token_valid tab) rest"
      proof (rule source_match_control_form[OF prefix[unfolded match] tokens cond arms])
        fix k ts r after
        assume "k < n" "source_binary_expr r \<or> source_closed_control_supported r"
          "read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0) ts = Some (r,after)"
          "list_all (source_token_valid tab) ts"
        then show "\<exists>f. match_rendered_result_valid tab f \<and> match_result_ast f = r \<and>
           printed_token_names_known tab (match_result_tokens f) \<and> list_all (source_token_valid tab) after"
          by (rule from_body)
      next
        fix f
        assume "printed_control_valid tab f" "printed_control_ast f = expr_node (EMatch c arms)"
          "printed_token_names_known tab (printed_control_tokens f)"
          "\<not> ty_starts (ty_sym '';'') (printed_control_tokens f)" "list_all (source_token_valid tab) rest"
        then show ?thesis unfolding match by blast
      qed
      then obtain f where f: "printed_control_valid tab f" "printed_control_ast f = e"
        "printed_token_names_known tab (printed_control_tokens f)"
        "\<not> ty_starts (ty_sym '';'') (printed_control_tokens f)" "list_all (source_token_valid tab) rest" by blast
      have "\<not> if_branch_ast e" by (simp add: match if_branch_ast_def expr_node_def)
      then show ?thesis using f by blast
    qed
  qed
  show ?case
  proof (cases ss)
    case Nil
    show ?thesis
    proof (cases tail)
      case None
      have ordinary: "binary_block_valid tab [] None" by (simp add: binary_block_valid_def)
      show ?thesis using ordinary_printed_block_valid[OF ordinary]
        by (intro exI[of _ "ordinary_printed_block [] None"];
            simp add: b Nil None source_printed_body_form_def ordinary_printed_block_def
              binary_block_ast_def printed_token_names_known_def)
    next
      case (Some e)
      have parsed: "read_rust_block fuel tab tokens = Some (Body [] (Some e))"
        using less.prems(1) unfolding b Nil Some .
      obtain n ts where n: "n < fuel" and tokens: "list_all (source_token_valid tab) ts"
        and read: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ts = Some (e,[])"
        using source_block_tail_only[OF parsed less.prems(2)] by blast
      show ?thesis
      proof (cases "source_binary_expr e")
        case True
        obtain f where f: "expression_form tab f e"
          using read_source_binary_expression_form[OF ordinary_statement_reads_as_expression[OF read True] True tokens]
          by blast
        have f_valid: "binary_tree_valid tab f" "binary_ast f = e"
          "printed_token_names_known tab (binary_tokens 0 f)"
          using f unfolding expression_form_def by simp_all
        have ordinary: "binary_block_valid tab [] (Some f)" using f_valid(1) by (simp add: binary_block_valid_def)
        show ?thesis using ordinary_printed_block_valid[OF ordinary] binary_block_not_semicolon[OF ordinary] f_valid(2,3)
          by (intro exI[of _ "ordinary_printed_block [] (Some f)"];
              simp add: b Nil Some source_printed_body_form_def ordinary_printed_block_def binary_block_ast_def)
      next
        case False
        have supported: "source_closed_control_supported e"
          using less.prems(3) False unfolding b Some by (simp add: all_opt_def)
        have pref: "read_prefix n tab True ts = Some (e,[])"
          by (rule read_statement_block_origin[OF read supported_is_block[OF supported]])
        obtain f where form: "printed_control_valid tab f" "printed_control_ast f = e"
          "printed_token_names_known tab (printed_control_tokens f)"
          "\<not> ty_starts (ty_sym '';'') (printed_control_tokens f)"
          using closed_form[OF n pref tokens supported] by blast
        let ?form = "block_with_control_tail f"
        have valid: "printed_block_valid tab ?form" by (rule block_with_control_tail_valid[OF form(1)])
        show ?thesis using valid form(2,3,4)
          by (intro exI[of _ ?form]; simp add: b Nil Some source_printed_body_form_def block_with_control_tail_def)
      qed
    qed
  next
    case (Cons s more)
    have statement: "source_control_statement_supported s" using ss unfolding Cons by simp
    have remaining: "source_control_block_supported (Body more tail)"
      using less.prems(3) unfolding b Cons by simp
    obtain n where fuel: "fuel = Suc n"
      using less.prems(1)[unfolded b Cons] by (cases fuel; auto split: if_splits)
    have n: "n < fuel" unfolding fuel by simp
    show ?thesis
    proof (cases "ty_starts (ty_sym '';'') tokens")
      case True
      have matches: "ty_same_atom (ty_sym '';'' ) tok \<Longrightarrow> tok = ty_sym '';''" for tok
        by (cases tok; auto simp: ty_sym_def)
      from True obtain ts where tokens: "tokens = ty_sym '';'' # ts"
        by (cases tokens; auto dest: matches)
      have rest: "read_rust_block n tab ts = Some b"
        using less.prems(1)[unfolded fuel tokens] by (subst (asm) read_rust_block.simps(2); simp only: Let_def list.case refl if_True)
      have src: "list_all (source_token_valid tab) ts" using less.prems(2) unfolding tokens by simp
      show ?thesis by (rule less.IH[OF n rest src less.prems(3)])
    next
      case False
      note no_semi = False
      show ?thesis
      proof (cases "source_statement_form_supported s")
        case True
        obtain head rest where head: "statement_valid tab head" "statement_ast head = s"
          "printed_token_names_known tab (statement_head_tokens head)"
          "read_rust_block n tab rest = Some (Body more tail)" "list_all (source_token_valid tab) rest"
          by (rule read_source_ordinary_statement[OF less.prems(1)[unfolded fuel b Cons] less.prems(2) no_semi True])
        obtain f where f: "source_printed_body_form tab f (Body more tail)"
          using less.IH[OF n head(4,5) remaining] by blast
        have body: "printed_block_valid tab f" "printed_block_ast f = Body more tail"
          "printed_token_names_known tab (printed_block_tokens f)"
          using f unfolding source_printed_body_form_def by simp_all
        let ?form = "prepend_printed_statement head f"
        have valid: "printed_block_valid tab ?form" by (rule prepend_printed_statement_valid[OF head(1) body(1)])
        have names: "printed_token_names_known tab (printed_block_tokens ?form)"
          using head(3) body(3)
          by (simp add: prepend_printed_statement_def printed_token_names_known_def ty_sym_def list_all_append)
        show ?thesis using valid names head(2) body(2)
            binary_statement_not_semicolon[OF head(1), of "ty_sym '';'' # printed_block_tokens f"]
          by (intro exI[of _ ?form];
              simp add: source_printed_body_form_def prepend_printed_statement_def join_block_statement_def b Cons)
      next
        case False
        note ordinary = False
        show ?thesis
        proof (cases "\<exists>fn. s = SLocalFn fn")
          case True
          obtain i params ret local_body where
            s: "s = SLocalFn (FnDecl [] Priv (FnSig i [] params ret []) local_body)"
            and args: "list_all source_parameter_supported params" "all_opt source_compound_type ret"
            and local_body: "source_control_block_supported local_body"
            using True statement ordinary by (cases s; auto split: fn_decl.splits fn_sig.splits)
          obtain k header inside after where k: "k < fuel"
            and header: "read_fn_sig (ty_fuel (token_name ''fn'' # header)) tab header =
              Some (FnSig i [] params ret [],Group Curly inside # after)"
            and inside: "read_rust_block k tab inside = Some local_body"
            and after: "read_rust_block k tab after = Some (Body more tail)"
            and src: "list_all (source_token_valid tab) header"
            and keyword: "printed_token_names_known tab [token_name ''fn'']"
            using source_first_local_function[OF less.prems(1)[unfolded b Cons s] less.prems(2)] by auto
          obtain spelling ps r where head: "printed_identifier spelling" "decl_name spelling" "symbol tab spelling = Some i"
            "list_all (parameter_valid tab) ps" "map parameter_ast ps = params"
            "return_form_valid tab r" "map_option compound_type_ast r = ret"
            "printed_token_names_known tab [Atom NameTok spelling]"
            "printed_token_names_known tab (function_parameter_tokens ps)"
            "printed_token_names_known tab (return_form_tokens r)"
            "list_all (source_token_valid tab) inside" "list_all (source_token_valid tab) after"
            by (rule read_source_local_function_header[OF header src args])
          obtain body_form rest_form where body: "source_printed_body_form tab body_form local_body"
            and rest: "source_printed_body_form tab rest_form (Body more tail)"
            using less.IH[OF k inside head(11) local_body] less.IH[OF k after head(12) remaining] by blast
          have inner: "printed_block_valid tab body_form" "printed_block_ast body_form = local_body"
            "printed_token_names_known tab (printed_block_tokens body_form)"
            using body unfolding source_printed_body_form_def by simp_all
          have outer: "printed_block_valid tab rest_form" "printed_block_ast rest_form = Body more tail"
            "printed_token_names_known tab (printed_block_tokens rest_form)"
            using rest unfolding source_printed_body_form_def by simp_all
          let ?form = "prepend_local_function spelling i ps r body_form rest_form"
          have valid: "printed_block_valid tab ?form"
            by (rule prepend_local_function_valid[OF head(1,2,3,4,6) inner(1) outer(1)])
          have names: "printed_token_names_known tab (printed_block_tokens ?form)"
            using keyword head(8,9,10) inner(3) outer(3)
            by (simp add: prepend_local_function_def printed_body_function_tokens_def
                printed_token_names_known_def list_all_append token_name_def)
          have ast: "printed_block_ast ?form = b"
            using head(5,7) inner(2) outer(2)
            by (simp add: prepend_local_function_def printed_local_function_def
                join_block_statement_def b Cons s)
          have start: "\<not> ty_starts (ty_sym '';'') (printed_block_tokens ?form)"
            by (simp add: prepend_local_function_def printed_body_function_tokens_def ty_sym_def)
          show ?thesis using valid names ast start unfolding source_printed_body_form_def by blast
        next
          case False
          obtain exp semi where s: "s = SExpr exp semi" and supported: "source_closed_control_supported exp"
            using statement ordinary False by (cases s; auto)
          have block: "block_expression exp" using supported by (rule supported_is_block)
          obtain rest after where pref: "read_prefix n tab True tokens = Some (exp,after)"
            and after: "after = (if semi then ty_sym '';'' # rest else rest)"
            and parsed_rest: "read_rust_block n tab rest = Some (Body more tail)"
            and nonlast: "\<not> semi \<Longrightarrow> Body more tail \<noteq> Body [] None"
          proof (rule source_block_statement_parts[OF less.prems(1)[unfolded fuel b Cons s] no_semi block])
            fix after rest
            assume pref: "read_prefix n tab True tokens = Some (exp,after)"
              and shape: "after = (if semi then ty_sym '';'' # rest else rest)"
              and body: "read_rust_block n tab rest = Some (Body more tail)"
              and ending: "\<not> semi \<Longrightarrow> Body more tail \<noteq> Body [] None"
            show thesis by (rule that[OF pref shape body ending])
          qed
          obtain f where form: "printed_control_valid tab f" "printed_control_ast f = exp"
            "printed_token_names_known tab (printed_control_tokens f)"
            "\<not> ty_starts (ty_sym '';'') (printed_control_tokens f)"
            and after_source: "list_all (source_token_valid tab) after"
            using closed_form[OF n pref less.prems(2) supported] by blast
          have rest_source: "list_all (source_token_valid tab) rest"
            using after_source unfolding after by (cases semi; simp)
          obtain rest_form where f: "source_printed_body_form tab rest_form (Body more tail)"
            using less.IH[OF n parsed_rest rest_source remaining] by blast
          have rest: "printed_block_valid tab rest_form" "printed_block_ast rest_form = Body more tail"
            "printed_token_names_known tab (printed_block_tokens rest_form)"
            "\<not> ty_starts (ty_sym '';'' ) (printed_block_tokens rest_form)"
            using f unfolding source_printed_body_form_def by simp_all
          let ?form = "prepend_printed_control semi f rest_form"
          have enough_rest: "\<not> semi \<Longrightarrow> printed_block_ast rest_form \<noteq> Body [] None"
            unfolding rest(2) by (rule nonlast)
          have no_leading: "\<not> semi \<Longrightarrow> \<not> ty_starts (ty_sym '';'') (printed_block_tokens rest_form)"
            by (rule rest(4))
          have valid: "printed_block_valid tab ?form"
            by (rule prepend_printed_control_valid[OF form(1) rest(1) no_leading enough_rest])
          have names: "printed_token_names_known tab (printed_block_tokens ?form)"
            using form(3) rest(3)
            by (cases semi; simp add: prepend_printed_control_def
                printed_token_names_known_def ty_sym_def list_all_append)
          have start: "\<not> ty_starts (ty_sym '';'') (printed_block_tokens ?form)"
          proof -
            have nonempty: "printed_control_tokens f \<noteq> []"
              using form(1) unfolding printed_control_valid_def by simp
            then obtain t ts where tokens: "printed_control_tokens f = t # ts"
              by (cases "printed_control_tokens f"; auto)
            show ?thesis
              using form(4) unfolding prepend_printed_control_def tokens by simp
          qed
          show ?thesis using valid names form(2) rest(2) start
            by (intro exI[of _ ?form];
               simp add: b Cons s source_printed_body_form_def prepend_printed_control_def join_block_statement_def)
        qed
      qed
    qed
  qed
qed

end

end
