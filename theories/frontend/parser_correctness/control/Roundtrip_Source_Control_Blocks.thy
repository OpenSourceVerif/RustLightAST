theory Roundtrip_Source_Control_Blocks
  imports Roundtrip_Local_Functions Roundtrip_Source_Match Roundtrip_Source_Field_Calls
    Roundtrip_Projection_Statements Roundtrip_Source_Closures Roundtrip_Expression_Prefixes
begin

context begin

lemma written_if_tokens:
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
    and cond: "source_value_argument condition"
  obtains n ys after guard rem where
    "n < fuel" "read_rust_block n tab ys = Some yes" "list_all (source_token_valid tab) ys"
    "source_argument_form tab guard condition"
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
  obtain guard where guard: "source_argument_form tab guard condition"
    and after: "list_all (source_token_valid tab) (Group Curly ys # after)"
    using read_source_value_argument[OF condition cond input_source] by blast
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

lemma written_if_let_tokens:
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

lemma invert_if_let_payload:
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

lemma read_source_condition_pattern:
  assumes read: "read_pattern n tab tokens = Some p"
    and known: "list_all (source_token_valid tab) tokens"
  shows "\<exists>f. condition_pattern_valid tab f \<and> match_pattern_ast f = p \<and>
      printed_token_names_known tab (match_pattern_tokens f)"
  using source_match_pattern_witness[OF read known]
  unfolding certified_pattern_piece_def condition_pattern_valid_def comma_pattern_piece_def by blast

lemma source_if_let_parts:
  assumes read: "read_prefix fuel tab records tokens = Some (expr_node (EIfLet pat condition yes alt),rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and cond: "source_value_argument condition"
  obtains n ys after guard p rem where
    "n < fuel" "read_rust_block n tab ys = Some yes" "list_all (source_token_valid tab) ys"
    "source_argument_form tab guard condition"
    "condition_pattern_valid tab p" "match_pattern_ast p = pat"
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
  obtain guard where guard: "source_argument_form tab guard condition"
    and after: "list_all (source_token_valid tab) (Group Curly ys # after)"
    using read_source_value_argument[OF condition cond rhs] by blast
  obtain p where p: "condition_pattern_valid tab p" "match_pattern_ast p = pat"
    "printed_token_names_known tab (match_pattern_tokens p)"
    using read_source_condition_pattern[OF pattern_read lhs] by blast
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
  "source_chain_clause c = source_value_argument (snd c)"

definition source_chain_clause_form where
  "source_chain_clause_form tab f c =
    (source_argument_form tab (snd f) (snd c) \<and> all_opt (condition_pattern_valid tab) (fst f) \<and>
     map_option match_pattern_ast (fst f) = fst c \<and>
     (case fst f of None \<Rightarrow> True | Some head \<Rightarrow>
        printed_token_names_known tab (token_name ''let'' # match_pattern_tokens head)))"

lemma read_source_if_chain_clause:
  assumes parsed: "read_if_clause n tab (read_expr k tab False 4) tokens = Some (c,rest)"
    and source: "list_all (source_token_valid tab) tokens" and form: "source_chain_clause c"
  shows "\<exists>f. source_chain_clause_form tab f c \<and> list_all (source_token_valid tab) rest"
proof -
  obtain p e where c: "c = (p,e)" by (cases c)
  have e: "source_value_argument e"
    using form unfolding c source_chain_clause_def by simp_all
  show ?thesis
  proof (cases "ty_starts (token_name ''let'') tokens")
    case False
    have p: "p = None" and parse: "read_expr k tab False 4 tokens = Some (e,rest)"
      using parsed unfolding c read_if_clause_def using False
      by (auto simp: map_option_eq_Some apfst_def split: prod.splits)+
    obtain expr where expr: "source_argument_form tab expr e" "list_all (source_token_valid tab) rest"
      using read_source_value_argument[OF parse e source] by blast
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
    have lhs_src: "list_all (source_token_valid tab) lhs" and rhs_src: "list_all (source_token_valid tab) rhs"
      using source unfolding shape payload by (simp_all add: list_all_append)
    obtain h where h: "condition_pattern_valid tab h" "match_pattern_ast h = pat"
      "printed_token_names_known tab (match_pattern_tokens h)"
      using read_source_condition_pattern[OF lhs lhs_src] by blast
    obtain expr where expr: "source_argument_form tab expr e" "list_all (source_token_valid tab) rest"
      using read_source_value_argument[OF rhs e rhs_src] by blast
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

lemma written_if_chain_tokens:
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

lemma chain_forms_match:
  assumes "list_all2 (source_chain_clause_form tab) fs clauses"
  shows "list_all (chain_clause_valid tab) fs"
    "map chain_clause_ast fs = clauses"
    "printed_token_names_known tab (printed_if_chain_tokens fs)"
proof -
  have clause:
    "chain_clause_valid tab f \<and> chain_clause_ast f = c \<and> printed_token_names_known tab (chain_clause_tokens f)"
    if "source_chain_clause_form tab f c" for f c
    using that unfolding source_chain_clause_form_def source_argument_form_def condition_argument_valid_def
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

fun source_control_block_supported and source_control_statement_supported and source_closed_control_supported
    and source_value_statement_supported and source_value_expr and source_closure_supported where
  "source_control_block_supported (Body ss tail) =
    (list_all source_control_statement_supported ss \<and>
       (case tail of None \<Rightarrow> True | Some e \<Rightarrow> source_value_expr e \<or> source_closed_control_supported e))"
| "source_control_statement_supported s =
    (source_statement_form_supported s \<or> source_value_statement_supported s \<or>
      (case s of SExpr e _ \<Rightarrow> source_closed_control_supported e
       | SLocalFn (FnDecl attrs v (FnSig i gs args ret ws) body) \<Rightarrow>
           attrs = [] \<and> v = Priv \<and>
           source_control_block_supported body
       | _ \<Rightarrow> False))"
| "source_closed_control_supported (Expr k annotation) =
    (annotation = None \<and> (case k of EWhile c b \<Rightarrow> source_value_argument c \<and> source_control_block_supported b
       | ELoop b \<Rightarrow> source_control_block_supported b
       | EBlock b \<Rightarrow> source_control_block_supported b
       | EIf c yes alt \<Rightarrow> source_value_argument c \<and> source_control_block_supported yes \<and>
           (case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)
       | EIfLet p c yes alt \<Rightarrow> source_value_argument c \<and> source_control_block_supported yes \<and>
           (case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)
       | EIfLetChain cs yes alt \<Rightarrow> list_all source_chain_clause cs \<and> source_control_block_supported yes \<and>
           (case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)
       | EMatch c arms \<Rightarrow> source_value_argument c \<and>
           list_all (\<lambda>a. case a of Arm p g r \<Rightarrow> all_opt source_value_argument g \<and>
               (source_value_argument r \<or> source_closed_control_supported r)) arms
       | _ \<Rightarrow> False))"

| "source_value_statement_supported s =
    (case s of
      SReturn (Some e) \<Rightarrow> (source_value_expr e \<or> source_closed_control_supported e)
    | SLet p t (Some e) \<Rightarrow> (source_value_expr e \<or> source_closed_control_supported e)
    | SExpr e semi \<Rightarrow> semi \<and> (source_projection_expr e \<or> source_simple_call e \<or> source_struct_expr e \<or>
        source_generic_path_value e \<or> source_nested_infix e)
    | _ \<Rightarrow> False)"

| "source_value_expr e =
    (source_projection_expr e \<or> source_simple_cast e \<or> source_simple_call e \<or> source_named_field_call e \<or> source_struct_expr e \<or> source_closure_supported e \<or> source_generic_path_value e \<or> source_nested_infix e)"
| "source_closure_supported e =
     (case e of Expr (EClosure _ params ret body) None \<Rightarrow>
        ((ret = None \<and> source_value_argument body) \<or>
          (source_closed_control_supported body \<and> (ret \<noteq> None \<longrightarrow> (\<exists>blk. body = expr_node (EBlock blk)))))
      | _ \<Rightarrow> False)"

declare source_value_statement_supported.simps source_value_expr.simps source_closure_supported.simps [simp del]

private lemma supported_is_block:
  "source_closed_control_supported e \<Longrightarrow> block_expression e"
  by (cases e; simp split: ekind.splits)

definition source_printed_body_form where
  "source_printed_body_form tab form b =
    (printed_block_valid tab form \<and> printed_block_ast form = b \<and>
       printed_token_names_known tab (printed_block_tokens form) \<and>
       \<not> ty_starts (ty_sym '';'' ) (printed_block_tokens form))"


private lemma source_cast_body_form:
  assumes read: "read_expr n tab True 0 ts = Some (e,[])"
    and cast: "source_simple_cast e" and tokens: "list_all (source_token_valid tab) ts"
  shows "\<exists>form. source_printed_body_form tab form (Body [] (Some e)) \<and>
     ty_sym '';'' \<notin> set (printed_block_tokens form)"
proof -
  obtain f tf where form: "source_cast_form tab f tf e"
    using read_source_cast_expression_form[OF read cast tokens]
    by blast
  obtain x t where e: "e = expr_node (ECast x t)"
    and x: "expression_form tab f x" and t: "compound_type_valid tab tf" "compound_type_ast tf = t"
    and word: "source_token_valid tab (Atom NameTok ''as'')"
    using form unfolding source_cast_form_def by blast
  have valid: "binary_tree_valid tab f" and ast: "binary_ast f = x"
    and lhs: "printed_token_names_known tab (binary_tokens cast_precedence f)"
    using x unfolding expression_form_def binary_tokens_know_context[of tab cast_precedence f] by simp_all
  let ?ts = "cast_expression_tokens f tf"
  let ?body = "printed_expression_tail e (cast_expression_text f tf) ?ts (cast_expression_steps f tf)"
  have body: "printed_block_valid tab ?body"
    using cast_block_tail_valid[OF valid t(1)] unfolding e ast t(2) .
  have word_names: "printed_token_names_known tab [Atom NameTok ''as'']"
    using word by (simp add: source_token_valid_def printed_token_names_known_def)
  have names: "printed_token_names_known tab ?ts"
    using lhs word_names compound_type_names_known[OF t(1)]
    by (simp add: cast_expression_tokens_def printed_token_names_known_def list_all_append)
  have "\<not> ty_starts (ty_sym '';'') ?ts"
  proof -
    have head: "expression_tail_tokens ?ts"
      unfolding cast_expression_tokens_def by (rule binary_cast_tail_tokens[OF valid])
    have "ty_same_atom (ty_sym '';'') tok \<Longrightarrow> tok = ty_sym '';''" for tok
      by (cases tok; simp add: ty_sym_def)
    with head show ?thesis unfolding expression_tail_tokens_def by (cases ?ts; auto)
  qed
  note head_clean = this
  have clean: "ty_sym '';'' \<notin> set ?ts"
    using expression_no_semicolons[of cast_precedence f]
      compound_type_no_top_level_separator[OF t(1), of "'';''"]
    by (simp add: cast_expression_tokens_def ty_sym_def)
  show ?thesis using body names head_clean clean exI[of _ ?body]
    by (auto simp: source_printed_body_form_def printed_expression_tail_def)
qed




private lemma source_call_body_form:
  assumes read: "read_expr n tab True 0 ts = Some (e,[])"
    and scope: "source_simple_call e" and tokens: "list_all (source_token_valid tab) ts"
  shows "\<exists>form. source_printed_body_form tab form (Body [] (Some e)) \<and>
     ty_sym '';'' \<notin> set (printed_block_tokens form)"
proof -
  obtain f fs where form: "source_call_form tab f fs e"
    using read_source_call_expression_form[OF read scope tokens]
    by blast
  have scope: "binary_tree_valid tab f" "list_all (binary_tree_valid tab) fs"
    and e: "e = expr_node (call_node tab (binary_ast f) (map binary_ast fs))"
    using form unfolding source_call_form_def by (auto simp: list_all_iff)
  have head_names: "printed_token_names_known tab (binary_tokens postfix_precedence f)"
    using form unfolding source_call_form_def binary_tokens_know_context[of tab postfix_precedence f] by simp
  have all_names: "list_all (\<lambda>a. printed_token_names_known tab (binary_tokens 0 a)) fs"
    using form unfolding source_call_form_def by (auto simp: list_all_iff)
  have args_names: "printed_token_names_known tab (call_argument_tokens fs)"
    using all_names unfolding call_argument_tokens_def
    by (induction fs; simp add: printed_token_names_known_def list_all_append ty_sym_def)
  let ?ts = "binary_call_tokens f fs"
  let ?body = "printed_expression_tail e (binary_call_text f fs) ?ts (binary_call_steps f fs)"
  have body: "printed_block_valid tab ?body"
    using binary_call_tail_valid[OF scope] unfolding e .
  have names: "printed_token_names_known tab ?ts"
    using head_names args_names by (simp add: binary_call_tokens_def printed_token_names_known_def list_all_append)
  have head: "expression_tail_tokens ?ts"
    unfolding binary_call_tokens_def by (rule binary_receiver_tail_tokens[OF scope(1)])
  have "ty_same_atom (ty_sym '';'') tok \<Longrightarrow> tok = ty_sym '';''" for tok
    by (cases tok; simp add: ty_sym_def)
  with head have "\<not> ty_starts (ty_sym '';'') ?ts"
    unfolding expression_tail_tokens_def by (cases ?ts; auto)
  note head_clean = this
  have clean: "ty_sym '';'' \<notin> set ?ts"
    using expression_no_semicolons[of postfix_precedence f]
    by (simp add: binary_call_tokens_def ty_sym_def)
  show ?thesis using body names head_clean clean exI[of _ ?body]
    by (auto simp: source_printed_body_form_def printed_expression_tail_def)
qed



private lemma source_projection_tail_certificate:
  assumes form: "source_projection_form tab f ops e"
  shows "\<exists>body. source_printed_body_form tab body (Body [] (Some e)) \<and>
    ty_sym '';'' \<notin> set (printed_block_tokens body)"
proof -
  have base: "binary_tree_valid tab f" and names: "printed_token_names_known tab (binary_tokens 0 f)"
    and e: "program_ast tab f ops = e"
    using form unfolding source_projection_form_def by simp_all
  show ?thesis
  proof (cases ops)
    case Nil
    have body: "binary_block_valid tab [] (Some f)" using base by (simp add: binary_block_valid_def)
    have ast: "binary_ast f = e" using e unfolding Nil program_ast_def by simp
    have clean: "ty_sym '';'' \<notin> set (binary_block_tokens [] (Some f))"
      using expression_no_semicolons[of 0 f] by (simp add: binary_block_tokens_simps)
    show ?thesis using ordinary_printed_block_valid[OF body] binary_block_not_semicolon[OF body] ast names clean
      by (intro exI[of _ "ordinary_printed_block [] (Some f)"];
          simp add: source_printed_body_form_def ordinary_printed_block_def binary_block_ast_def)
  next
    case (Cons op more)
    have ops: "list_all (operation_valid tab) ops"
      and known: "list_all (printed_token_names_known tab \<circ> postfix_segment_tokens \<circ> operation_segment tab) ops"
      and receiver: "projection_receivers tab (binary_ast f) ops"
      using form unfolding source_projection_form_def by simp_all
    have nonempty: "ops \<noteq> []" by (simp add: Cons)
    let ?ts = "program_tokens tab f ops"
    let ?form = "printed_expression_tail e (program_text f ops) ?ts (program_steps f ops)"
    have ready: "postfix_chain_ready (binary_ast f) (map (operation_segment tab) ops) []"
      by (rule projection_program_received[OF receiver])
    have body: "printed_block_valid tab ?form"
      using projection_program_tail_valid[OF base ops receiver nonempty ready] unfolding e .
    have tail: "printed_token_names_known tab (postfix_chain_tokens (map (operation_segment tab) ops))"
      using known unfolding postfix_chain_tokens_def
      by (induction ops; simp add: printed_token_names_known_def list_all_append)
    have lhs: "printed_token_names_known tab (binary_tokens postfix_precedence f)"
      using names by (simp only: binary_tokens_know_context[of tab postfix_precedence f])
    have names: "printed_token_names_known tab ?ts"
      using lhs tail by (simp add: program_tokens_def printed_token_names_known_def list_all_append)
    have head: "expression_tail_tokens ?ts"
      unfolding program_tokens_def by (rule binary_receiver_tail_tokens[OF base])
    have "ty_same_atom (ty_sym '';'') tok \<Longrightarrow> tok = ty_sym '';''" for tok
      by (cases tok; simp add: ty_sym_def)
    with head have "\<not> ty_starts (ty_sym '';'') ?ts"
      unfolding expression_tail_tokens_def by (cases ?ts; auto)
    moreover have "ty_sym '';'' \<notin> set ?ts" by (rule program_tokens_no_semicolon)
    ultimately show ?thesis using body names exI[of _ ?form]
      by (auto simp: source_printed_body_form_def printed_expression_tail_def)
  qed
qed

private lemma source_named_call_body_form:
  assumes read: "read_expr n tab True 0 ts = Some (e,[])"
    and scope: "source_named_field_call e" and tokens: "list_all (source_token_valid tab) ts"
  shows "\<exists>form. source_printed_body_form tab form (Body [] (Some e)) \<and>
     ty_sym '';'' \<notin> set (printed_block_tokens form)"
proof -
  obtain f m args where form: "source_field_call_form tab f m args e"
    using read_source_field_call_expression[OF read scope tokens] by blast
  obtain name label where m: "m = WrittenMember name label"
    and valid: "binary_tree_valid tab f" and lhs: "printed_token_names_known tab (binary_tokens 0 f)"
    and field: "canonical_member_valid tab (binary_ast f) (WrittenMember name label)"
    and args: "list_all (\<lambda>a. binary_tree_valid tab a \<and> printed_token_names_known tab (binary_tokens 0 a)) args"
    and e: "e = expr_node (ECall (expr_node (EField (binary_ast f) (NamedField label))) [] (map binary_ast args))"
    using form unfolding source_field_call_form_def by blast
  let ?ts = "named_field_call_tokens f m args"
  let ?form = "printed_expression_tail e (named_field_call_text f m args) ?ts (named_field_call_steps f args)"
  have valid_args: "list_all (binary_tree_valid tab) args" using args by (auto simp: list_all_iff)
  have body: "printed_block_valid tab ?form"
    using named_field_call_tail_valid[OF valid field valid_args] unfolding e m .
  have key: "printed_token_names_known tab [canonical_member_tok m]" using field unfolding m
    by (auto simp: printed_token_names_known_def decl_name_def ty_ident_def)
  have recv: "printed_token_names_known tab (binary_tokens postfix_precedence f)"
    using lhs by (simp only: binary_tokens_know_context[of tab postfix_precedence f])
  have arguments: "printed_token_names_known tab (call_argument_tokens args)"
    using args unfolding call_argument_tokens_def
    by (induction args; simp add: printed_token_names_known_def list_all_append ty_sym_def)
  have names: "printed_token_names_known tab ?ts"
    using recv key arguments by (simp add: named_field_call_tokens_def binary_field_tokens_def
      printed_token_names_known_def list_all_append ty_sym_def)
  have semicolon: "\<not> ty_starts (ty_sym '';'') ?ts"
    by (simp add: named_field_call_tokens_def ty_sym_def)
  have clean: "ty_sym '';'' \<notin> set ?ts"
    unfolding named_field_call_tokens_def by (simp add: ty_sym_def)
  show ?thesis using body names semicolon clean exI[of _ ?form]
    by (auto simp: source_printed_body_form_def printed_expression_tail_def)
qed

private lemma source_empty_closure_form:
  assumes e: "e = expr_node (EClosure moved [] (map_option compound_type_ast t) body)"
    and valid: "closure_result_valid tab t b" and ast: "argument_ast b = body"
    and known: "printed_token_names_known tab (closure_result_tokens t b)"
    and safe: "ty_sym '';'' \<notin> set (closure_result_tokens t b)"
    and move: "printed_token_names_known tab (parameter_closure_prefix moved)"
  shows "\<exists>f. source_printed_body_form tab f (Body [] (Some e)) \<and>
     ty_sym '';'' \<notin> set (printed_block_tokens f)"
proof -
  have head: "printed_token_names_known tab (closure_head_tokens moved)" using move
    by (cases moved; simp add: closure_head_tokens_def parameter_closure_prefix_def printed_token_names_known_def ty_sym_def)
  let ?form = "printed_expression_tail e (closure_head_text moved @ closure_result_text t b)
    (closure_tail_tokens moved t b) (closure_head_steps moved + closure_result_steps t b)"
  have form: "printed_block_valid tab ?form"
    using empty_closure_tail_valid[OF valid, of moved] unfolding ast e .
  have names: "printed_token_names_known tab (closure_tail_tokens moved t b)"
    using head known by (simp add: closure_tail_tokens_def printed_token_names_known_def list_all_append)
  have clean: "ty_sym '';'' \<notin> set (closure_tail_tokens moved t b)"
    using safe
    by (cases moved; simp add: closure_tail_tokens_def closure_head_tokens_def token_name_def ty_sym_def)
  have start: "\<not> ty_starts (ty_sym '';'') (closure_tail_tokens moved t b)"
    by (cases moved; simp add: closure_tail_tokens_def closure_head_tokens_def token_name_def ty_sym_def)
  show ?thesis using form names clean start
    by (intro exI[of _ ?form]; simp add: source_printed_body_form_def printed_expression_tail_def)
qed

private lemma source_struct_body_form:
  assumes read: "read_expr n tab True 0 ts = Some (e,[])"
    and source: "list_all (source_token_valid tab) ts" and shape: "source_struct_expr e"
  shows "\<exists>form. source_printed_body_form tab form (Body [] (Some e)) \<and>
    ty_sym '';'' \<notin> set (printed_block_tokens form)"
proof -
  obtain p fs where p: "plain_path_valid tab p" and fs: "list_all (struct_field_source_form tab) fs"
    and e: "struct_expr_ast p fs = e" using read_source_struct_expr[OF read source shape] by blast
  let ?ts = "struct_expr_tokens p fs"
  let ?form = "printed_expression_tail e (struct_expr_text p fs) ?ts (struct_expr_steps p fs)"
  have fields: "list_all (struct_field_valid tab) fs"
    using fs by (auto simp: struct_field_source_form_def list_all_iff)
  have valid: "printed_block_valid tab ?form" using printed_struct_expr_tail_valid[OF p fields] unfolding e .
  have names: "printed_token_names_known tab ?ts" by (rule source_struct_printed_names[OF p fs])
  have head: "expression_tail_tokens ?ts" by (rule struct_expr_statement_tokens[OF p])
  have same: "ty_same_atom (ty_sym '';'') tok \<Longrightarrow> tok = ty_sym '';''" for tok
    by (cases tok; simp add: ty_sym_def)
  have front: "\<not> ty_starts (ty_sym '';'') ?ts"
    using head unfolding expression_tail_tokens_def by (cases ?ts; auto dest: same)
  have no_separator: "ty_sym '';'' \<notin> set (written_path_tokens ns)" for ns
    by (induction ns; simp add: ty_sym_def)
  have clear: "ty_sym '';'' \<notin> set ?ts"
    unfolding struct_expr_tokens_def by (cases p; simp_all add: no_separator[unfolded ty_sym_def] ty_sym_def)
  show ?thesis using valid names front clear
    by (intro exI[of _ ?form]; simp add: source_printed_body_form_def printed_expression_tail_def)
qed

private lemma source_nonempty_closure_form:
  assumes hs: "list_all (\<lambda>h. closure_param_valid tab h \<and>
      printed_token_names_known tab (closure_param_tokens h)) hs" "hs \<noteq> []"
    and b: "closure_result_valid tab t b" "printed_token_names_known tab (closure_result_tokens t b)"
      "ty_sym '';'' \<notin> set (closure_result_tokens t b)"
    and e: "parameter_closure_ast moved hs t b = e" and moved: "printed_token_names_known tab (parameter_closure_prefix moved)"
  shows "\<exists>form. source_printed_body_form tab form (Body [] (Some e)) \<and>
    ty_sym '';'' \<notin> set (printed_block_tokens form)"
proof -
  let ?ts = "parameter_closure_tokens moved hs t b"
  let ?form = "printed_expression_tail e (parameter_closure_text moved hs t b) ?ts (parameter_closure_steps moved hs t b)"
  have hs_valid: "list_all (closure_param_valid tab) hs" using hs(1) by (auto simp: list_all_iff)
  have valid: "printed_block_valid tab ?form" using parameter_closure_tail_valid[where moved=moved, OF b(1) hs_valid hs(2)] unfolding e .
  have hs_names: "list_all (\<lambda>h. printed_token_names_known tab (closure_param_tokens h)) hs"
    using hs(1) by (auto simp: list_all_iff)
  have binder_names: "printed_token_names_known tab (closure_parameters_tokens hs)"
    using hs_names unfolding closure_parameters_tokens_def
    by (induction hs; simp add: printed_token_names_known_def list_all_append ty_sym_def)
  have names: "printed_token_names_known tab ?ts"
    using moved binder_names b(2) by (simp add: parameter_closure_tokens_def
        printed_token_names_known_def list_all_append ty_sym_def)
  have start: "\<not> ty_starts (ty_sym '';'') ?ts"
    by (cases moved; simp add: parameter_closure_tokens_def parameter_closure_prefix_def ty_sym_def token_name_def)
  have args_clear: "Atom PunctTok '';'' \<notin> set (closure_parameters_tokens hs)"
    using closure_parameters_clean(2)[OF hs_valid] by (simp add: ty_sym_def)
  have body_clear: "Atom PunctTok '';'' \<notin> set (closure_result_tokens t b)"
    using b(3) by (simp add: ty_sym_def)
  have clear: "ty_sym '';'' \<notin> set ?ts" using args_clear body_clear
    by (cases moved; simp add: parameter_closure_tokens_def parameter_closure_prefix_def ty_sym_def token_name_def)
  show ?thesis using valid names start clear
    by (intro exI[of _ ?form]; simp add: source_printed_body_form_def printed_expression_tail_def)
qed

private lemma source_generic_path_body_form:
  assumes read: "read_expr n tab True 0 ts = Some (e,[])"
    and source: "list_all (source_token_valid tab) ts" and scope: "source_generic_path_value e"
  shows "\<exists>f. source_printed_body_form tab f (Body [] (Some e)) \<and>
    ty_sym '';'' \<notin> set (printed_block_tokens f)"
proof -
  obtain p fs m where p: "plain_path_valid tab p" and fs: "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
    and m: "generic_path_member_valid tab m" and ast: "generic_path_value_ast tab p fs m = e"
    using read_source_generic_path_value[OF read scope source] by blast
  let ?ts = "generic_path_value_tokens p fs m"
  let ?form = "printed_expression_tail e (generic_path_value_text p fs m) ?ts (generic_path_value_steps p fs m)"
  have valid: "printed_block_valid tab ?form" using generic_path_value_tail_valid[OF p fs m] unfolding ast .
  have start: "\<not> ty_starts (ty_sym '';'') ?ts"
    using generic_path_value_token_head[OF p, of fs m] unfolding expression_tail_tokens_def
    by (cases ?ts; auto simp: ty_sym_def elim: ty_same_atom.elims)
  show ?thesis
    using valid generic_path_value_names[OF p fs(1) m] start generic_path_value_no_semicolon[OF fs(2), of p m]
    by (intro exI[of _ ?form]; simp add: source_printed_body_form_def printed_expression_tail_def)
qed

private lemma read_source_mixed_body_form:
  assumes read: "read_expr n tab True 0 ts = Some (e,[])"
    and source: "list_all (source_token_valid tab) ts" and shape: "source_nested_infix e"
  shows "\<exists>form. source_printed_body_form tab form (Body [] (Some e)) \<and>
    ty_sym '';'' \<notin> set (printed_block_tokens form)"
proof -
  have form: "infix_witness tab e"
    using read_infix_witness[OF read disjI2[OF shape] source] by blast
  obtain form where valid: "printed_block_valid tab form"
    and ast: "printed_block_ast form = Body [] (Some e)"
    and names: "printed_token_names_known tab (printed_block_tokens form)"
    and clean: "ty_sym '';'' \<notin> set (printed_block_tokens form)"
    and first: "\<not> ty_starts (ty_sym '';'') (printed_block_tokens form)"
    by (rule infix_source_certificate[OF form])
  show ?thesis using valid ast names clean first unfolding source_printed_body_form_def by blast
qed

private lemma source_closure_body_form:
  assumes read: "read_expr n tab True 0 ts = Some (e,[])"
    and source: "list_all (source_token_valid tab) ts" and scope: "source_closure_supported e"
    and render: "\<And>k input body after. k < n \<Longrightarrow> read_expr k tab True 0 input = Some (body,after) \<Longrightarrow>
         list_all (source_token_valid tab) input \<Longrightarrow> source_closed_control_supported body \<Longrightarrow>
         \<exists>b. printed_argument_valid tab b \<and> argument_ast b = body \<and>
           printed_token_names_known tab (argument_tokens b) \<and> ty_sym '';'' \<notin> set (argument_tokens b) \<and>
           ((\<exists>blk. body = expr_node (EBlock blk)) \<longrightarrow> (\<exists>ts. argument_tokens b = [Group Curly ts]))"
  shows "\<exists>f. source_printed_body_form tab f (Body [] (Some e)) \<and>
     ty_sym '';'' \<notin> set (printed_block_tokens f)"
proof -
  obtain moved params ret body where e: "e = expr_node (EClosure moved params ret body)"
    and body: "(ret = None \<and> source_value_argument body) \<or>
        (source_closed_control_supported body \<and> (ret \<noteq> None \<longrightarrow> (\<exists>blk. body = expr_node (EBlock blk))))"
    using scope unfolding source_closure_supported.simps
    by (auto simp: expr_node_def split: expr.splits ekind.splits option.splits)
  obtain hs t k input after where k: "k < n"
    and t: "all_opt (compound_type_valid tab) t" "map_option compound_type_ast t = ret"
    and hs: "list_all (\<lambda>h. closure_param_valid tab h \<and> printed_token_names_known tab (closure_param_tokens h)) hs"
      "closure_parameters_ast hs = params"
    and move: "printed_token_names_known tab (parameter_closure_prefix moved)"
    and inner: "read_expr k tab True 0 input = Some (body,after)" "list_all (source_token_valid tab) input"
    using read_source_closure_parts[OF read source e] by blast
  have raw: "\<exists>b. closure_result_valid tab t b \<and> argument_ast b = body \<and>
           printed_token_names_known tab (argument_tokens b) \<and> ty_sym '';'' \<notin> set (argument_tokens b)"
  proof (cases "ret = None \<and> source_value_argument body")
    case True
    have none: "t = None" using True t(2) by (cases t; simp_all)
    show ?thesis using read_source_value_argument[OF inner(1) True[THEN conjunct2] inner(2)]
      unfolding source_argument_form_def closure_result_valid_def none by (simp add: all_opt_def; blast)
  next
    case False
    have control: "source_closed_control_supported body" using body False by blast
    have shape: "t \<noteq> None \<Longrightarrow> \<exists>blk. body = expr_node (EBlock blk)"
      using body False t(2) by (cases t; auto)
    obtain arg where arg: "printed_argument_valid tab arg" "argument_ast arg = body"
      "printed_token_names_known tab (argument_tokens arg)" "ty_sym '';'' \<notin> set (argument_tokens arg)"
      and curly: "(\<exists>blk. body = expr_node (EBlock blk)) \<longrightarrow> (\<exists>ts. argument_tokens arg = [Group Curly ts])"
      using render[OF k inner control] by (elim exE conjE; blast)
    have result: "t \<noteq> None \<Longrightarrow> \<exists>ts. argument_tokens arg = [Group Curly ts]"
      by (rule mp[OF curly]; rule shape; assumption)
    have ready: "closure_result_valid tab t arg"
      unfolding closure_result_valid_def by (intro conjI arg(1) t(1) impI; rule result; assumption)
    show ?thesis by (intro exI[of _ arg] conjI ready arg)
  qed
  obtain b where b: "closure_result_valid tab t b" "argument_ast b = body"
      "printed_token_names_known tab (argument_tokens b)" "ty_sym '';'' \<notin> set (argument_tokens b)"
    using raw by blast
  have names: "printed_token_names_known tab (closure_result_tokens t b)"
    and safe: "ty_sym '';'' \<notin> set (closure_result_tokens t b)"
  proof -
    have ok: "compound_type_valid tab r" if "t = Some r" for r using that t(1) by (simp add: all_opt_def)
    show "printed_token_names_known tab (closure_result_tokens t b)"
    proof (cases t)
      case None
      then show ?thesis using b(3) by (simp add: closure_result_tokens_def)
    next
      case (Some r)
      show ?thesis using b(3) compound_type_names_known[OF ok[OF Some]]
        by (simp add: Some closure_result_tokens_def printed_token_names_known_def list_all_append ty_sym_def)
    qed
    show "ty_sym '';'' \<notin> set (closure_result_tokens t b)"
    proof (cases t)
      case None
      then show ?thesis using b(4) by (simp add: closure_result_tokens_def)
    next
      case (Some r)
      show ?thesis using b(4) compound_type_no_top_level_separator[OF ok[OF Some], of "'';''"]
        by (simp add: Some closure_result_tokens_def ty_sym_def)
    qed
  qed
  show ?thesis
  proof (cases "hs = []")
    case True
    have empty: "params = []" using hs(2) True by (simp add: closure_parameters_ast_def)
    show ?thesis by (rule source_empty_closure_form[OF e[unfolded empty t(2)[symmetric]] b(1,2) names safe move])
  next
    case False
    have eq: "parameter_closure_ast moved hs t b = e"
      using hs(2) b(2) t(2) by (simp add: e parameter_closure_ast_def)
    show ?thesis by (rule source_nonempty_closure_form[OF hs(1) False b(1) names safe eq move])
  qed
qed

private lemma read_source_value_form:
  assumes read: "read_expr n tab True 0 ts = Some (e,[])"
    and source: "list_all (source_token_valid tab) ts"
    and supported: "source_value_expr e"
    and render: "\<And>k input body after. k < n \<Longrightarrow> read_expr k tab True 0 input = Some (body,after) \<Longrightarrow>
         list_all (source_token_valid tab) input \<Longrightarrow> source_closed_control_supported body \<Longrightarrow>
         \<exists>b. printed_argument_valid tab b \<and> argument_ast b = body \<and>
           printed_token_names_known tab (argument_tokens b) \<and> ty_sym '';'' \<notin> set (argument_tokens b) \<and>
           ((\<exists>blk. body = expr_node (EBlock blk)) \<longrightarrow> (\<exists>ts. argument_tokens b = [Group Curly ts]))"
  shows "\<exists>body. source_printed_body_form tab body (Body [] (Some e)) \<and>
    ty_sym '';'' \<notin> set (printed_block_tokens body)"
  using supported unfolding source_value_expr.simps
proof (elim disjE)
  assume "source_projection_expr e"
  then obtain f ops where f: "source_projection_form tab f ops e"
    using read_source_projection_program[OF read _ source] by blast
  show ?thesis by (rule source_projection_tail_certificate[OF f])
next
  assume "source_simple_cast e"
  then show ?thesis by (rule source_cast_body_form[OF read _ source])
next
  assume "source_simple_call e"
  then show ?thesis by (rule source_call_body_form[OF read _ source])
next
  assume "source_named_field_call e"
  then show ?thesis by (rule source_named_call_body_form[OF read _ source])
next
  assume "source_struct_expr e"
  then show ?thesis by (rule source_struct_body_form[OF read source])
next
  assume closure: "source_closure_supported e"
  show ?thesis by (rule source_closure_body_form[OF read source closure render])
next
  assume "source_generic_path_value e"
  then show ?thesis by (rule source_generic_path_body_form[OF read source])
next
  assume "source_nested_infix e"
  then show ?thesis by (rule read_source_mixed_body_form[OF read source])
qed

lemma inserted_statement:
  "(case b of Body xs rest \<Rightarrow> Body (s # xs) rest) = Body (first # ss) tail \<Longrightarrow> s = first"
  by (cases b; simp)


private lemma statement_keyword_origin:
  assumes read: "read_rust_block (Suc n) tab ts = Some (Body (s # ss) tail)"
    and leading: "\<not> ty_starts (ty_sym '';'') ts"
  obtains t rest where "ts = t # rest"
    "\<And>e. s = SReturn e \<Longrightarrow> t = token_name ''return''"
    "\<And>p a e. s = SLet p a e \<Longrightarrow> t = token_name ''let''"
    "\<And>e. s = SExpr e True \<Longrightarrow>
      \<exists>remaining. read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ts = Some (e,remaining) \<and>
        read_rust_block n tab (tl remaining) = Some (Body ss tail)"
proof -
  obtain t rest where ts: "ts = t # rest" using read
    by (cases ts; simp del: read_rust_block.simps add: read_rust_block.simps(2))
  have semi: "t \<noteq> ty_sym '';''"
    using leading unfolding ts by (cases t; auto simp: ty_sym_def)
  let ?result = "Some (Body (s # ss) tail)"
  let ?add = "\<lambda>st. map_option (\<lambda>body. case body of Body xs r \<Rightarrow> Body (st # xs) r)"
  have first: "s = st" if added: "?add st result = ?result" for st result
    using added by (auto simp: map_option_eq_Some dest: inserted_statement)
  consider (Binding) "t = token_name ''let''"
    | (Returned) "t = token_name ''return''"
    | (Other) "t \<noteq> token_name ''let''" "t \<noteq> token_name ''return''"
    by blast
  then show thesis
  proof cases
    case Binding
    have shape: "\<exists>pat anno init. s = SLet pat anno init"
    proof (rule ordinary_let_parts[OF read[unfolded ts Binding]])
      fix binding stop later lhs rhs pats anno pat ty init tail_ss
      assume "s # ss = SLet pat ty init # tail_ss"
      then show ?thesis by simp
    qed
    show thesis by (rule that[OF ts]; use shape Binding in auto)
  next
    case Returned
    have shape: "\<exists>e. s = SReturn e"
    proof (rule ordinary_return_parts[OF read[unfolded ts Returned]])
      fix used stop e tail_ss
      assume "s # ss = SReturn e # tail_ss"
      then show ?thesis by simp
    qed
    show thesis by (rule that[OF ts]; use shape Returned in auto)
  next
    case Other
    consider (Transfer) "t = token_name ''break'' \<or> t = token_name ''continue''"
      | (Local) "t \<noteq> token_name ''break''" "t \<noteq> token_name ''continue''" "t = token_name ''fn''"
      | (Expression) "t \<noteq> token_name ''break''" "t \<noteq> token_name ''continue''" "t \<noteq> token_name ''fn''"
      by blast
    then have just: "(\<forall>e. s \<noteq> SReturn e) \<and> (\<forall>p a e. s \<noteq> SLet p a e)
      \<and> (\<forall>e. s = SExpr e True \<longrightarrow> (\<exists>after. read_statement_expr
         (read_prefix n tab True) (read_suffix n tab True 0) ts = Some (e,after) \<and>
         read_rust_block n tab (tl after) = Some (Body ss tail)))"
    proof cases
      case Transfer
      let ?st = "if t = token_name ''break'' then SBreak else SContinue"
      let ?until = "if rest = [] then Some [] else after_token (ty_sym '';'') rest"
      have expr: "(?until \<bind> (\<lambda>after. ?add ?st (read_rust_block n tab after))) = ?result"
        using read[unfolded ts]
        by (subst (asm) read_rust_block.simps(2); simp only: Let_def list.case if_not_P[OF semi]
              if_not_P[OF Other(1)] if_not_P[OF Other(2)] if_P[OF Transfer])
      obtain after where "?add ?st (read_rust_block n tab after) = ?result"
        using expr by (auto simp: Option.bind_eq_Some_conv)
      from first[OF this] show ?thesis by (auto split: if_splits)
    next
      case Local
      have sep: "\<not> (t = token_name ''break'' \<or> t = token_name ''continue'')" using Local by simp
      have expr: "(read_fn_sig (ty_fuel ts) tab rest \<bind> (\<lambda>(sig, after).
        take_block after \<bind> (\<lambda>(inner, more). read_rust_block n tab inner \<bind>
          (\<lambda>b. ?add (SLocalFn (FnDecl [] Priv sig b)) (read_rust_block n tab more))))) = ?result"
        using read[unfolded ts] unfolding ts
        by (subst (asm) read_rust_block.simps(2); simp only: Let_def list.case if_not_P[OF semi]
              if_not_P[OF Other(1)] if_not_P[OF Other(2)] if_not_P[OF sep] if_P[OF Local(3)])
      obtain sig b more where "?add (SLocalFn (FnDecl [] Priv sig b)) (read_rust_block n tab more) = ?result"
        using expr by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
      from first[OF this] show ?thesis by auto
    next
      case Expression
      have sep: "\<not> (t = token_name ''break'' \<or> t = token_name ''continue'')" using Expression by simp
      let ?read = "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ts"
      let ?result_for = "\<lambda>e after. if after = [] then Some (Body [] (Some e))
         else if ty_starts (ty_sym '';'') after then ?add (SExpr e True) (read_rust_block n tab (tl after))
         else if block_expression e then ?add (SExpr e False) (read_rust_block n tab after) else assertion_block (read_rust_block n tab) ts"
      have expr: "(?read \<bind> (\<lambda>(e,after). ?result_for e after)) = ?result"
        using read[unfolded ts] unfolding ts
        by (subst (asm) read_rust_block.simps(2); simp only: Let_def list.case if_not_P[OF semi]
              if_not_P[OF Other(1)] if_not_P[OF Other(2)] if_not_P[OF sep] if_not_P[OF Expression(3)])
      obtain e after where parsed: "?read = Some (e,after)" and res: "?result_for e after = ?result"
        using expr by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
      show ?thesis
      proof (cases "after = []")
        case True
        then show ?thesis using res by simp
      next
        case False
        note nonempty = False
        show ?thesis
        proof (cases "ty_starts (ty_sym '';'') after")
          case True
          have added: "?add (SExpr e True) (read_rust_block n tab (tl after)) = ?result"
            using res nonempty True by simp
          obtain more where more: "read_rust_block n tab (tl after) = Some more"
            using added by (auto simp: map_option_eq_Some)
          obtain xs result where block: "more = Body xs result" by (cases more; auto)
          have first: "s = SExpr e True" and remainder: "read_rust_block n tab (tl after) = Some (Body ss tail)"
            using added more unfolding block by simp_all
          show ?thesis using first parsed remainder by blast
        next
          case False
          note no_semi = False
          show ?thesis
          proof (cases "block_expression e")
            case False
            then have "assertion_block (read_rust_block n tab) ts = ?result"
              using res nonempty no_semi by simp
            then show ?thesis by auto
          next
            case True
            then have added: "?add (SExpr e False) (read_rust_block n tab after) = ?result"
              using res nonempty no_semi by simp
            show ?thesis using first[OF added] True by simp
          qed
        qed
      qed
    qed
    show thesis by (rule that[OF ts]; use just in blast)
  qed
qed


private lemma read_source_nonblock_statement:
  assumes read: "read_rust_block (Suc n) tab ts = Some (Body (SExpr e True # ss) tail)"
    and leading: "\<not> ty_starts (ty_sym '';'') ts" and nonblock: "\<not> block_expression e"
  obtains remaining where "read_expr (Suc n) tab True 0 ts = Some (e,remaining)"
    "read_rust_block n tab (tl remaining) = Some (Body ss tail)"
proof -
  obtain remaining where head: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ts =
        Some (e,remaining)" and more: "read_rust_block n tab (tl remaining) = Some (Body ss tail)"
  proof (rule statement_keyword_origin[OF read leading])
    fix t toks
    assume expr: "\<And>v. SExpr e True = SExpr v True \<Longrightarrow>
      \<exists>r. read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ts = Some (v,r) \<and>
             read_rust_block n tab (tl r) = Some (Body ss tail)"
    from expr[OF refl] show thesis using that by blast
  qed
  have expression: "read_expr (Suc n) tab True 0 ts = Some (e,remaining)"
    by (rule nonblock_statement_reads_as_expression[OF head nonblock])
  show thesis by (rule that[OF expression more])
qed

private lemma read_source_projection_statement:
  assumes read: "read_rust_block (Suc n) tab ts = Some (Body (SExpr e True # ss) tail)"
    and source: "list_all (source_token_valid tab) ts"
    and leading: "\<not> ty_starts (ty_sym '';'') ts"
    and projected: "source_projection_expr e"
  obtains base ops rest where "source_projection_form tab base ops e"
    "read_rust_block n tab rest = Some (Body ss tail)"
    "list_all (source_token_valid tab) rest"
proof -
  have nonblock: "\<not> block_expression e" using projected by (cases e; simp split: ekind.splits)
  obtain remaining where expression: "read_expr (Suc n) tab True 0 ts = Some (e,remaining)"
    and more: "read_rust_block n tab (tl remaining) = Some (Body ss tail)"
    by (rule read_source_nonblock_statement[OF read leading nonblock])
  obtain base ops where form: "source_projection_form tab base ops e"
    and remaining: "list_all (source_token_valid tab) remaining"
    using read_source_projection_program[OF expression projected source] by blast
  have rest: "list_all (source_token_valid tab) (tl remaining)" using remaining by (cases remaining; simp)
  show thesis by (rule that[OF form more rest])
qed

private lemma source_projection_statement_append:
  assumes form: "source_projection_form tab base ops e"
    and f: "source_printed_body_form tab f (Body ss tail)"
  shows "\<exists>result. source_printed_body_form tab result (Body (SExpr e True # ss) tail)"
proof -
  have b: "binary_tree_valid tab base" and base_known: "printed_token_names_known tab (binary_tokens 0 base)"
    and ops: "list_all (operation_valid tab) ops"
    and ops_known: "list_all (printed_token_names_known tab \<circ> postfix_segment_tokens \<circ> operation_segment tab) ops"
    and ready: "projection_receivers tab (binary_ast base) ops"
    and e: "program_ast tab base ops = e"
    using form unfolding source_projection_form_def by simp_all
  have f: "printed_block_valid tab f" "printed_block_ast f = Body ss tail"
    "printed_token_names_known tab (printed_block_tokens f)"
    using f unfolding source_printed_body_form_def by simp_all
  show ?thesis
  proof (cases ops)
    case Nil
    let ?head = "ExprStatement base"
    let ?form = "prepend_printed_statement ?head f"
    have e: "binary_ast base = e" using e unfolding Nil program_ast_def by simp
    have h: "statement_valid tab ?head" using b by simp
    have valid: "printed_block_valid tab ?form" by (rule prepend_printed_statement_valid[OF h f(1)])
    have start: "\<not> ty_starts (ty_sym '';'') (printed_block_tokens ?form)"
      using binary_statement_not_semicolon[OF h, of "ty_sym '';'' # printed_block_tokens f"]
      by (simp add: prepend_printed_statement_def)
    show ?thesis using valid f(2,3) base_known e start
      by (intro exI[of _ ?form]; simp add: source_printed_body_form_def prepend_printed_statement_def
          join_block_statement_def printed_token_names_known_def list_all_append ty_sym_def)
  next
    case (Cons op more)
    have nonempty: "ops \<noteq> []" by (simp add: Cons)
    let ?ts = "program_tokens tab base ops"
    let ?form = "prepend_statement_fragment (SExpr e True) (program_text base ops) ?ts (program_steps base ops) f"
    have valid: "printed_block_valid tab ?form"
      using prepend_printed_projection[OF b ops nonempty ready f(1)] unfolding e .
    have tail_known: "printed_token_names_known tab (postfix_chain_tokens (map (operation_segment tab) ops))"
      using ops_known unfolding postfix_chain_tokens_def
      by (induction ops; simp add: printed_token_names_known_def list_all_append)
    have base_known: "printed_token_names_known tab (binary_tokens postfix_precedence base)"
      using base_known by (simp only: binary_tokens_know_context[of tab postfix_precedence base])
    have names: "printed_token_names_known tab (printed_block_tokens ?form)"
      using base_known tail_known f(3)
      by (simp add: prepend_statement_fragment_def program_tokens_def printed_token_names_known_def
          list_all_append ty_sym_def)
    have head: "expression_tail_tokens ?ts"
      unfolding program_tokens_def by (rule binary_receiver_tail_tokens[OF b])
    have same: "ty_same_atom (ty_sym '';'') tok \<Longrightarrow> tok = ty_sym '';''" for tok
      by (cases tok; simp add: ty_sym_def)
    have start: "\<not> ty_starts (ty_sym '';'') (printed_block_tokens ?form)"
      using head unfolding expression_tail_tokens_def prepend_statement_fragment_def
      by (cases ?ts; auto dest: same)
    show ?thesis using valid f(2) names start
      by (intro exI[of _ ?form]; simp add: source_printed_body_form_def prepend_statement_fragment_def join_block_statement_def)
  qed
qed

private lemma read_source_call_statement:
  assumes read: "read_rust_block (Suc n) tab ts = Some (Body (SExpr e True # ss) tail)"
    and source: "list_all (source_token_valid tab) ts"
    and leading: "\<not> ty_starts (ty_sym '';'') ts"
    and call: "source_simple_call e"
  obtains recv args rest where "source_call_form tab recv args e"
    "read_rust_block n tab rest = Some (Body ss tail)" "list_all (source_token_valid tab) rest"
proof -
  have nonblock: "\<not> block_expression e" using call by (auto simp: source_simple_call_def expr_node_def)
  obtain remaining where expression: "read_expr (Suc n) tab True 0 ts = Some (e,remaining)"
    and more: "read_rust_block n tab (tl remaining) = Some (Body ss tail)"
    by (rule read_source_nonblock_statement[OF read leading nonblock])
  obtain recv args where form: "source_call_form tab recv args e"
    and remaining: "list_all (source_token_valid tab) remaining"
    using read_source_call_expression_form[OF expression call source] by blast
  have rest: "list_all (source_token_valid tab) (tl remaining)" using remaining by (cases remaining; simp)
  show thesis by (rule that[OF form more rest])
qed

private lemma source_call_statement_append:
  assumes call: "source_call_form tab recv args e" and f: "source_printed_body_form tab f (Body ss tail)"
  shows "\<exists>result. source_printed_body_form tab result (Body (SExpr e True # ss) tail)"
proof -
  have recv: "binary_tree_valid tab recv" and args: "list_all (binary_tree_valid tab) args"
    and e: "e = expr_node (call_node tab (binary_ast recv) (map binary_ast args))"
    using call by (auto simp: source_call_form_def list_all_iff)
  have f: "printed_block_valid tab f" "printed_block_ast f = Body ss tail"
    "printed_token_names_known tab (printed_block_tokens f)"
    using f unfolding source_printed_body_form_def by simp_all
  let ?ts = "binary_call_tokens recv args"
  let ?form = "prepend_statement_fragment (SExpr e True) (binary_call_text recv args) ?ts
    (binary_call_steps recv args) f"
  have valid: "printed_block_valid tab ?form" unfolding e
    by (rule prepend_printed_binary_call[OF recv args f(1)])
  have head_names: "printed_token_names_known tab (binary_tokens postfix_precedence recv)"
    using call unfolding source_call_form_def binary_tokens_know_context[of tab postfix_precedence recv] by simp
  have all_names: "list_all (\<lambda>a. printed_token_names_known tab (binary_tokens 0 a)) args"
    using call by (auto simp: source_call_form_def list_all_iff)
  have args_names: "printed_token_names_known tab (call_argument_tokens args)"
    using all_names unfolding call_argument_tokens_def
    by (induction args; simp add: printed_token_names_known_def list_all_append ty_sym_def)
  have names: "printed_token_names_known tab (printed_block_tokens ?form)"
    using head_names args_names f(3)
    by (simp add: prepend_statement_fragment_def binary_call_tokens_def printed_token_names_known_def list_all_append ty_sym_def)
  have head: "expression_tail_tokens ?ts"
    unfolding binary_call_tokens_def by (rule binary_receiver_tail_tokens[OF recv])
  have same: "ty_same_atom (ty_sym '';'') tok \<Longrightarrow> tok = ty_sym '';''" for tok
    by (cases tok; simp add: ty_sym_def)
  have start: "\<not> ty_starts (ty_sym '';'') (printed_block_tokens ?form)"
    using head unfolding expression_tail_tokens_def prepend_statement_fragment_def
    by (cases ?ts; auto dest: same)
  show ?thesis using valid f(2) names start
    by (intro exI[of _ ?form]; simp add: source_printed_body_form_def prepend_statement_fragment_def join_block_statement_def)
qed

private lemma prepend_printed_generic_path_statement:
  assumes p: "plain_path_valid tab p" and fs: "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
    and m: "generic_path_member_valid tab m"
    and f: "printed_block_valid tab f"
  shows "printed_block_valid tab (prepend_statement_fragment (SExpr (generic_path_value_ast tab p fs m) True)
    (generic_path_value_text p fs m) (generic_path_value_tokens p fs m) (generic_path_value_steps p fs m) f)"
proof -
  let ?e = "generic_path_value_ast tab p fs m"
  let ?ts = "generic_path_value_tokens p fs m"
  let ?txt = "generic_path_value_text p fs m"
  have print: "statement_text tab (SExpr ?e True) = ?txt @ '';''"
    using generic_path_value_print[OF p fs m, of 0] by simp
  have replay: "read_rust_block (Suc n) tab (?ts @ ty_sym '';'' # after) =
      Some (Body (SExpr ?e True # ss) tail)"
    if fuel: "4 * weight ?ts + 2 \<le> n"
      and body: "read_rust_block n tab after = Some (Body ss tail)" for n after ss tail
  proof -
    have edge: "ty_sym '';'' # after = [] \<or>
        (\<exists>rest. ty_sym '';'' # after = ty_sym '';'' # rest \<or> ty_sym '';'' # after = ty_sym '','' # rest)" by blast
    have n: "0 < n" using fuel by arith
    show ?thesis by (rule read_expression_statement_at_semicolon[
      OF read_generic_path_value_statement_expr[OF p fs m edge n] generic_path_value_token_head[OF p] body])
  qed
  show ?thesis
    by (rule prepend_statement_fragment_valid[OF print generic_path_value_starts[OF p]
      generic_path_value_width[OF p fs(1)] generic_path_value_scans[OF p fs m] replay f])
qed

private lemma read_source_struct_statement:
  assumes read: "read_rust_block (Suc n) tab ts = Some (Body (SExpr e True # ss) tail)"
    and source: "list_all (source_token_valid tab) ts"
    and leading: "\<not> ty_starts (ty_sym '';'') ts"
    and shape: "source_struct_expr e"
  obtains path fs rest where "plain_path_valid tab path" "list_all (struct_field_source_form tab) fs"
    "struct_expr_ast path fs = e" "read_rust_block n tab rest = Some (Body ss tail)"
    "list_all (source_token_valid tab) rest"
proof -
  have nonblock: "\<not> block_expression e" using shape by (auto simp: source_struct_expr_def expr_node_def)
  obtain remaining where expression: "read_expr (Suc n) tab True 0 ts = Some (e,remaining)"
    and more: "read_rust_block n tab (tl remaining) = Some (Body ss tail)"
    by (rule read_source_nonblock_statement[OF read leading nonblock])
  obtain p fs where p: "plain_path_valid tab p" and fs: "list_all (struct_field_source_form tab) fs"
    and e: "struct_expr_ast p fs = e" and remaining: "list_all (source_token_valid tab) remaining"
    using read_source_struct_expr[OF expression source shape] by blast
  have rest: "list_all (source_token_valid tab) (tl remaining)" using remaining by (cases remaining; simp)
  show thesis by (rule that[OF p fs e more rest])
qed

private lemma source_struct_statement_append:
  assumes path: "plain_path_valid tab p" and fs: "list_all (struct_field_source_form tab) fs" and e: "struct_expr_ast p fs = e"
    and f: "source_printed_body_form tab f (Body ss tail)"
  shows "\<exists>result. source_printed_body_form tab result (Body (SExpr e True # ss) tail)"
proof -
  have fields: "list_all (struct_field_valid tab) fs"
    using fs by (auto simp: struct_field_source_form_def list_all_iff)
  have f: "printed_block_valid tab f" "printed_block_ast f = Body ss tail"
    "printed_token_names_known tab (printed_block_tokens f)"
    using f unfolding source_printed_body_form_def by simp_all
  let ?ts = "struct_expr_tokens p fs"
  let ?form = "prepend_statement_fragment (SExpr e True) (struct_expr_text p fs) ?ts (struct_expr_steps p fs) f"
  have valid: "printed_block_valid tab ?form" using prepend_printed_struct_statement[OF path fields f(1)] unfolding e .
  have names: "printed_token_names_known tab (printed_block_tokens ?form)"
    using source_struct_printed_names[OF path fs] f(3)
    by (simp add: prepend_statement_fragment_def printed_token_names_known_def list_all_append ty_sym_def)
  have front: "expression_tail_tokens ?ts" by (rule struct_expr_statement_tokens[OF path])
  have same: "ty_same_atom (ty_sym '';'') tok \<Longrightarrow> tok = ty_sym '';''" for tok
    by (cases tok; simp add: ty_sym_def)
  have start: "\<not> ty_starts (ty_sym '';'') (printed_block_tokens ?form)"
    using front unfolding expression_tail_tokens_def prepend_statement_fragment_def
    by (cases ?ts; auto dest: same)
  show ?thesis using valid f(2) names start
    by (intro exI[of _ ?form]; simp add: source_printed_body_form_def prepend_statement_fragment_def join_block_statement_def)
qed

lemma read_source_value_return:
  assumes read: "read_rust_block (Suc n) tab ts = Some (Body (SReturn (Some e) # ss) tail)"
    and source: "list_all (source_token_valid tab) ts" and leading: "\<not> ty_starts (ty_sym '';'') ts"
    and render: "\<And>input. read_expr n tab True 0 input = Some (e,[]) \<Longrightarrow> list_all (source_token_valid tab) input \<Longrightarrow>
       \<exists>f. source_printed_body_form tab f (Body [] (Some e)) \<and>
           ty_sym '';'' \<notin> set (printed_block_tokens f)"
  obtains cert rest where "source_printed_body_form tab cert (Body [] (Some e))"
    "ty_sym '';'' \<notin> set (printed_block_tokens cert)"
    "printed_token_names_known tab [token_name ''return'']"
    "read_rust_block n tab rest = Some (Body ss tail)"
    "list_all (source_token_valid tab) rest"
proof -
  obtain toks where ts: "ts = token_name ''return'' # toks"
  proof (rule statement_keyword_origin[OF read leading])
    fix t toks
    assume shape: "ts = t # toks"
      and return_word: "\<And>v. SReturn (Some e) = SReturn v \<Longrightarrow> t = token_name ''return''"
      and binding_word: "\<And>p' t' v. SReturn (Some e) = SLet p' t' v \<Longrightarrow> t = token_name ''let''"
    have word: "t = token_name ''return''"
      by (rule return_word; rule refl)
    have exact: "ts = token_name ''return'' # toks" using shape word by simp
    show thesis by (rule that[OF exact])
  qed
  obtain used stop result after where split: "split_plain (ty_sym '';'') toks = (used,stop)"
    and parsed: "(if used = [] then Some None else map_option Some (whole (read_expr n tab True 0) used)) = Some result"
    and rest: "read_rust_block n tab (tl stop) = Some (Body after tail)"
    and shape: "SReturn (Some e) # ss = SReturn result # after"
    by (rule ordinary_return_parts[OF read[unfolded ts]])
  have expression_read: "read_expr n tab True 0 used = Some (e,[])"
    using parsed shape unfolding whole_def
    by (auto split: if_splits option.splits prod.splits list.splits)
  have known: "source_token_valid tab (token_name ''return'')" and input: "list_all (source_token_valid tab) toks"
    using source unfolding ts by simp_all
  have used: "list_all (source_token_valid tab) used" and stop: "list_all (source_token_valid tab) stop"
    using split_plain_source_tokens[OF split input] by simp_all
  obtain cert where cert: "source_printed_body_form tab cert (Body [] (Some e))"
    "ty_sym '';'' \<notin> set (printed_block_tokens cert)"
    using render[OF expression_read used] by blast
  have name: "printed_token_names_known tab [token_name ''return'']"
    using known by (simp add: printed_token_names_known_def source_token_valid_def)
  have rest: "read_rust_block n tab (tl stop) = Some (Body ss tail)" using rest shape by simp
  have valid: "list_all (source_token_valid tab) (tl stop)" using stop by (cases stop; simp)
  show thesis by (rule that[OF cert name rest valid])
qed

lemma read_source_value_let:
  assumes read: "read_rust_block (Suc n) tab ts = Some (Body (SLet p t (Some e) # ss) tail)"
    and source: "list_all (source_token_valid tab) ts" and leading: "\<not> ty_starts (ty_sym '';'') ts"
    and render: "\<And>input. read_expr n tab True 0 input = Some (e,[]) \<Longrightarrow> list_all (source_token_valid tab) input \<Longrightarrow>
       \<exists>f. source_printed_body_form tab f (Body [] (Some e)) \<and>
           ty_sym '';'' \<notin> set (printed_block_tokens f)"
  obtains head annotation cert rest where
    "let_form_valid tab head annotation None" "binder_pattern head = p" "map_option compound_type_ast annotation = t"
    "printed_token_names_known tab (let_form_tokens head annotation None)"
    "source_printed_body_form tab cert (Body [] (Some e))" "ty_sym '';'' \<notin> set (printed_block_tokens cert)"
    "read_rust_block n tab rest = Some (Body ss tail)" "list_all (source_token_valid tab) rest"
proof -
  obtain toks where ts: "ts = token_name ''let'' # toks"
  proof (rule statement_keyword_origin[OF read leading])
    fix h toks
    assume shape: "ts = h # toks"
      and binding_word: "\<And>v. SLet p t (Some e) = SReturn v \<Longrightarrow> h = token_name ''return''"
      and binding_word: "\<And>p' t' v. SLet p t (Some e) = SLet p' t' v \<Longrightarrow> h = token_name ''let''"
    have word: "h = token_name ''let''"
      by (rule binding_word; rule refl)
    have exact: "ts = token_name ''let'' # toks" using shape word by simp
    show thesis by (rule that[OF exact])
  qed
  have key: "source_token_valid tab (token_name ''let'')" and tokens: "list_all (source_token_valid tab) toks"
    using source unfolding ts by simp_all
  obtain binding stop rest lhs rhs pats anno pat type init after where parts:
      "split_plain (ty_sym '';'') toks = (binding,stop)" "after_token (ty_sym '';'') stop = Some rest"
      "split_plain (ty_sym ''='') binding = (lhs,rhs)" "split_plain (ty_sym '':'') lhs = (pats,anno)"
      "read_pattern (ty_fuel ts) tab pats = Some pat"
      "(if anno = [] then Some None else map_option Some (whole (read_type (ty_fuel ts) tab) (tl anno))) = Some type"
      "(if rhs = [] then Some None else map_option Some (whole (read_expr n tab True 0) (tl rhs))) = Some init"
      "read_rust_block n tab rest = Some (Body after tail)"
      "SLet p t (Some e) # ss = SLet pat type init # after"
    unfolding ts by (rule ordinary_let_parts[OF read[unfolded ts]])
  have binding: "list_all (source_token_valid tab) binding" and stop: "list_all (source_token_valid tab) stop"
    using split_plain_source_tokens[OF parts(1) tokens] by simp_all
  have lhs: "list_all (source_token_valid tab) lhs" and rhs: "list_all (source_token_valid tab) rhs"
    using split_plain_source_tokens[OF parts(3) binding] by simp_all
  have pats: "list_all (source_token_valid tab) pats" and anno: "list_all (source_token_valid tab) anno"
    using split_plain_source_tokens[OF parts(4) lhs] by simp_all
  have rest_src: "list_all (source_token_valid tab) rest"
    by (rule after_token_preserves_source[OF stop parts(2)])
  have rest: "read_rust_block n tab rest = Some (Body ss tail)" using parts(8,9) by simp
  have pattern: "read_pattern (ty_fuel ts) tab pats = Some p" using parts(5,9) by simp
  obtain head where head: "binder_valid tab head" "binder_pattern head = p"
    "printed_token_names_known tab (binder_tokens head)"
    using read_source_signature_pattern[OF pattern pats] by blast
  have anno_src: "list_all (source_token_valid tab) (tl anno)" using anno by (cases anno; simp)
  have anno_read: "(if anno = [] then Some None else map_option Some (whole (read_type (ty_fuel ts) tab) (tl anno))) = Some t"
    using parts(6,9) by simp
  obtain annot where ty: "all_opt (\<lambda>x. compound_type_valid tab x \<and>
     printed_token_names_known tab (compound_type_tokens x)) annot"
    "map_option compound_type_ast annot = t" using ordinary_optional_type[OF anno_read anno_src] by blast
  have lhs_valid: "let_form_valid tab head annot None" and names: "printed_token_names_known tab (let_form_tokens head annot None)"
    using head(1,3) ty(1) key
    by (cases annot; simp_all add: let_form_valid_def let_form_tokens_def annotation_tokens_def initializer_tokens_def
        source_token_valid_def printed_token_names_known_def list_all_append all_opt_def ty_sym_def)+
  have input: "list_all (source_token_valid tab) (tl rhs)" using rhs by (cases rhs; simp)
  have read_expr: "read_expr n tab True 0 (tl rhs) = Some (e,[])"
    using parts(7,9) unfolding whole_def by (auto split: if_splits option.splits prod.splits list.splits)
  obtain cert where cert: "source_printed_body_form tab cert (Body [] (Some e))"
    "ty_sym '';'' \<notin> set (printed_block_tokens cert)"
    using render[OF read_expr input] by blast
  show thesis by (rule that[OF lhs_valid head(2) ty(2) names cert rest rest_src])
qed

private lemma source_value_statement_body_form:
  assumes read: "read_rust_block (Suc n) tab ts = Some (Body (s # ss) tail)"
    and source: "list_all (source_token_valid tab) ts"
    and leading: "\<not> ty_starts (ty_sym '';'') ts"
    and supported: "source_value_statement_supported s"
    and render: "\<And>e input. source_value_expr e \<or> source_closed_control_supported e \<Longrightarrow>
       read_expr n tab True 0 input = Some (e,[]) \<Longrightarrow> list_all (source_token_valid tab) input \<Longrightarrow>
       \<exists>f. source_printed_body_form tab f (Body [] (Some e)) \<and>
           ty_sym '';'' \<notin> set (printed_block_tokens f)"
    and remaining: "\<And>rest. read_rust_block n tab rest = Some (Body ss tail) \<Longrightarrow>
      list_all (source_token_valid tab) rest \<Longrightarrow>
      \<exists>f. source_printed_body_form tab f (Body ss tail)"
  shows "\<exists>form. source_printed_body_form tab form (Body (s # ss) tail)"
proof -
  consider (Returned) e where "s = SReturn (Some e)" "source_value_expr e \<or> source_closed_control_supported e"
    | (Binding) p t e where "s = SLet p t (Some e)"
        "source_value_expr e \<or> source_closed_control_supported e"
    | (Projection) e where "s = SExpr e True" "source_projection_expr e"
    | (Call) e where "s = SExpr e True" "source_simple_call e"
    | (Record) e where "s = SExpr e True" "source_struct_expr e"
    | (GenericPath) e where "s = SExpr e True" "source_generic_path_value e"
    | (Mixed) e where "s = SExpr e True" "source_nested_infix e"
    using supported by (cases s; auto simp: source_value_statement_supported.simps split: option.splits if_splits)
  then show ?thesis
  proof cases
    case (Returned e)
    obtain v rest where expr_form: "source_printed_body_form tab v (Body [] (Some e))"
      and no_sep: "ty_sym '';'' \<notin> set (printed_block_tokens v)"
      and key: "printed_token_names_known tab [token_name ''return'']"
      and rest: "read_rust_block n tab rest = Some (Body ss tail)" "list_all (source_token_valid tab) rest"
      by (rule read_source_value_return[OF read[unfolded Returned(1)] source leading], rule render[OF Returned(2)], assumption+)
    obtain f where remainder: "source_printed_body_form tab f (Body ss tail)"
      using remaining[OF rest] by blast
    have v: "printed_block_valid tab v" "printed_block_ast v = Body [] (Some e)"
      "printed_token_names_known tab (printed_block_tokens v)"
      using expr_form unfolding source_printed_body_form_def by simp_all
    have f: "printed_block_valid tab f" "printed_block_ast f = Body ss tail"
      "printed_token_names_known tab (printed_block_tokens f)"
      using remainder unfolding source_printed_body_form_def by simp_all
    let ?form = "prepend_statement_fragment s (printed_return_text v)
      (printed_return_tokens v) (printed_return_steps v) f"
    have valid: "printed_block_valid tab ?form"
      unfolding Returned(1) by (rule prepend_printed_return[OF v(1,2) no_sep f(1)])
    show ?thesis
      by (intro exI[of _ ?form];
          use valid key v(3) f(2,3) in \<open>simp add: source_printed_body_form_def
            prepend_statement_fragment_def join_block_statement_def printed_return_tokens_def
            printed_token_names_known_def list_all_append ty_sym_def token_name_def\<close>)
  next
    case (Binding p t e)
    obtain h a v rest where head: "let_form_valid tab h a None" "binder_pattern h = p"
      "map_option compound_type_ast a = t" "printed_token_names_known tab (let_form_tokens h a None)"
      and expr_form: "source_printed_body_form tab v (Body [] (Some e))"
      and no_sep: "ty_sym '';'' \<notin> set (printed_block_tokens v)"
      and rest: "read_rust_block n tab rest = Some (Body ss tail)" "list_all (source_token_valid tab) rest"
      by (rule read_source_value_let[OF read[unfolded Binding(1)] source leading], rule render[OF Binding(2)], assumption+)
    obtain f where remainder: "source_printed_body_form tab f (Body ss tail)"
      using remaining[OF rest] by blast
    have v: "printed_block_valid tab v" "printed_block_ast v = Body [] (Some e)"
      "printed_token_names_known tab (printed_block_tokens v)"
      using expr_form unfolding source_printed_body_form_def by simp_all
    have f: "printed_block_valid tab f" "printed_block_ast f = Body ss tail"
      "printed_token_names_known tab (printed_block_tokens f)"
      using remainder unfolding source_printed_body_form_def by simp_all
    let ?form = "prepend_statement_fragment s (printed_let_text h a v)
      (initialized_let_tokens h a (printed_block_tokens v)) (printed_let_steps h a v) f"
    have valid: "printed_block_valid tab ?form"
      using prepend_printed_let[OF head(1) v(1,2) no_sep f(1)] by (simp only: Binding(1) head(2,3))
    have names: "printed_token_names_known tab (printed_block_tokens ?form)"
      using head(4) v(3) f(3) unfolding prepend_statement_fragment_def initialized_let_tokens_def
        printed_token_names_known_def ty_sym_def
      by (simp add: list_all_append)
    have start: "\<not> ty_starts (ty_sym '';'') (printed_block_tokens ?form)"
      by (simp add: prepend_statement_fragment_def initialized_let_tokens_def let_form_tokens_def
          token_name_def ty_sym_def)
    show ?thesis
      by (intro exI[of _ ?form]; use valid names start f(2) in
          \<open>simp add: source_printed_body_form_def prepend_statement_fragment_def join_block_statement_def\<close>)
  next
    case (Mixed e)
    obtain rest where read_expr: "read_expr (Suc n) tab True 0 ts = Some (e,rest)"
      and body: "read_rust_block n tab (tl rest) = Some (Body ss tail)"
      by (rule read_source_nonblock_statement[OF read[unfolded Mixed(1)] leading nested_infix_is_nonblock[OF Mixed(2)]])
    have form: "infix_witness tab e"
      and src: "list_all (source_token_valid tab) rest"
      using read_infix_witness[OF read_expr disjI2[OF Mixed(2)] source] by blast+
    have input: "list_all (source_token_valid tab) (tl rest)" using src by (cases rest; simp)
    obtain tail_form where tail_form: "source_printed_body_form tab tail_form (Body ss tail)"
      using remaining[OF body input] by blast
    have tail: "printed_block_valid tab tail_form" "printed_block_ast tail_form = Body ss tail"
      "printed_token_names_known tab (printed_block_tokens tail_form)"
      using tail_form unfolding source_printed_body_form_def by simp_all
    obtain head where valid: "printed_block_valid tab head"
      and ast: "printed_block_ast head = Body [] (Some e)"
      and names: "printed_token_names_known tab (printed_block_tokens head)"
      and first: "\<not> ty_starts (ty_sym '';'') (printed_block_tokens head)"
      and parser: "parses_operand tab 0 (printed_block_tokens head) e"
      and tokens: "expression_tail_tokens (printed_block_tokens head)"
      and nonblock: "\<not> starts_block_expression (printed_block_tokens head)"
      by (rule infix_source_certificate[OF form])
    let ?result = "prepend_statement_fragment s (printed_block_content head) (printed_block_tokens head)
       (printed_block_steps head) tail_form"
    have valid_result: "printed_block_valid tab ?result"
      unfolding Mixed(1) by (rule prepend_parsed_expression_statement[OF valid ast parser tokens nonblock tail(1)])
    have known: "printed_token_names_known tab (printed_block_tokens ?result)"
      using names tail(3) unfolding prepend_statement_fragment_def
      by (simp add: printed_token_names_known_def list_all_append ty_sym_def)
    have nonempty: "printed_block_tokens head \<noteq> []" using tokens unfolding expression_tail_tokens_def by simp
    have start: "\<not> ty_starts (ty_sym '';'') (printed_block_tokens ?result)"
      using first nonempty unfolding prepend_statement_fragment_def by (cases "printed_block_tokens head"; simp)
    show ?thesis using valid_result known start tail(2) Mixed(1)
      by (intro exI[of _ ?result]; simp add: source_printed_body_form_def
          prepend_statement_fragment_def join_block_statement_def)
  next
    case (Projection e)
    obtain base ops rest where form: "source_projection_form tab base ops e"
      and rest: "read_rust_block n tab rest = Some (Body ss tail)" "list_all (source_token_valid tab) rest"
      by (rule read_source_projection_statement[OF read[unfolded Projection(1)] source leading Projection(2)])
    obtain f where f: "source_printed_body_form tab f (Body ss tail)" using remaining[OF rest] by blast
    show ?thesis unfolding Projection(1) by (rule source_projection_statement_append[OF form f])
  next
    case (Call e)
    obtain recv args rest where form: "source_call_form tab recv args e"
      and rest: "read_rust_block n tab rest = Some (Body ss tail)" "list_all (source_token_valid tab) rest"
      by (rule read_source_call_statement[OF read[unfolded Call(1)] source leading Call(2)])
    obtain f where f: "source_printed_body_form tab f (Body ss tail)" using remaining[OF rest] by blast
    show ?thesis unfolding Call(1) by (rule source_call_statement_append[OF form f])
  next
    case (Record e)
    obtain p fs rest where path: "plain_path_valid tab p" and fs: "list_all (struct_field_source_form tab) fs"
      and e: "struct_expr_ast p fs = e" and rest: "read_rust_block n tab rest = Some (Body ss tail)"
        "list_all (source_token_valid tab) rest"
      by (rule read_source_struct_statement[OF read[unfolded Record(1)] source leading Record(2)])
    obtain f where f: "source_printed_body_form tab f (Body ss tail)" using remaining[OF rest] by blast
    show ?thesis unfolding Record(1) by (rule source_struct_statement_append[OF path fs e f])
  next
    case (GenericPath e)
    have nonblock: "\<not> block_expression e" using GenericPath(2)
      by (auto simp: source_generic_path_value_def expr_node_def)
    obtain rest where pre: "read_expr (Suc n) tab True 0 ts = Some (e,rest)"
      and more: "read_rust_block n tab (tl rest) = Some (Body ss tail)"
      by (rule read_source_nonblock_statement[OF read[unfolded GenericPath(1)] leading nonblock])
    obtain p fs m where p: "plain_path_valid tab p" and fs: "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
      and m: "generic_path_member_valid tab m" and ast: "generic_path_value_ast tab p fs m = e"
      and rest: "list_all (source_token_valid tab) rest"
      using read_source_generic_path_value[OF pre GenericPath(2) source] by blast
    have remain: "list_all (source_token_valid tab) (tl rest)" using rest by (cases rest; simp)
    obtain f where cert: "source_printed_body_form tab f (Body ss tail)" using remaining[OF more remain] by blast
    have f: "printed_block_valid tab f" "printed_block_ast f = Body ss tail"
      "printed_token_names_known tab (printed_block_tokens f)" using cert unfolding source_printed_body_form_def by simp_all
    let ?ts = "generic_path_value_tokens p fs m"
    let ?form = "prepend_statement_fragment s (generic_path_value_text p fs m) ?ts (generic_path_value_steps p fs m) f"
    have valid: "printed_block_valid tab ?form" unfolding GenericPath(1) ast[symmetric]
      by (rule prepend_printed_generic_path_statement[OF p fs m f(1)])
    have names: "printed_token_names_known tab (printed_block_tokens ?form)"
      using generic_path_value_names[OF p fs(1) m] f(3)
      by (simp add: prepend_statement_fragment_def printed_token_names_known_def list_all_append ty_sym_def)
    have start: "\<not> ty_starts (ty_sym '';'') (printed_block_tokens ?form)"
      using generic_path_value_token_head[OF p, of fs m]
      unfolding expression_tail_tokens_def prepend_statement_fragment_def
      by (cases ?ts; auto simp: ty_sym_def elim: ty_same_atom.elims)
    show ?thesis
      by (intro exI[of _ ?form]; use valid names start f(2) in
          \<open>simp add: source_printed_body_form_def prepend_statement_fragment_def join_block_statement_def\<close>)

  qed
qed

private lemma binding_head_clean:
  assumes "condition_pattern_valid tab p"
  shows "Atom PunctTok '';'' \<notin> set (match_pattern_tokens p)"
  using assms unfolding condition_pattern_valid_def binder_separators_clear_def ty_sym_def by simp

private lemma binding_chain_clean:
  assumes "list_all (chain_clause_valid tab) fs"
  shows "Atom PunctTok '';'' \<notin> set (printed_if_chain_tokens fs)"
proof -
  have clause: "Atom PunctTok '';'' \<notin> set (chain_clause_tokens f)" if "chain_clause_valid tab f" for f
    using that unfolding chain_clause_valid_def chain_clause_tokens_def chain_clause_prefix_tokens_def
    by (cases "fst f"; auto simp: all_opt_def token_name_def ty_sym_def dest: binding_head_clean)
  show ?thesis using assms unfolding printed_if_chain_tokens_def
    by (induction fs; auto simp: ty_sym_def dest: clause)
qed

private lemma read_source_control_prefix:
  assumes body_IH: "\<And>k tokens b. k < fuel \<Longrightarrow> read_rust_block k tab tokens = Some b \<Longrightarrow>
       list_all (source_token_valid tab) tokens \<Longrightarrow> source_control_block_supported b \<Longrightarrow>
       \<exists>form. source_printed_body_form tab form b"
    and budget: "n < fuel" and prefix: "read_prefix n tab True ts = Some (e,rest)"
    and tokens: "list_all (source_token_valid tab) ts" and e: "source_closed_control_supported e"
  shows "\<exists>form. printed_control_valid tab form \<and> printed_control_ast form = e \<and>
       printed_token_names_known tab (printed_control_tokens form) \<and>
       \<not> ty_starts (ty_sym '';'') (printed_control_tokens form) \<and>
       ty_sym '';'' \<notin> set (printed_control_tokens form) \<and>
       (if_branch_ast e \<longrightarrow> ty_starts (token_name ''if'') (printed_control_tokens form)) \<and>
       list_all (source_token_valid tab) rest"
  using budget prefix tokens e
proof (induction n arbitrary: ts e rest rule: less_induct)
  case (less n)
  note budget = less.prems(1) and prefix = less.prems(2) and tokens = less.prems(3) and e = less.prems(4)
  have alternate_form: "\<exists>f. all_opt (printed_alternate_valid tab) f \<and> map_option printed_else_ast f = alt \<and>
     printed_token_names_known tab (case_option [] printed_else_tokens f) \<and>
     ty_sym '';'' \<notin> set (case_option [] printed_else_tokens f) \<and> list_all (source_token_valid tab) rem"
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
            printed_else_tokens_def printed_token_names_known_def list_all_append token_name_def ty_sym_def)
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
        "ty_sym '';'' \<notin> set (printed_control_tokens candidate)"
        "ty_starts (token_name ''if'') (printed_control_tokens candidate)"
        and remaining: "list_all (source_token_valid tab) rem"
        using less.IH[OF below less_trans[OF below budget] f(2,3) supported] is_if by blast
      show ?thesis using candidate else_word remaining is_if
        by (intro exI[of _ "Some (ElseIf candidate)"]; simp add: Some all_opt_def
            printed_else_tokens_def printed_token_names_known_def list_all_append token_name_def ty_sym_def)
    qed
  qed
  have shape:
    "(\<exists>c b. e = expr_node (EWhile c b) \<and> source_value_argument c \<and> source_control_block_supported b) \<or>
     (\<exists>repeat b. e = expr_node (native_block_node repeat b) \<and> source_control_block_supported b) \<or>
     (\<exists>c yes alt. e = expr_node (EIf c yes alt) \<and> source_value_argument c \<and>
         source_control_block_supported yes \<and> (case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)) \<or>
     (\<exists>p c yes alt. e = expr_node (EIfLet p c yes alt) \<and> source_value_argument c \<and>
         source_control_block_supported yes \<and> (case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)) \<or>
     (\<exists>cs yes alt. e = expr_node (EIfLetChain cs yes alt) \<and> list_all source_chain_clause cs \<and>
         source_control_block_supported yes \<and> (case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)) \<or>
     (\<exists>c arms. e = expr_node (EMatch c arms) \<and> source_value_argument c \<and>
        list_all (\<lambda>a. case a of Arm p g r \<Rightarrow> all_opt source_value_argument g \<and>
           (source_value_argument r \<or> source_closed_control_supported r)) arms)"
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
    assume "\<exists>c b. e = expr_node (EWhile c b) \<and> source_value_argument c \<and> source_control_block_supported b"
    then obtain c b where e: "e = expr_node (EWhile c b)" and cond: "source_value_argument c"
      and body: "source_control_block_supported b" by blast
    obtain k inner g where k: "k < n" "read_rust_block k tab inner = Some b"
      "list_all (source_token_valid tab) inner"
      and g: "source_argument_form tab g c" and kw: "printed_token_names_known tab [token_name ''while'']"
      and rest: "list_all (source_token_valid tab) rest"
      using source_while_parts[OF prefix[unfolded e] tokens cond] by blast
    obtain f where f: "source_printed_body_form tab f b"
      using body_IH[OF less_trans[OF k(1) budget] k(2,3) body] by blast
    have form: "printed_block_valid tab f" "printed_block_ast f = b"
      "printed_token_names_known tab (printed_block_tokens f)"
      using f unfolding source_printed_body_form_def by simp_all
    have guard: "condition_argument_valid tab g" "argument_ast g = c"
      "printed_token_names_known tab (argument_tokens g)"
      using g unfolding source_argument_form_def condition_argument_valid_def by simp_all
    let ?form = "while_block_expression g f"
    have valid: "printed_control_valid tab ?form" by (rule while_block_expression_valid[OF guard(1) form(1)])
    have names: "printed_token_names_known tab (printed_control_tokens ?form)"
      using kw guard(3) form(3)
      by (simp add: while_block_expression_def printed_while_tokens_def printed_token_names_known_def)
    have equal: "printed_control_ast ?form = e"
      using guard(2) form(2) by (simp add: e while_block_expression_def printed_while_ast_def)
    have clean: "ty_sym '';'' \<notin> set (printed_control_tokens ?form)"
      by (simp add: while_block_expression_def printed_while_tokens_def token_name_def ty_sym_def)
    have start: "\<not> ty_starts (ty_sym '';'') (printed_control_tokens ?form)"
      by (simp add: while_block_expression_def printed_while_tokens_def token_name_def ty_sym_def)
    have non_if: "\<not> if_branch_ast e" by (simp add: e if_branch_ast_def expr_node_def)
    show ?thesis using clean valid names rest equal start non_if by blast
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
    have clean: "ty_sym '';'' \<notin> set (printed_control_tokens ?form)"
      by (cases repeat; simp add: native_block_expression_def native_block_tokens_def token_name_def ty_sym_def)
    have start: "\<not> ty_starts (ty_sym '';'') (printed_control_tokens ?form)"
      by (cases repeat; simp add: native_block_expression_def native_block_tokens_def token_name_def ty_sym_def)
    have non_if: "\<not> if_branch_ast e"
      by (cases repeat; simp add: e native_block_node_def if_branch_ast_def expr_node_def)
    show ?thesis using clean valid names rest equal start non_if by blast
  next
    assume "\<exists>c yes alt. e = expr_node (EIf c yes alt) \<and> source_value_argument c \<and>
         source_control_block_supported yes \<and> (case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)"
    then obtain c yes alt where e: "e = expr_node (EIf c yes alt)" and cond: "source_value_argument c"
      and yes: "source_control_block_supported yes"
      and choice: "(case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)" by blast
    obtain k ys after g rem where k: "k < n" "read_rust_block k tab ys = Some yes" "list_all (source_token_valid tab) ys"
      and g: "source_argument_form tab g c" and kw: "printed_token_names_known tab [token_name ''if'']"
      and after: "read_if_else k tab after = Some (alt,rem)" "list_all (source_token_valid tab) after"
      and outer: "rem = rest \<or> list_all (source_token_valid tab) rest"
      by (rule source_if_condition_parts[OF prefix[unfolded e] tokens cond])
    obtain then_form where then_form: "source_printed_body_form tab then_form yes"
      using body_IH[OF less_trans[OF k(1) budget] k(2,3) yes] by blast
    have branch: "printed_block_valid tab then_form" "printed_block_ast then_form = yes"
      "printed_token_names_known tab (printed_block_tokens then_form)"
      using then_form unfolding source_printed_body_form_def by simp_all
    have guard: "condition_argument_valid tab g" "argument_ast g = c"
      "printed_token_names_known tab (argument_tokens g)"
      using g unfolding source_argument_form_def condition_argument_valid_def by simp_all
    obtain else_form where else_form: "all_opt (printed_alternate_valid tab) else_form"
      "map_option printed_else_ast else_form = alt"
      "printed_token_names_known tab (case_option [] printed_else_tokens else_form)"
      "ty_sym '';'' \<notin> set (case_option [] printed_else_tokens else_form)"
      and rest: "list_all (source_token_valid tab) rem"
      using alternate_form[OF k(1) choice after] by blast
    let ?f = "if_block_expression g then_form else_form"
    have valid: "printed_control_valid tab ?f" by (rule if_block_expression_valid[OF guard(1) branch(1) else_form(1)])
    have equal: "printed_control_ast ?f = e"
      using guard(2) branch(2) else_form(2) by (simp add: if_block_expression_def e)
    have names: "printed_token_names_known tab (printed_control_tokens ?f)"
      using kw guard(3) branch(3) else_form(3)
      by (simp add: if_block_expression_def guarded_block_tokens_def printed_token_names_known_def list_all_append)
    have clean: "ty_sym '';'' \<notin> set (printed_control_tokens ?f)"
      using else_form(4) by (simp add: if_block_expression_def guarded_block_tokens_def token_name_def ty_sym_def)
    have start: "\<not> ty_starts (ty_sym '';'') (printed_control_tokens ?f)"
      by (simp add: if_block_expression_def guarded_block_tokens_def token_name_def ty_sym_def)
    have condition_head: "ty_starts (token_name ''if'') (printed_control_tokens ?f)"
      by (simp add: if_block_expression_def guarded_block_tokens_def token_name_def)
    show ?thesis using clean valid equal names start rest outer condition_head by blast
  next
    assume "\<exists>p c yes alt. e = expr_node (EIfLet p c yes alt) \<and> source_value_argument c \<and>
         source_control_block_supported yes \<and> (case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)"
    then obtain p c yes alt where e: "e = expr_node (EIfLet p c yes alt)" and cond: "source_value_argument c"
      and yes: "source_control_block_supported yes"
      and choice: "(case alt of None \<Rightarrow> True | Some a \<Rightarrow> else_branch_kind a \<and> source_closed_control_supported a)" by blast
    obtain k ys after g p_form rem where k: "k < n" "read_rust_block k tab ys = Some yes" "list_all (source_token_valid tab) ys"
      and g: "source_argument_form tab g c" and p_form: "condition_pattern_valid tab p_form" "match_pattern_ast p_form = p"
      and kw: "printed_token_names_known tab (if_let_head_tokens p_form)"
      and after: "read_if_else k tab after = Some (alt,rem)" "list_all (source_token_valid tab) after"
      and outer: "rem = rest \<or> list_all (source_token_valid tab) rest"
      by (rule source_if_let_parts[OF prefix[unfolded e] tokens cond])
    obtain then_form where then_form: "source_printed_body_form tab then_form yes"
      using body_IH[OF less_trans[OF k(1) budget] k(2,3) yes] by blast
    have branch: "printed_block_valid tab then_form" "printed_block_ast then_form = yes"
      "printed_token_names_known tab (printed_block_tokens then_form)"
      using then_form unfolding source_printed_body_form_def by simp_all
    have guard: "condition_argument_valid tab g" "argument_ast g = c"
      "printed_token_names_known tab (argument_tokens g)"
      using g unfolding source_argument_form_def condition_argument_valid_def by simp_all
    obtain else_form where else_form: "all_opt (printed_alternate_valid tab) else_form"
      "map_option printed_else_ast else_form = alt"
      "printed_token_names_known tab (case_option [] printed_else_tokens else_form)"
      "ty_sym '';'' \<notin> set (case_option [] printed_else_tokens else_form)"
      and rest: "list_all (source_token_valid tab) rem"
      using alternate_form[OF k(1) choice after] by blast
    let ?f = "if_let_expression p_form g then_form else_form"
    have valid: "printed_control_valid tab ?f" by (rule if_let_expression_valid[OF p_form(1) guard(1) branch(1) else_form(1)])
    have equal: "printed_control_ast ?f = e"
      using p_form(2) guard(2) branch(2) else_form(2) by (simp add: if_let_expression_def e)
    have names: "printed_token_names_known tab (printed_control_tokens ?f)"
      using kw guard(3) branch(3) else_form(3)
      by (simp add: if_let_expression_def if_let_block_tokens_def printed_token_names_known_def list_all_append)
    have clean: "ty_sym '';'' \<notin> set (printed_control_tokens ?f)"
      using else_form(4) by (simp add: if_let_expression_def if_let_block_tokens_def token_name_def ty_sym_def if_let_head_tokens_def binding_head_clean[OF p_form(1)])
    have start: "\<not> ty_starts (ty_sym '';'') (printed_control_tokens ?f)"
      by (simp add: if_let_expression_def if_let_block_tokens_def if_let_head_tokens_def token_name_def ty_sym_def)
    have condition_head: "ty_starts (token_name ''if'') (printed_control_tokens ?f)"
      by (simp add: if_let_expression_def if_let_block_tokens_def if_let_head_tokens_def token_name_def)
    show ?thesis using clean valid equal names start rest outer condition_head by blast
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
      "ty_sym '';'' \<notin> set (case_option [] printed_else_tokens else_form)"
      and rest: "list_all (source_token_valid tab) rem"
      using alternate_form[OF k(1) choice after] by blast
    let ?f = "if_chain_expression fs then_form else_form"
    have valid: "printed_control_valid tab ?f" by (rule if_chain_expression_valid[OF fs(1,3,4) branch(1) else_form(1)])
    have equal: "printed_control_ast ?f = e"
      using fs(2) branch(2) else_form(2) by (simp add: if_chain_expression_def e)
    have names: "printed_token_names_known tab (printed_control_tokens ?f)"
      using kw fs(5) branch(3) else_form(3)
      by (simp add: if_chain_expression_def if_chain_block_tokens_def printed_token_names_known_def list_all_append)
    have clean: "ty_sym '';'' \<notin> set (printed_control_tokens ?f)"
      using else_form(4) by (simp add: if_chain_expression_def if_chain_block_tokens_def token_name_def ty_sym_def binding_chain_clean[OF fs(1)])
    have start: "\<not> ty_starts (ty_sym '';'') (printed_control_tokens ?f)"
      by (simp add: if_chain_expression_def if_chain_block_tokens_def token_name_def ty_sym_def)
    have condition_head: "ty_starts (token_name ''if'') (printed_control_tokens ?f)"
      by (simp add: if_chain_expression_def if_chain_block_tokens_def token_name_def)
    show ?thesis using clean valid equal names start rest outer condition_head by blast
  next
    assume "\<exists>c arms. e = expr_node (EMatch c arms) \<and> source_value_argument c \<and>
        list_all (\<lambda>a. case a of Arm p g r \<Rightarrow> all_opt source_value_argument g \<and>
           (source_value_argument r \<or> source_closed_control_supported r)) arms"
    then obtain c arms where match: "e = expr_node (EMatch c arms)" and cond: "source_value_argument c"
      and arms: "list_all (\<lambda>a. case a of Arm p g r \<Rightarrow> all_opt source_value_argument g \<and>
           (source_value_argument r \<or> source_closed_control_supported r)) arms" by blast
    have from_body: "\<exists>f. match_rendered_result_valid tab f \<and> match_result_ast f = r \<and>
       printed_token_names_known tab (match_result_tokens f) \<and> list_all (source_token_valid tab) after"
      if k: "k < n" and scope: "source_value_argument r \<or> source_closed_control_supported r"
        and expr: "read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0) ts = Some (r,after)"
        and source: "list_all (source_token_valid tab) ts" for k r ts after
    proof (cases "source_value_argument r")
      case True
      show ?thesis by (rule read_source_match_value[OF expr True source])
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
      ty_sym '';'' \<notin> set (printed_control_tokens f) \<and> \<not> ty_starts (ty_sym '';'') (printed_control_tokens f) \<and> list_all (source_token_valid tab) rest"
    proof (rule source_match_control_form[OF prefix[unfolded match] tokens cond arms])
      fix k ts r after
      assume "k < n" "source_value_argument r \<or> source_closed_control_supported r"
        "read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0) ts = Some (r,after)"
        "list_all (source_token_valid tab) ts"
      then show "\<exists>f. match_rendered_result_valid tab f \<and> match_result_ast f = r \<and>
         printed_token_names_known tab (match_result_tokens f) \<and> list_all (source_token_valid tab) after"
        by (rule from_body)
    next
      fix f
      assume "printed_control_valid tab f" "printed_control_ast f = expr_node (EMatch c arms)"
        "printed_token_names_known tab (printed_control_tokens f)"
        "ty_sym '';'' \<notin> set (printed_control_tokens f)" "\<not> ty_starts (ty_sym '';'') (printed_control_tokens f)" "list_all (source_token_valid tab) rest"
      then show ?thesis unfolding match by blast
    qed
    then obtain f where f: "printed_control_valid tab f" "printed_control_ast f = e"
      "printed_token_names_known tab (printed_control_tokens f)"
      "ty_sym '';'' \<notin> set (printed_control_tokens f)" "\<not> ty_starts (ty_sym '';'') (printed_control_tokens f)" "list_all (source_token_valid tab) rest" by blast
    have "\<not> if_branch_ast e" by (simp add: match if_branch_ast_def expr_node_def)
    then show ?thesis using f by blast
  qed
qed

private lemma control_expression_prefix:
  assumes read: "read_expr n tab True 0 input = Some (e,rest)" and scope: "source_closed_control_supported e"
  obtains k where "k < n" "read_prefix k tab True input = Some (e,rest)"
proof -
  obtain k where n: "n = Suc k" using read by (cases n; auto)
  obtain lhs tail where prefix: "read_prefix k tab True input = Some (lhs,tail)"
    and suffix: "read_suffix k tab True 0 lhs tail = Some (e,rest)"
    using read unfolding n by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have origin: "lhs = e \<and> tail = rest" by (rule read_suffix_block_origin[OF suffix supported_is_block[OF scope]])
  show thesis by (rule that[of k]; use prefix origin n in simp_all)
qed

private lemma printed_control_operand:
  assumes valid: "printed_control_valid tab f"
  shows "parses_operand tab 0 (printed_control_tokens f) (printed_control_ast f)"
  unfolding parses_operand_def
proof (intro allI impI)
  fix n rest
  assume budget: "4 * weight (printed_control_tokens f) + 2 \<le> n"
    and edge: "operator_boundary 0 rest"
  obtain k where n: "n = Suc k" using budget by (cases n; auto)
  have k: "4 * weight (printed_control_tokens f) + 1 \<le> k" using budget unfolding n by simp
  have stop: "stopped_suffix 0 rest" and no_else: "\<not> ty_starts (token_name ''else'') rest"
    using zero_binding_boundary[OF edge] by (auto simp: ty_sym_def token_name_def assignment_tokens_def read_operator_def operators_code)
  have head: "read_prefix k tab True (printed_control_tokens f @ rest) = Some (printed_control_ast f,rest)"
    using valid k no_else unfolding printed_control_valid_def by blast
  show "read_expr n tab True 0 (printed_control_tokens f @ rest) = Some (printed_control_ast f,rest)"
    unfolding n by (subst read_expr.simps(2); simp only: head Option.bind.simps prod.case stopped_read_suffix[OF stop])
qed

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
       ty_sym '';'' \<notin> set (printed_control_tokens form) \<and>
       (if_branch_ast e \<longrightarrow> ty_starts (token_name ''if'') (printed_control_tokens form)) \<and>
       list_all (source_token_valid tab) rest"
    if "n < fuel" "read_prefix n tab True ts = Some (e,rest)"
       "list_all (source_token_valid tab) ts" "source_closed_control_supported e"
    for n ts e rest
    by (rule read_source_control_prefix[OF _ that]; rule body_IH; assumption)
  have closure_body:
    "\<exists>b. printed_argument_valid tab b \<and> argument_ast b = body \<and>
           printed_token_names_known tab (argument_tokens b) \<and> ty_sym '';'' \<notin> set (argument_tokens b) \<and>
           ((\<exists>blk. body = expr_node (EBlock blk)) \<longrightarrow> (\<exists>ts. argument_tokens b = [Group Curly ts]))"
    if bound: "k < fuel" and read: "read_expr k tab True 0 input = Some (body,after)"
      and source: "list_all (source_token_valid tab) input" and scope: "source_closed_control_supported body"
    for k input body after
  proof -
    obtain j where j: "j < k" "read_prefix j tab True input = Some (body,after)"
      by (rule control_expression_prefix[OF read scope])
    obtain f where valid: "printed_control_valid tab f" and ast: "printed_control_ast f = body"
      and known: "printed_token_names_known tab (printed_control_tokens f)"
      and safe: "ty_sym '';'' \<notin> set (printed_control_tokens f)"
      using closed_form[OF less_trans[OF j(1) bound] j(2) source scope] by blast
    let ?f = "\<lparr>argument_ast = printed_control_ast f, argument_text = printed_control_text f,
       argument_tokens = printed_control_tokens f, argument_steps = printed_control_steps f\<rparr>"
    have print: "expression_text tab 0 (printed_control_ast f) = printed_control_text f"
      using valid by (simp add: printed_control_valid_def parenthesize_def)
    have scan: "scans_as (printed_control_steps f) (printed_control_text f) (printed_control_tokens f)"
      using valid unfolding printed_control_valid_def scans_as_def by blast
    have arg: "printed_argument_valid tab ?f"
      using print scan printed_control_operand[OF valid] valid
      by (simp add: printed_argument_valid_def printed_control_valid_def)
    have curly: "\<exists>ts. printed_control_tokens f = [Group Curly ts]" if has_block: "\<exists>blk. body = expr_node (EBlock blk)"
    proof -
      obtain blk where eq: "body = expr_node (EBlock blk)" using has_block by blast
      have shape: "printed_control_ast f = expr_node (native_block_node False blk)"
        unfolding ast eq by (simp add: native_block_node_def)
      let ?n = "4 * weight (printed_control_tokens f)"
      have budget: "4 * weight (printed_control_tokens f) + 1 \<le> Suc ?n" by simp
      have edge: "\<not> ty_starts (token_name ''else'') []" by simp
      have parse: "read_prefix (Suc ?n) tab True (printed_control_tokens f @ []) = Some (printed_control_ast f,[])"
        using valid budget edge unfolding printed_control_valid_def by blast
      have bare: "starts_block_expression (printed_control_tokens f @ [])"
        using valid unfolding printed_control_valid_def by blast
      show ?thesis using source_bare_native_block[OF parse[unfolded shape] bare]
        by (auto simp: native_block_tokens_def)
    qed
    show ?thesis using arg known ast safe curly by (intro exI[of _ ?f]; simp)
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
      proof (cases "source_value_expr e")
        case True
        have result: "\<exists>f. source_printed_body_form tab f (Body [] (Some e)) \<and>
           ty_sym '';'' \<notin> set (printed_block_tokens f)"
          by (rule read_source_value_form[OF statement_tail_reads_as_expression[OF read] tokens True];
              rule closure_body; (assumption | use n in arith))
        show ?thesis unfolding b Nil Some using result by blast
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
        proof (cases "source_value_statement_supported s")
          case True
          have continuation:
            "\<And>rest. read_rust_block n tab rest = Some (Body more tail) \<Longrightarrow>
               list_all (source_token_valid tab) rest \<Longrightarrow>
               \<exists>f. source_printed_body_form tab f (Body more tail)"
            by (rule less.IH[OF n _ _ remaining])
          show ?thesis unfolding b Cons
          proof (rule source_value_statement_body_form[OF less.prems(1)[unfolded fuel b Cons]
                  less.prems(2) no_semi True _ continuation])
            fix e input
            assume allowed: "source_value_expr e \<or> source_closed_control_supported e"
              and read: "read_expr n tab True 0 input = Some (e,[])"
              and source: "list_all (source_token_valid tab) input"
            show "\<exists>f. source_printed_body_form tab f (Body [] (Some e)) \<and>
                ty_sym '';'' \<notin> set (printed_block_tokens f)"
            proof (cases "source_value_expr e")
              case True
              show ?thesis by (rule read_source_value_form[OF read source True]; rule closure_body; (assumption | use n in arith))
            next
              case False
              have scope: "source_closed_control_supported e" using allowed False by blast
              obtain k where k: "k < n" "read_prefix k tab True input = Some (e,[])"
                by (rule control_expression_prefix[OF read scope])
              obtain f where f: "printed_control_valid tab f" "printed_control_ast f = e"
                "printed_token_names_known tab (printed_control_tokens f)"
                "\<not> ty_starts (ty_sym '';'') (printed_control_tokens f)"
                "ty_sym '';'' \<notin> set (printed_control_tokens f)"
                using closed_form[OF less_trans[OF k(1) n] k(2) source scope] by blast
              show ?thesis using block_with_control_tail_valid[OF f(1)] f(2-5)
                by (intro exI[of _ "block_with_control_tail f"];
                    simp add: source_printed_body_form_def block_with_control_tail_def)
            qed
          qed
        next
          case False
          note projection = False
          show ?thesis
          proof (cases "\<exists>fn. s = SLocalFn fn")
            case True
            obtain i gs params ret preds local_body where
              s: "s = SLocalFn (FnDecl [] Priv (FnSig i gs params ret preds) local_body)"
              and local_body: "source_control_block_supported local_body"
              using True statement ordinary projection by (cases s; auto split: fn_decl.splits fn_sig.splits)
            obtain k header inside after where k: "k < fuel"
              and header: "read_fn_sig (ty_fuel (token_name ''fn'' # header)) tab header =
                Some (FnSig i gs params ret preds,Group Curly inside # after)"
              and inside: "read_rust_block k tab inside = Some local_body"
              and after: "read_rust_block k tab after = Some (Body more tail)"
              and src: "list_all (source_token_valid tab) header"
              and keyword: "printed_token_names_known tab [token_name ''fn'']"
              using source_first_local_function[OF less.prems(1)[unfolded b Cons s] less.prems(2)] by auto
            obtain spelling g ps r ws where head: "printed_identifier spelling" "decl_name spelling" "symbol tab spelling = Some i"
              "list_all (parameter_valid tab) ps" "map parameter_ast ps = params"
              "return_form_valid tab r" "map_option compound_type_ast r = ret"
              "printed_token_names_known tab [Atom NameTok spelling]"
              "printed_token_names_known tab (function_parameter_tokens ps)"
              "printed_token_names_known tab (return_form_tokens r)"
              "list_all (source_token_valid tab) inside" "list_all (source_token_valid tab) after"
              "list_all (bare_generic_valid tab) g" "map bare_generic_ast g = gs"
              "list_all (where_predicate_valid tab) ws" "map where_predicate_ast ws = preds"
              "printed_token_names_known tab (bare_generic_header_tokens g)"
              "printed_token_names_known tab (where_clause_tokens ws)"
              by (rule read_source_local_function_header[OF header src])
            obtain body_form rest_form where body: "source_printed_body_form tab body_form local_body"
              and rest: "source_printed_body_form tab rest_form (Body more tail)"
              using less.IH[OF k inside head(11) local_body] less.IH[OF k after head(12) remaining] by blast
            have inner: "printed_block_valid tab body_form" "printed_block_ast body_form = local_body"
              "printed_token_names_known tab (printed_block_tokens body_form)"
              using body unfolding source_printed_body_form_def by simp_all
            have outer: "printed_block_valid tab rest_form" "printed_block_ast rest_form = Body more tail"
              "printed_token_names_known tab (printed_block_tokens rest_form)"
              using rest unfolding source_printed_body_form_def by simp_all
            let ?form = "prepend_local_function spelling i g ps r ws body_form rest_form"
            have valid: "printed_block_valid tab ?form"
              by (rule prepend_local_function_valid[OF head(1,2,3,4,6,13,15) inner(1) outer(1)])
            have names: "printed_token_names_known tab (printed_block_tokens ?form)"
              using keyword head(8,9,10,17,18) inner(3) outer(3)
              by (simp add: prepend_local_function_def generic_printed_body_function_tokens_def
                  printed_token_names_known_def list_all_append token_name_def)
            have ast: "printed_block_ast ?form = b"
              using head(5,7,14,16) inner(2) outer(2)
              by (simp add: prepend_local_function_def printed_local_function_def
                  join_block_statement_def b Cons s)
            have start: "\<not> ty_starts (ty_sym '';'') (printed_block_tokens ?form)"
              by (simp add: prepend_local_function_def generic_printed_body_function_tokens_def ty_sym_def)
            show ?thesis using valid names ast start unfolding source_printed_body_form_def by blast
          next
            case False
            obtain exp semi where s: "s = SExpr exp semi" and supported: "source_closed_control_supported exp"
              using statement ordinary projection False by (cases s; auto)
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
qed

lemma read_source_initializer:
  assumes read: "read_expr n tab True 0 input = Some (e,rest)"
    and scope: "source_value_argument e \<or> source_closed_control_supported e"
    and source: "list_all (source_token_valid tab) input"
  shows "\<exists>f. printed_argument_valid tab f \<and> argument_ast f = e \<and>
       printed_token_names_known tab (argument_tokens f) \<and> list_all (source_token_valid tab) rest"
  using scope
proof
  assume ordinary: "source_value_argument e"
  show ?thesis using read_source_value_argument[OF read ordinary source]
    unfolding source_argument_form_def by blast
next
  assume control: "source_closed_control_supported e"
  obtain k where k: "k < n" "read_prefix k tab True input = Some (e,rest)"
    by (rule control_expression_prefix[OF read control])
  have raw: "\<exists>form. printed_control_valid tab form \<and> printed_control_ast form = e \<and>
       printed_token_names_known tab (printed_control_tokens form) \<and>
       \<not> ty_starts (ty_sym '';'') (printed_control_tokens form) \<and>
       ty_sym '';'' \<notin> set (printed_control_tokens form) \<and>
       (if_branch_ast e \<longrightarrow> ty_starts (token_name ''if'') (printed_control_tokens form)) \<and>
       list_all (source_token_valid tab) rest"
      by (rule read_source_control_prefix[OF _ k source control]; rule read_source_control_block; assumption)
  obtain f where valid: "printed_control_valid tab f" and ast: "printed_control_ast f = e"
    and known: "printed_token_names_known tab (printed_control_tokens f)"
    and rest: "list_all (source_token_valid tab) rest"
    using raw by blast
  let ?f = "\<lparr>argument_ast = printed_control_ast f, argument_text = printed_control_text f,
       argument_tokens = printed_control_tokens f, argument_steps = printed_control_steps f\<rparr>"
  have print: "expression_text tab 0 (printed_control_ast f) = printed_control_text f"
    using valid by (simp add: printed_control_valid_def parenthesize_def)
  have scan: "scans_as (printed_control_steps f) (printed_control_text f) (printed_control_tokens f)"
    using valid unfolding printed_control_valid_def scans_as_def by blast
  have arg: "printed_argument_valid tab ?f"
    using print scan printed_control_operand[OF valid] valid
    by (simp add: printed_argument_valid_def printed_control_valid_def)
  show ?thesis using arg known ast rest by (intro exI[of _ ?f]; simp)
qed

end

end
