theory Roundtrip_Control_Condition_Images
  imports Roundtrip_Source_Control_Blocks
begin

context begin

private lemma as_condition_argument:
  assumes "expression_image tab e \<and> list_all (source_token_valid tab) rest"
  obtains a where "source_argument_form tab a e" "list_all (source_token_valid tab) rest"
proof -
  obtain a where a: "source_argument_form tab a e" using assms expression_image_argument by blast
  show thesis by (rule that[OF a]; use assms in simp)
qed

lemma image_if_condition_parts:
  assumes read: "read_prefix fuel tab records tokens = Some (expr_node (EIf condition yes alt),rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and child: "\<And>n q ts e rest. n < fuel \<Longrightarrow>
       read_expr n tab False q ts = Some (e,rest) \<Longrightarrow> list_all (source_token_valid tab) ts \<Longrightarrow>
       expression_image tab e \<and> list_all (source_token_valid tab) rest"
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
    using as_condition_argument[OF child[OF small condition input_source]] by blast
  have yes: "source_token_valid tab (Group Curly ys)" and after: "list_all (source_token_valid tab) after"
    using after by simp_all
  have inner: "list_all (source_token_valid tab) ys" by (rule source_valid_curly[OF yes])
  have split: "ts = [token_name ''if''] @ input" unfolding input by simp
  have keyword: "printed_token_names_known tab [token_name ''if'']"
    by (rule source_prefix_names_known[OF source split])
  show thesis by (rule that[OF small body inner guard keyword alt after remaining])
qed

lemma image_if_let_parts:
  assumes read: "read_prefix fuel tab records tokens = Some (expr_node (EIfLet pat condition yes alt),rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and child: "\<And>n q ts e rest. n < fuel \<Longrightarrow>
       read_expr n tab False q ts = Some (e,rest) \<Longrightarrow> list_all (source_token_valid tab) ts \<Longrightarrow>
       expression_image tab e \<and> list_all (source_token_valid tab) rest"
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
    using as_condition_argument[OF child[OF small condition rhs]] by blast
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

lemma read_if_chain_clause_image:
  assumes parsed: "read_if_clause n tab (read_expr k tab False 4) tokens = Some (c,rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and child: "\<And>ts e rest. read_expr k tab False 4 ts = Some (e,rest) \<Longrightarrow>
       list_all (source_token_valid tab) ts \<Longrightarrow>
       expression_image tab e \<and> list_all (source_token_valid tab) rest"
  shows "\<exists>f. source_chain_clause_form tab f c \<and> list_all (source_token_valid tab) rest"
proof -
  obtain p e where c: "c = (p,e)" by (cases c)
  show ?thesis
  proof (cases "ty_starts (token_name ''let'') tokens")
    case False
    have p: "p = None" and parse: "read_expr k tab False 4 tokens = Some (e,rest)"
      using parsed unfolding c read_if_clause_def using False
      by (auto simp: map_option_eq_Some apfst_def split: prod.splits)+
    obtain expr where expr: "source_argument_form tab expr e" "list_all (source_token_valid tab) rest"
      using as_condition_argument[OF child[OF parse source]] by blast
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
      using as_condition_argument[OF child[OF rhs rhs_src]] by blast
    have kw: "printed_token_names_known tab [token_name ''let'']"
    proof (rule source_prefix_names_known[OF source])
      show "tokens = [token_name ''let''] @ payload" unfolding shape by simp
    qed
    show ?thesis using expr h kw unfolding c p
      by (intro exI[of _ "(Some h,expr)"]; simp add: source_chain_clause_form_def all_opt_def printed_token_names_known_def)
  qed
qed

lemma read_if_chain_images:
  assumes read: "read_if_chain count (read_if_clause n tab (read_expr k tab False 4)) tokens = Some (cs,rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and child: "\<And>ts e rest. read_expr k tab False 4 ts = Some (e,rest) \<Longrightarrow>
       list_all (source_token_valid tab) ts \<Longrightarrow>
       expression_image tab e \<and> list_all (source_token_valid tab) rest"
  shows "\<exists>fs. list_all2 (source_chain_clause_form tab) fs cs \<and> list_all (source_token_valid tab) rest"
  using read source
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
    obtain f where f: "source_chain_clause_form tab f c" "list_all (source_token_valid tab) after"
    proof -
      have "\<exists>f. source_chain_clause_form tab f c \<and> list_all (source_token_valid tab) after"
        by (rule read_if_chain_clause_image[OF c Suc.prems(2)]; rule child; assumption)
      then show thesis using that by blast
    qed
    show ?thesis using f unfolding cs remaining by (intro exI[of _ "[f]"]; simp)
  next
    case True
    obtain xs where xs: "cs = c # xs"
      and tail: "read_if_chain count ?reader (tl after) = Some (xs,rest)"
      using action True by (auto simp: map_option_eq_Some apfst_def split: prod.splits)
    obtain f where f: "source_chain_clause_form tab f c" "list_all (source_token_valid tab) after"
    proof -
      have "\<exists>f. source_chain_clause_form tab f c \<and> list_all (source_token_valid tab) after"
        by (rule read_if_chain_clause_image[OF c Suc.prems(2)]; rule child; assumption)
      then show thesis using that by blast
    qed
    have rest: "list_all (source_token_valid tab) (tl after)" using f(2) by (cases after; simp)
    obtain fs where fs: "list_all2 (source_chain_clause_form tab) fs xs" "list_all (source_token_valid tab) rest"
      using Suc.IH[OF tail rest] by blast
    show ?thesis using f fs unfolding xs by (intro exI[of _ "f # fs"]; simp)
  qed
qed

lemma image_if_chain_parts:
  assumes read: "read_prefix fuel tab records tokens = Some (expr_node (EIfLetChain clauses yes alt),rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and child: "\<And>n q ts e rest. n < fuel \<Longrightarrow>
       read_expr n tab False q ts = Some (e,rest) \<Longrightarrow> list_all (source_token_valid tab) ts \<Longrightarrow>
       expression_image tab e \<and> list_all (source_token_valid tab) rest"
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
  proof -
    have "\<exists>fs. list_all2 (source_chain_clause_form tab) fs clauses \<and>
      list_all (source_token_valid tab) (Group Curly ys # after)"
      by (rule read_if_chain_images[OF chain input_source]; rule child[OF small]; assumption)
    then show thesis using that by blast
  qed
  have inside: "list_all (source_token_valid tab) ys" and after: "list_all (source_token_valid tab) after"
    using rest by (simp_all add: source_token_valid_def list_all_iff)
  have first: "ts = [token_name ''if''] @ input" unfolding input by simp
  have if_word: "printed_token_names_known tab [token_name ''if'']"
    by (rule source_prefix_names_known[OF lexed first])
  note forms = chain_forms_match[OF form]
  have more: "1 < length fs" using count unfolding forms(2)[symmetric] by simp
  show thesis by (rule that[OF small body inside forms(1,2) more bind[folded forms(2)] forms(3) if_word alternate after remaining])
qed

lemma image_match_expression_parts:
  assumes read: "read_prefix fuel tab records tokens = Some (expr_node (EMatch e arms),rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and child: "\<And>n q ts e rest. n < fuel \<Longrightarrow>
       read_expr n tab False q ts = Some (e,rest) \<Longrightarrow> list_all (source_token_valid tab) ts \<Longrightarrow>
       expression_image tab e \<and> list_all (source_token_valid tab) rest"
  obtains n ts subject where "n < fuel" "read_arms n tab ts = Some arms"
    "list_all (source_token_valid tab) ts" "source_argument_form tab subject e"
    "printed_token_names_known tab [token_name ''match'']" "list_all (source_token_valid tab) rest"
proof -
  let ?ast = "expr_node (EMatch e arms)"
  have block: "block_expression ?ast" by (simp add: expr_node_def)
  obtain m records' input rem where m: "m \<le> fuel" and start: "starts_block_expression input"
    and parsed: "read_prefix m tab records' input = Some (?ast,rem)"
    and input_source: "list_all (source_token_valid tab) input"
    and remainder: "rem = rest \<or> list_all (source_token_valid tab) rest"
    using source_written_block_prefix[OF read source block] by blast
  obtain n where suc: "m = Suc n" using parsed by (cases m; auto)
  have small: "n < fuel" using m suc by arith
  obtain more where input: "input = token_name ''match'' # more"
    by (rule written_match_tokens[OF parsed[unfolded suc] start])
  obtain ts where subject: "read_expr n tab False 0 more = Some (e,Group Curly ts # rem)"
    and arms: "read_arms n tab ts = Some arms"
    by (rule match_read_parts[OF parsed[unfolded suc input]])
  have src: "list_all (source_token_valid tab) more" using input_source unfolding input by simp
  obtain subject where subject: "source_argument_form tab subject e"
    and remaining: "list_all (source_token_valid tab) (Group Curly ts # rem)"
    using as_condition_argument[OF child[OF small subject src]] by blast
  have ts: "list_all (source_token_valid tab) ts" using remaining by (simp add: source_valid_curly)
  have rest: "list_all (source_token_valid tab) rest" using remaining remainder by auto
  have first: "input = [token_name ''match''] @ more" unfolding input by simp
  have word: "printed_token_names_known tab [token_name ''match'']"
    by (rule source_prefix_names_known[OF input_source first])
  show thesis by (rule that[OF small arms ts subject word rest])
qed

lemma image_while_parts:
  assumes read: "read_prefix fuel tab records tokens = Some (expr_node (EWhile e body),rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and child: "\<And>n q ts e rest. n < fuel \<Longrightarrow>
       read_expr n tab False q ts = Some (e,rest) \<Longrightarrow> list_all (source_token_valid tab) ts \<Longrightarrow>
       expression_image tab e \<and> list_all (source_token_valid tab) rest"
  obtains n ts subject where "n < fuel" "read_rust_block n tab ts = Some body"
    "list_all (source_token_valid tab) ts" "source_argument_form tab subject e"
    "printed_token_names_known tab [token_name ''while'']" "list_all (source_token_valid tab) rest"
proof -
  let ?ast = "expr_node (EWhile e body)"
  have block: "block_expression ?ast" by (simp add: expr_node_def)
  obtain m records' input rem where m: "m \<le> fuel" and start: "starts_block_expression input"
    and parsed: "read_prefix m tab records' input = Some (?ast,rem)"
    and input_source: "list_all (source_token_valid tab) input"
    and remainder: "rem = rest \<or> list_all (source_token_valid tab) rest"
    using source_written_block_prefix[OF read source block] by blast
  obtain n where suc: "m = Suc n" using parsed by (cases m; auto)
  have small: "n < fuel" using m suc by arith
  obtain more where input: "input = token_name ''while'' # more"
    by (rule bare_while_source[OF parsed[unfolded suc] start])
  obtain ts where subject: "read_expr n tab False 0 more = Some (e,Group Curly ts # rem)"
    and body: "read_rust_block n tab ts = Some body"
    by (rule source_while_prefix[OF parsed[unfolded suc input]])
  have src: "list_all (source_token_valid tab) more" using input_source unfolding input by simp
  obtain subject where subject: "source_argument_form tab subject e"
    and remaining: "list_all (source_token_valid tab) (Group Curly ts # rem)"
    using as_condition_argument[OF child[OF small subject src]] by blast
  have ts: "list_all (source_token_valid tab) ts" using remaining by (simp add: source_valid_curly)
  have rest: "list_all (source_token_valid tab) rest" using remaining remainder by auto
  have first: "input = [token_name ''while''] @ more" unfolding input by simp
  have word: "printed_token_names_known tab [token_name ''while'']"
    by (rule source_prefix_names_known[OF input_source first])
  show thesis by (rule that[OF small body ts subject word rest])
qed

private lemma match_guard_image:
  assumes src: "all_opt (list_all (source_token_valid tab)) tokens"
    and read: "(case tokens of None \<Rightarrow> Some None
       | Some ts \<Rightarrow> map_option Some (whole (read_expr n tab True 0) ts)) = Some guard"
    and child: "\<And>ts e. read_expr n tab True 0 ts = Some (e,[]) \<Longrightarrow>
       list_all (source_token_valid tab) ts \<Longrightarrow> expression_image tab e"
  shows "\<exists>g. all_opt (match_guard_valid tab) g \<and>
    all_opt (\<lambda>f. printed_token_names_known tab (argument_tokens f)) g \<and> map_option argument_ast g = guard \<and>
    (g = None \<longleftrightarrow> tokens = None)"
proof (cases tokens)
  case None
  have "guard = None" using read unfolding None by simp
  then show ?thesis unfolding None by (intro exI[of _ None]; simp add: all_opt_def)
next
  case (Some ts)
  obtain e where g: "guard = Some e" and read: "read_expr n tab True 0 ts = Some (e,[])"
    using read unfolding Some whole_def by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: option.splits prod.splits list.splits)
  have tokens: "list_all (source_token_valid tab) ts" using src unfolding Some by (simp add: all_opt_def)
  obtain f where "match_guard_valid tab f" "argument_ast f = e" "printed_token_names_known tab (argument_tokens f)"
  proof -
    obtain f where f: "source_argument_form tab f e" "ty_sym ''=>'' \<notin> set (argument_tokens f)"
      using expression_image_argument[OF child[OF read tokens]] by blast
    have "match_guard_valid tab f" "argument_ast f = e" "printed_token_names_known tab (argument_tokens f)"
      using f by (simp_all add: match_guard_valid_def source_argument_form_def)
    then show thesis by (rule that)
  qed
  then show ?thesis unfolding Some g by (intro exI[of _ "Some f"]; simp add: all_opt_def)
qed

lemma read_match_arm_images:
  assumes read: "read_arms n tab tokens = Some arms"
    and source: "list_all (source_token_valid tab) tokens"
    and build_guard: "\<And>k ts e. k < limit \<Longrightarrow> read_expr k tab True 0 ts = Some (e,[]) \<Longrightarrow>
       list_all (source_token_valid tab) ts \<Longrightarrow> expression_image tab e"
    and body: "\<And>k ts e tail. k < limit \<Longrightarrow>
        read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0) ts = Some (e,tail) \<Longrightarrow>
        list_all (source_token_valid tab) ts \<Longrightarrow>
        \<exists>f. match_rendered_result_valid tab f \<and> match_result_ast f = e \<and>
            printed_token_names_known tab (match_result_tokens f) \<and> list_all (source_token_valid tab) tail"
    and limit: "n \<le> limit"
  shows "\<exists>fs. list_all (case_prod (source_rendered_match_branch tab)) (zip arms fs) \<and>
      length arms = length fs"
  using read source limit
proof (induction n arbitrary: tokens arms)
  case 0
  then have "arms = []" by (cases tokens; simp_all)
  then show ?case by (intro exI[of _ "[]"]; simp)
next
  case (Suc n)
  show ?case
  proof (cases arms)
    case Nil
    then show ?thesis by (intro exI[of _ "[]"]; simp)
  next
    case (Cons a rest)
    obtain p g e where a: "a = Arm p g e" by (cases a)
    obtain left condition rhs tail more where pattern: "read_pattern (ty_fuel tokens) tab left = Some p"
      and guard: "(case condition of None \<Rightarrow> Some None
       | Some ts \<Rightarrow> map_option Some (whole (read_expr n tab True 0) ts)) = Some g"
      and expr: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) rhs = Some (e,tail)"
      and rest: "read_arms n tab more = Some rest"
      and more: "more = (if tail = [] then [] else if ty_starts (ty_sym '','') tail then tl tail else tail)"
      and src: "list_all (source_token_valid tab) left" "all_opt (list_all (source_token_valid tab)) condition"
        "list_all (source_token_valid tab) rhs"
      and word: "condition \<noteq> None \<longrightarrow> printed_token_names_known tab [token_name ''if'']"
      by (rule read_first_match_branch[OF Suc.prems(1)[unfolded Cons a] Suc.prems(2)])
    obtain pf where pf: "match_rendered_pattern_valid tab pf" "match_pattern_ast pf = p"
        "printed_token_names_known tab (match_pattern_tokens pf)"
      by (rule read_source_match_pattern[OF pattern src(1)])
    have small: "n < limit" using Suc.prems(3) by arith
    obtain gf where gf: "all_opt (match_guard_valid tab) gf"
        "all_opt (\<lambda>f. printed_token_names_known tab (argument_tokens f)) gf" "map_option argument_ast gf = g"
        "gf = None \<longleftrightarrow> condition = None"
    proof -
      have "\<exists>gf. all_opt (match_guard_valid tab) gf \<and>
        all_opt (\<lambda>f. printed_token_names_known tab (argument_tokens f)) gf \<and>
        map_option argument_ast gf = g \<and> (gf = None \<longleftrightarrow> condition = None)"
        by (rule match_guard_image[OF src(2) guard]; rule build_guard[OF small]; assumption)
      then show thesis using that by blast
    qed
    obtain ef where ef: "match_rendered_result_valid tab ef" "match_result_ast ef = e"
        "printed_token_names_known tab (match_result_tokens ef)" "list_all (source_token_valid tab) tail"
      using body[OF small expr src(3)] by blast
    let ?f = "canonical_match_branch pf gf ef"
    have valid: "rendered_branch_valid tab ?f"
      by (rule canonical_match_branch_valid[OF pf(1) gf(1) ef(1)])
    have ast: "rendered_branch_ast ?f = a"
      unfolding a canonical_match_branch_def rendered_branch_ast_def printed_match_branch_ast_def
      by (simp only: rendered_match_branch.select_convs match_branch_form.select_convs match_rendered_pattern.select_convs pf(2) gf(3) ef(2))
    have known_g: "printed_token_names_known tab (case_option [] (\<lambda>ts. token_name ''if'' # ts) (match_guard_tokens gf))"
      using gf(2,4) word by (cases gf; simp add: match_guard_tokens_def all_opt_def printed_token_names_known_def)
    have known: "printed_token_names_known tab (rendered_branch_tokens ?f)"
      using known_g pf(3) ef(3) by (simp add: rendered_branch_tokens_def printed_match_branch_tokens_def
         canonical_match_branch_def match_branch_tokens_def match_branch_head_tokens_def
         printed_token_names_known_def list_all_append ty_sym_def)
    have more_source: "list_all (source_token_valid tab) more"
      using ef(4) unfolding more by (cases tail; simp)
    obtain fs where fs: "list_all (case_prod (source_rendered_match_branch tab)) (zip rest fs)" "length rest = length fs"
      using Suc.IH[OF rest more_source less_imp_le[OF small]] by blast
    have one: "source_rendered_match_branch tab a ?f"
      unfolding source_rendered_match_branch_def using valid ast known by blast
    show ?thesis unfolding Cons using one fs
      by (intro exI[of _ "?f # fs"]; simp)
  qed
qed

private lemma read_if_branch_shape:
  assumes "read_if_condition n tab weak strong input = Some (mk,remaining)"
  shows "(\<exists>c. mk = EIf c) \<or> (\<exists>p c. mk = EIfLet p c) \<or> (\<exists>cs. mk = EIfLetChain cs)"
  using assms unfolding read_if_condition_def
  by (auto simp: Let_def apfst_def map_option_eq_Some split: if_splits option.splits prod.splits)

lemma read_bare_control_shape:
  assumes "read_prefix n tab records ts = Some (e,rest)" "starts_block_expression ts"
  shows "(\<exists>c b. e = expr_node (EWhile c b)) \<or>
     (\<exists>repeat b. e = expr_node (native_block_node repeat b)) \<or>
     (\<exists>c yes alt. e = expr_node (EIf c yes alt)) \<or>
     (\<exists>p c yes alt. e = expr_node (EIfLet p c yes alt)) \<or>
     (\<exists>cs yes alt. e = expr_node (EIfLetChain cs yes alt)) \<or>
     (\<exists>c arms. e = expr_node (EMatch c arms))"
proof -
  obtain k where n: "n = Suc k" using assms(1) by (cases n; auto)
  obtain t tail where ts: "ts = t # tail" using assms(2) by (cases ts; auto)
  have shape: "(\<exists>s. t = Atom NameTok s \<and> s \<in> set [''if'', ''match'', ''loop'', ''while''])
       \<or> (\<exists>inner. t = Group Curly inner)"
  proof (cases t)
    case (Atom k s)
    with assms(2)[unfolded ts] show ?thesis by (cases k; auto)
  next
    case (Group d inner)
    with assms(2)[unfolded ts] show ?thesis by (cases d; auto)
  qed
  note read = assms(1)[unfolded n ts]
  show ?thesis using shape
  proof (elim disjE exE conjE)
    fix s assume t: "t = Atom NameTok s" and s: "s \<in> set [''if'', ''match'', ''loop'', ''while'']"
    from s have cases: "s = ''if'' \<or> s = ''match'' \<or> s = ''loop'' \<or> s = ''while''" by simp
    from cases show ?thesis
    proof (elim disjE)
      assume "s = ''if''"
      with read[unfolded t] obtain mk more yes alt where mk: "read_if_condition (ty_fuel ts) tab (read_expr k tab False 0)
          (read_expr k tab False (Suc (snd (write_operator OpAnd)))) tail = Some (mk,more)"
        and e: "e = expr_node (mk yes alt)"
        unfolding ts t by (subst (asm) read_prefix.simps(2); auto simp: Let_def read_lit_def
            Option.bind_eq_Some_conv split: prod.splits del: read_rust_block.simps read_if_else.simps)
      show ?thesis using read_if_branch_shape[OF mk] unfolding e by blast
    next
      assume s: "s = ''match''"
      from read[unfolded t s] show ?thesis
        by (subst (asm) read_prefix.simps(2); auto simp: Let_def read_lit_def Option.bind_eq_Some_conv
            split: prod.splits del: read_rust_block.simps read_arms.simps)
    next
      assume s: "s = ''loop''"
      from read[unfolded t s] obtain b where e: "e = expr_node (ELoop b)"
        by (subst (asm) read_prefix.simps(2); auto simp: Let_def read_lit_def Option.bind_eq_Some_conv
            split: prod.splits del: read_rust_block.simps)
      show ?thesis by (rule disjI2; rule disjI1; rule exI[of _ True]; rule exI[of _ b]; simp add: e native_block_node_def)
    next
      assume s: "s = ''while''"
      from read[unfolded t s] show ?thesis
        by (subst (asm) read_prefix.simps(2); auto simp: Let_def read_lit_def Option.bind_eq_Some_conv
            split: prod.splits del: read_rust_block.simps)
    qed
  next
    fix inner assume t: "t = Group Curly inner"
    from read[unfolded t] obtain b where e: "e = expr_node (EBlock b)"
      by (subst (asm) read_prefix.simps(2); auto simp: Let_def read_lit_def map_option_eq_Some del: read_rust_block.simps)
    show ?thesis by (rule disjI2; rule disjI1; rule exI[of _ False]; rule exI[of _ b]; simp add: e native_block_node_def)
  qed
qed

lemma read_if_else_kind:
  assumes "read_if_else n tab ts = Some (Some e,rest)"
  shows "(\<exists>b. e = expr_node (EBlock b)) \<or> if_branch_ast e"
proof -
  obtain k where n: "n = Suc k" using assms by (cases n; auto)
  let ?word = "token_name ''if''"
  obtain first more where ts: "ts = first # more" using assms[unfolded n] by (cases ts; simp)
  note read = assms[unfolded n ts]
  have cases:
    "(\<exists>b. e = expr_node (EBlock b)) \<or>
     (\<exists>more. read_prefix k tab True (?word # more) = Some (e,rest))"
  proof (cases more)
    case Nil
    show ?thesis using read[unfolded Nil] by (simp split: if_splits)
  next
    case (Cons t tail)
    have key: "ty_same_atom ?word t \<Longrightarrow> t = ?word" by (cases t; simp add: token_name_def)
    show ?thesis
    proof (cases t)
      case (Atom kind word)
      show ?thesis using read[unfolded Cons Atom]
        by (cases kind; auto simp: token_name_def map_option_eq_Some apfst_def split: if_splits prod.splits del: read_prefix.simps)
    next
      case (Group d body)
      show ?thesis using read[unfolded Cons Group]
        by (cases d; auto simp: token_name_def map_option_eq_Some apfst_def split: if_splits prod.splits del: read_prefix.simps)
    qed
  qed
  show ?thesis using cases
  proof (elim disjE exE)
    fix b assume "e = expr_node (EBlock b)" then show ?thesis by blast
  next
    fix more assume parsed: "read_prefix k tab True (?word # more) = Some (e,rest)"
    obtain f where k: "k = Suc f" using parsed by (cases k; auto)
    obtain mk suffix yes alt where mk: "read_if_condition (ty_fuel (?word # more)) tab (read_expr f tab False 0)
        (read_expr f tab False (Suc (snd (write_operator OpAnd)))) more = Some (mk,suffix)"
      and e: "e = expr_node (mk yes alt)" using parsed[unfolded k token_name_def]
      by (subst (asm) read_prefix.simps(2); auto simp: token_name_def Let_def read_lit_def Option.bind_eq_Some_conv
        split: prod.splits del: read_rust_block.simps read_if_else.simps)
    show ?thesis using read_if_branch_shape[OF mk] by (auto simp: if_branch_ast_def e expr_node_def)
  qed
qed

lemma read_match_control_image:
  assumes read: "read_prefix fuel tab records tokens = Some (expr_node (EMatch e arms),rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and child: "\<And>n q ts e rest. n < fuel \<Longrightarrow>
       read_expr n tab False q ts = Some (e,rest) \<Longrightarrow> list_all (source_token_valid tab) ts \<Longrightarrow>
       expression_image tab e \<and> list_all (source_token_valid tab) rest"
    and guard: "\<And>n ts e. n < fuel \<Longrightarrow>
       read_expr n tab True 0 ts = Some (e,[]) \<Longrightarrow> list_all (source_token_valid tab) ts \<Longrightarrow>
       expression_image tab e"
    and body: "\<And>k ts e tail. k < fuel \<Longrightarrow>
        read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0) ts = Some (e,tail) \<Longrightarrow>
        list_all (source_token_valid tab) ts \<Longrightarrow>
        \<exists>f. match_rendered_result_valid tab f \<and> match_result_ast f = e \<and>
            printed_token_names_known tab (match_result_tokens f) \<and> list_all (source_token_valid tab) tail"
  obtains f where "printed_control_valid tab f" "printed_control_ast f = expr_node (EMatch e arms)"
    "printed_token_names_known tab (printed_control_tokens f)"
    "ty_sym '';'' \<notin> set (printed_control_tokens f)"
    "ty_sym ''=>'' \<notin> set (printed_control_tokens f)" "last (printed_control_tokens f) \<noteq> ty_sym '',''"
    "list_all (source_token_valid tab) rest"
proof -
  obtain n ts subject where sub: "n < fuel" "read_arms n tab ts = Some arms"
    "list_all (source_token_valid tab) ts" "source_argument_form tab subject e"
    "printed_token_names_known tab [token_name ''match'']" "list_all (source_token_valid tab) rest"
    by (rule image_match_expression_parts[OF read source]; (assumption | rule child; assumption))
  have forms: "\<exists>fs. list_all (case_prod (source_rendered_match_branch tab)) (zip arms fs) \<and>
      length arms = length fs"
  proof (rule read_match_arm_images[OF sub(2,3) _ _ less_imp_le[OF sub(1)]])
    fix k ts e
    assume n: "k < fuel" and read: "read_expr k tab True 0 ts = Some (e,[])" and source: "list_all (source_token_valid tab) ts"
    show "expression_image tab e" by (rule guard[OF n read source])
  next
    fix k ts e tail
    assume "k < fuel"
      "read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0) ts = Some (e,tail)"
      "list_all (source_token_valid tab) ts"
    then show "\<exists>f. match_rendered_result_valid tab f \<and> match_result_ast f = e \<and>
      printed_token_names_known tab (match_result_tokens f) \<and> list_all (source_token_valid tab) tail"
      by (rule body)
  qed
  then obtain fs where pairs: "list_all (case_prod (source_rendered_match_branch tab)) (zip arms fs)"
    and count: "length arms = length fs" by blast
  have fs: "list_all (rendered_branch_valid tab) fs" "map rendered_branch_ast fs = arms"
    "list_all (printed_token_names_known tab \<circ> rendered_branch_tokens) fs"
    using match_branch_certificates[OF pairs count] by blast+
  have subject: "condition_argument_valid tab subject" "argument_ast subject = e"
    "printed_token_names_known tab (argument_tokens subject)"
    using sub(4) unfolding source_argument_form_def condition_argument_valid_def by simp_all
  let ?f = "rendered_match_expression subject fs"
  have ok: "printed_control_valid tab ?f" by (rule rendered_match_expression_valid[OF subject(1) fs(1)])
  have ast: "printed_control_ast ?f = expr_node (EMatch e arms)"
    by (simp add: rendered_match_expression_def subject(2) fs(2))
  have known: "printed_token_names_known tab (printed_control_tokens ?f)"
    using sub(5) subject(3) rendered_match_arms_names[OF fs(3)]
    by (simp add: rendered_match_expression_def rendered_match_head_tokens_def printed_token_names_known_def)
  have markers: "ty_sym '';'' \<notin> set (printed_control_tokens ?f)" "ty_sym ''=>'' \<notin> set (printed_control_tokens ?f)"
    "last (printed_control_tokens ?f) \<noteq> ty_sym '',''"
    by (simp_all add: rendered_match_expression_def rendered_match_head_tokens_def token_name_def ty_sym_def)
  show thesis by (rule that[OF ok ast known markers sub(6)])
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

private lemma binding_head_arrow:
  assumes "condition_pattern_valid tab p"
  shows "Atom PunctTok ''=>'' \<notin> set (match_pattern_tokens p)"
  using assms unfolding condition_pattern_valid_def match_rendered_pattern_valid_def ty_sym_def by simp

private lemma binding_chain_arrow:
  assumes "list_all (chain_clause_valid tab) fs"
  shows "Atom PunctTok ''=>'' \<notin> set (printed_if_chain_tokens fs)"
proof -
  have clause: "Atom PunctTok ''=>'' \<notin> set (chain_clause_tokens f)" if "chain_clause_valid tab f" for f
    using that unfolding chain_clause_valid_def chain_clause_tokens_def chain_clause_prefix_tokens_def
    by (cases "fst f"; auto simp: all_opt_def token_name_def ty_sym_def dest: binding_head_arrow)
  show ?thesis using assms unfolding printed_if_chain_tokens_def
    by (induction fs; auto simp: ty_sym_def dest: clause)
qed

definition control_image where
  "control_image tab f e =
    (printed_control_valid tab f \<and> printed_control_ast f = e \<and>
     printed_token_names_known tab (printed_control_tokens f) \<and>
     ty_sym '';'' \<notin> set (printed_control_tokens f) \<and>
     ty_sym ''=>'' \<notin> set (printed_control_tokens f) \<and>
     last (printed_control_tokens f) \<noteq> ty_sym '','' \<and>
     (if_branch_ast e \<longrightarrow> ty_starts (token_name ''if'') (printed_control_tokens f)))"

lemma read_bare_control_image:
  assumes prefix: "read_prefix n tab records ts = Some (e,rest)"
    and tokens: "list_all (source_token_valid tab) ts" and starts: "starts_block_expression ts"
    and body_IH: "\<And>k tokens b. k < n \<Longrightarrow> read_rust_block k tab tokens = Some b \<Longrightarrow>
       list_all (source_token_valid tab) tokens \<Longrightarrow> \<exists>form. source_printed_body_form tab form b"
    and expr_IH: "\<And>k rec q tokens e rest. k < n \<Longrightarrow> read_expr k tab rec q tokens = Some (e,rest) \<Longrightarrow>
       list_all (source_token_valid tab) tokens \<Longrightarrow>
       expression_image tab e \<and> list_all (source_token_valid tab) rest"
    and control_IH: "\<And>k tokens e rest. k < n \<Longrightarrow> read_prefix k tab True tokens = Some (e,rest) \<Longrightarrow>
       list_all (source_token_valid tab) tokens \<Longrightarrow> block_expression e \<Longrightarrow>
       \<exists>f. control_image tab f e \<and> list_all (source_token_valid tab) rest"
    and arm_IH: "\<And>k tokens e rest. k < n \<Longrightarrow>
      read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0) tokens = Some (e,rest) \<Longrightarrow>
      list_all (source_token_valid tab) tokens \<Longrightarrow>
      \<exists>f. match_rendered_result_valid tab f \<and> match_result_ast f = e \<and>
       printed_token_names_known tab (match_result_tokens f) \<and> list_all (source_token_valid tab) rest"
  shows "\<exists>form. control_image tab form e \<and> list_all (source_token_valid tab) rest"
proof -
  have alternate_form: "\<exists>f. all_opt (printed_alternate_valid tab) f \<and> map_option printed_else_ast f = alt \<and>
     printed_token_names_known tab (case_option [] printed_else_tokens f) \<and>
     ty_sym '';'' \<notin> set (case_option [] printed_else_tokens f) \<and>
     ty_sym ''=>'' \<notin> set (case_option [] printed_else_tokens f) \<and>
     all_opt (\<lambda>a. last (printed_else_tokens a) \<noteq> ty_sym '','') f \<and> list_all (source_token_valid tab) rem"
    if inner: "k < n"
    and after: "read_if_else k tab after = Some (alt,rem)" "list_all (source_token_valid tab) after"
    for k alt after rem
  proof (cases alt)
    case None
    have rem: "after = rem" by (rule source_if_no_alternate[OF after(1)[unfolded None]])
    show ?thesis using after(2) unfolding None rem
      by (intro exI[of _ None]; simp add: all_opt_def printed_token_names_known_def)
  next
    case (Some a)
    have kind: "(\<exists>b. a = expr_node (EBlock b)) \<or> if_branch_ast a"
      by (rule read_if_else_kind[OF after(1)[unfolded Some]])
    show ?thesis
    proof (cases "\<exists>b. a = expr_node (EBlock b)")
      case True
      then obtain b where a: "a = expr_node (EBlock b)" by blast
      obtain f ts where f: "f < k" "read_rust_block f tab ts = Some b" "list_all (source_token_valid tab) ts"
        and else_word: "printed_token_names_known tab [token_name ''else'']"
        and remaining: "list_all (source_token_valid tab) rem"
        by (rule source_if_alternate_curly[OF after(1)[unfolded Some a] after(2)])
      obtain candidate where candidate: "source_printed_body_form tab candidate b"
        using body_IH[OF less_trans[OF f(1) inner] f(2,3)] by blast
      show ?thesis using candidate else_word remaining unfolding source_printed_body_form_def
        by (intro exI[of _ "Some (ElseBlock candidate)"]; simp add: Some a all_opt_def
            printed_else_tokens_def printed_token_names_known_def list_all_append token_name_def ty_sym_def)
    next
      case False
      have is_if: "if_branch_ast a" using kind False by blast
      have not_block: "a \<noteq> expr_node (EBlock b)" for b using False by blast
      obtain f ts where f: "f < k" "read_prefix f tab True ts = Some (a,rem)"
        "list_all (source_token_valid tab) ts"
        and else_word: "printed_token_names_known tab [token_name ''else'']"
        using source_if_alternate_nested[OF after(1)[unfolded Some] after(2) not_block] by blast
      have below: "f < n" by (rule less_trans[OF f(1) inner])
      have block: "block_expression a" using is_if by (cases a; auto simp: if_branch_ast_def split: ekind.splits)
      obtain candidate where candidate: "printed_control_valid tab candidate" "printed_control_ast candidate = a"
        "printed_token_names_known tab (printed_control_tokens candidate)"
        "ty_sym '';'' \<notin> set (printed_control_tokens candidate)"
        "ty_sym ''=>'' \<notin> set (printed_control_tokens candidate)"
        "last (printed_control_tokens candidate) \<noteq> ty_sym '',''"
        "ty_starts (token_name ''if'') (printed_control_tokens candidate)"
        and remaining: "list_all (source_token_valid tab) rem"
        using control_IH[OF below f(2,3) block] is_if unfolding control_image_def by blast
      have nonempty: "printed_control_tokens candidate \<noteq> []"
        using candidate(1) unfolding printed_control_valid_def by blast
      show ?thesis using candidate else_word remaining is_if nonempty
        by (intro exI[of _ "Some (ElseIf candidate)"]; simp add: Some all_opt_def
            printed_else_tokens_def printed_token_names_known_def list_all_append token_name_def ty_sym_def)
    qed
  qed
  from read_bare_control_shape[OF prefix starts] show ?thesis
  proof (elim disjE)
    assume "\<exists>c b. e = expr_node (EWhile c b)"
    then obtain c b where e: "e = expr_node (EWhile c b)" by blast
    obtain k inner g where k: "k < n" "read_rust_block k tab inner = Some b"
      "list_all (source_token_valid tab) inner"
      and g: "source_argument_form tab g c" and kw: "printed_token_names_known tab [token_name ''while'']"
      and rest: "list_all (source_token_valid tab) rest"
      by (rule image_while_parts[OF prefix[unfolded e] tokens]; (assumption | rule expr_IH; assumption))
    obtain f where f: "source_printed_body_form tab f b"
      using body_IH[OF k(1,2,3)] by blast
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
    have arrow: "ty_sym ''=>'' \<notin> set (printed_control_tokens ?form)"
      by (simp add: while_block_expression_def printed_while_tokens_def token_name_def ty_sym_def)
    have last: "last (printed_control_tokens ?form) \<noteq> ty_sym '',''"
      by (simp add: while_block_expression_def printed_while_tokens_def token_name_def ty_sym_def)
    have start: "\<not> ty_starts (ty_sym '';'') (printed_control_tokens ?form)"
      by (simp add: while_block_expression_def printed_while_tokens_def token_name_def ty_sym_def)
    have non_if: "\<not> if_branch_ast e" by (simp add: e if_branch_ast_def expr_node_def)
    show ?thesis unfolding control_image_def using clean arrow last valid names rest equal start non_if by blast
  next
    assume "\<exists>repeat b. e = expr_node (native_block_node repeat b)"
    then obtain repeat b where e: "e = expr_node (native_block_node repeat b)" by blast
    obtain k inner where k: "k < n" "read_rust_block k tab inner = Some b"
      "list_all (source_token_valid tab) inner"
      and kw: "repeat \<Longrightarrow> printed_token_names_known tab [token_name ''loop'']"
      and rest: "list_all (source_token_valid tab) rest"
      using source_native_block_parts[OF prefix[unfolded e] tokens] by blast
    obtain f where f: "source_printed_body_form tab f b"
      using body_IH[OF k(1,2,3)] by blast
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
    have arrow: "ty_sym ''=>'' \<notin> set (printed_control_tokens ?form)"
      by (cases repeat; simp add: native_block_expression_def native_block_tokens_def token_name_def ty_sym_def)
    have last: "last (printed_control_tokens ?form) \<noteq> ty_sym '',''"
      by (cases repeat; simp add: native_block_expression_def native_block_tokens_def token_name_def ty_sym_def)
    have start: "\<not> ty_starts (ty_sym '';'') (printed_control_tokens ?form)"
      by (cases repeat; simp add: native_block_expression_def native_block_tokens_def token_name_def ty_sym_def)
    have non_if: "\<not> if_branch_ast e"
      by (cases repeat; simp add: e native_block_node_def if_branch_ast_def expr_node_def)
    show ?thesis unfolding control_image_def using clean arrow last valid names rest equal start non_if by blast
  next
    assume "\<exists>c yes alt. e = expr_node (EIf c yes alt)"
    then obtain c yes alt where e: "e = expr_node (EIf c yes alt)" by blast
    obtain k ys after g rem where k: "k < n" "read_rust_block k tab ys = Some yes" "list_all (source_token_valid tab) ys"
      and g: "source_argument_form tab g c" and kw: "printed_token_names_known tab [token_name ''if'']"
      and after: "read_if_else k tab after = Some (alt,rem)" "list_all (source_token_valid tab) after"
      and outer: "rem = rest \<or> list_all (source_token_valid tab) rest"
      by (rule image_if_condition_parts[OF prefix[unfolded e] tokens]; (assumption | rule expr_IH; assumption))
    obtain then_form where then_form: "source_printed_body_form tab then_form yes"
      using body_IH[OF k(1,2,3)] by blast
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
      "ty_sym ''=>'' \<notin> set (case_option [] printed_else_tokens else_form)"
      "all_opt (\<lambda>a. last (printed_else_tokens a) \<noteq> ty_sym '','') else_form"
      and rest: "list_all (source_token_valid tab) rem"
      using alternate_form[OF k(1) after] by blast
    let ?f = "if_block_expression g then_form else_form"
    have valid: "printed_control_valid tab ?f" by (rule if_block_expression_valid[OF guard(1) branch(1) else_form(1)])
    have equal: "printed_control_ast ?f = e"
      using guard(2) branch(2) else_form(2) by (simp add: if_block_expression_def e)
    have names: "printed_token_names_known tab (printed_control_tokens ?f)"
      using kw guard(3) branch(3) else_form(3)
      by (simp add: if_block_expression_def guarded_block_tokens_def printed_token_names_known_def list_all_append)
    have clean: "ty_sym '';'' \<notin> set (printed_control_tokens ?f)"
      using else_form(4) by (simp add: if_block_expression_def guarded_block_tokens_def token_name_def ty_sym_def)
    have arrow: "ty_sym ''=>'' \<notin> set (printed_control_tokens ?f)"
      using else_form(5) by (simp add: if_block_expression_def guarded_block_tokens_def token_name_def ty_sym_def)
    have last: "last (printed_control_tokens ?f) \<noteq> ty_sym '',''"
      using else_form(6) by (cases else_form; simp add: printed_else_tokens_def all_opt_def if_block_expression_def guarded_block_tokens_def token_name_def ty_sym_def)
    have start: "\<not> ty_starts (ty_sym '';'') (printed_control_tokens ?f)"
      by (simp add: if_block_expression_def guarded_block_tokens_def token_name_def ty_sym_def)
    have condition_head: "ty_starts (token_name ''if'') (printed_control_tokens ?f)"
      by (simp add: if_block_expression_def guarded_block_tokens_def token_name_def)
    show ?thesis unfolding control_image_def using clean arrow last valid equal names start rest outer condition_head by blast
  next
    assume "\<exists>p c yes alt. e = expr_node (EIfLet p c yes alt)"
    then obtain p c yes alt where e: "e = expr_node (EIfLet p c yes alt)" by blast
    obtain k ys after g p_form rem where k: "k < n" "read_rust_block k tab ys = Some yes" "list_all (source_token_valid tab) ys"
      and g: "source_argument_form tab g c" and p_form: "condition_pattern_valid tab p_form" "match_pattern_ast p_form = p"
      and kw: "printed_token_names_known tab (if_let_head_tokens p_form)"
      and after: "read_if_else k tab after = Some (alt,rem)" "list_all (source_token_valid tab) after"
      and outer: "rem = rest \<or> list_all (source_token_valid tab) rest"
      by (rule image_if_let_parts[OF prefix[unfolded e] tokens]; (assumption | rule expr_IH; assumption))
    obtain then_form where then_form: "source_printed_body_form tab then_form yes"
      using body_IH[OF k(1,2,3)] by blast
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
      "ty_sym ''=>'' \<notin> set (case_option [] printed_else_tokens else_form)"
      "all_opt (\<lambda>a. last (printed_else_tokens a) \<noteq> ty_sym '','') else_form"
      and rest: "list_all (source_token_valid tab) rem"
      using alternate_form[OF k(1) after] by blast
    let ?f = "if_let_expression p_form g then_form else_form"
    have valid: "printed_control_valid tab ?f" by (rule if_let_expression_valid[OF p_form(1) guard(1) branch(1) else_form(1)])
    have equal: "printed_control_ast ?f = e"
      using p_form(2) guard(2) branch(2) else_form(2) by (simp add: if_let_expression_def e)
    have names: "printed_token_names_known tab (printed_control_tokens ?f)"
      using kw guard(3) branch(3) else_form(3)
      by (simp add: if_let_expression_def if_let_block_tokens_def printed_token_names_known_def list_all_append)
    have clean: "ty_sym '';'' \<notin> set (printed_control_tokens ?f)"
      using else_form(4) by (simp add: if_let_expression_def if_let_block_tokens_def token_name_def ty_sym_def if_let_head_tokens_def binding_head_clean[OF p_form(1)])
    have arrow: "ty_sym ''=>'' \<notin> set (printed_control_tokens ?f)"
      using else_form(5) by (simp add: if_let_expression_def if_let_block_tokens_def token_name_def ty_sym_def if_let_head_tokens_def binding_head_arrow[OF p_form(1)])
    have last: "last (printed_control_tokens ?f) \<noteq> ty_sym '',''"
      using else_form(6) by (cases else_form; simp add: printed_else_tokens_def all_opt_def if_let_expression_def if_let_block_tokens_def token_name_def ty_sym_def if_let_head_tokens_def)
    have start: "\<not> ty_starts (ty_sym '';'') (printed_control_tokens ?f)"
      by (simp add: if_let_expression_def if_let_block_tokens_def if_let_head_tokens_def token_name_def ty_sym_def)
    have condition_head: "ty_starts (token_name ''if'') (printed_control_tokens ?f)"
      by (simp add: if_let_expression_def if_let_block_tokens_def if_let_head_tokens_def token_name_def)
    show ?thesis unfolding control_image_def using clean arrow last valid equal names start rest outer condition_head by blast
  next
    assume "\<exists>cs yes alt. e = expr_node (EIfLetChain cs yes alt)"
    then obtain cs yes alt where e: "e = expr_node (EIfLetChain cs yes alt)" by blast
    obtain k ys after fs rem where k: "k < n" "read_rust_block k tab ys = Some yes" "list_all (source_token_valid tab) ys"
      and fs: "list_all (chain_clause_valid tab) fs" "map chain_clause_ast fs = cs"
      "1 < length fs" "list_ex (\<lambda>(p,_). p \<noteq> None) (map chain_clause_ast fs)"
      "printed_token_names_known tab (printed_if_chain_tokens fs)"
      and kw: "printed_token_names_known tab [token_name ''if'']"
      and after: "read_if_else k tab after = Some (alt,rem)" "list_all (source_token_valid tab) after"
      and outer: "rem = rest \<or> list_all (source_token_valid tab) rest"
      by (rule image_if_chain_parts[OF prefix[unfolded e] tokens]; (assumption | rule expr_IH; assumption))
    obtain then_form where then_form: "source_printed_body_form tab then_form yes"
      using body_IH[OF k(1,2,3)] by blast
    have branch: "printed_block_valid tab then_form" "printed_block_ast then_form = yes"
      "printed_token_names_known tab (printed_block_tokens then_form)"
      using then_form unfolding source_printed_body_form_def by simp_all
    obtain else_form where else_form: "all_opt (printed_alternate_valid tab) else_form"
      "map_option printed_else_ast else_form = alt"
      "printed_token_names_known tab (case_option [] printed_else_tokens else_form)"
      "ty_sym '';'' \<notin> set (case_option [] printed_else_tokens else_form)"
      "ty_sym ''=>'' \<notin> set (case_option [] printed_else_tokens else_form)"
      "all_opt (\<lambda>a. last (printed_else_tokens a) \<noteq> ty_sym '','') else_form"
      and rest: "list_all (source_token_valid tab) rem"
      using alternate_form[OF k(1) after] by blast
    let ?f = "if_chain_expression fs then_form else_form"
    have valid: "printed_control_valid tab ?f" by (rule if_chain_expression_valid[OF fs(1,3,4) branch(1) else_form(1)])
    have equal: "printed_control_ast ?f = e"
      using fs(2) branch(2) else_form(2) by (simp add: if_chain_expression_def e)
    have names: "printed_token_names_known tab (printed_control_tokens ?f)"
      using kw fs(5) branch(3) else_form(3)
      by (simp add: if_chain_expression_def if_chain_block_tokens_def printed_token_names_known_def list_all_append)
    have clean: "ty_sym '';'' \<notin> set (printed_control_tokens ?f)"
      using else_form(4) by (simp add: if_chain_expression_def if_chain_block_tokens_def token_name_def ty_sym_def binding_chain_clean[OF fs(1)])
    have arrow: "ty_sym ''=>'' \<notin> set (printed_control_tokens ?f)"
      using else_form(5) by (simp add: if_chain_expression_def if_chain_block_tokens_def token_name_def ty_sym_def binding_chain_arrow[OF fs(1)])
    have last: "last (printed_control_tokens ?f) \<noteq> ty_sym '',''"
      using else_form(6) by (cases else_form; simp add: printed_else_tokens_def all_opt_def if_chain_expression_def if_chain_block_tokens_def token_name_def ty_sym_def)
    have start: "\<not> ty_starts (ty_sym '';'') (printed_control_tokens ?f)"
      by (simp add: if_chain_expression_def if_chain_block_tokens_def token_name_def ty_sym_def)
    have condition_head: "ty_starts (token_name ''if'') (printed_control_tokens ?f)"
      by (simp add: if_chain_expression_def if_chain_block_tokens_def token_name_def)
    show ?thesis unfolding control_image_def using clean arrow last valid equal names start rest outer condition_head by blast
  next
    assume "\<exists>c arms. e = expr_node (EMatch c arms)"
    then obtain c arms where match: "e = expr_node (EMatch c arms)" by blast
    obtain f where f: "printed_control_valid tab f" "printed_control_ast f = e"
      "printed_token_names_known tab (printed_control_tokens f)"
      "ty_sym '';'' \<notin> set (printed_control_tokens f)" "ty_sym ''=>'' \<notin> set (printed_control_tokens f)"
      "last (printed_control_tokens f) \<noteq> ty_sym '',''" "list_all (source_token_valid tab) rest"
      unfolding match
    proof (rule read_match_control_image[OF prefix[unfolded match] tokens])
      fix k q input x rest
      assume "k < n" "read_expr k tab False q input = Some (x,rest)" "list_all (source_token_valid tab) input"
      then show "expression_image tab x \<and> list_all (source_token_valid tab) rest" by (rule expr_IH)
    next
      fix k input x
      assume k: "k < n" and parse: "read_expr k tab True 0 input = Some (x,[])" and source: "list_all (source_token_valid tab) input"
      show "expression_image tab x" using expr_IH[OF k parse source] by simp
    next
      fix k input x more
      assume "k < n" "read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0) input = Some (x,more)"
        "list_all (source_token_valid tab) input"
      then show "\<exists>f. match_rendered_result_valid tab f \<and> match_result_ast f = x \<and>
        printed_token_names_known tab (match_result_tokens f) \<and> list_all (source_token_valid tab) more"
        by (rule arm_IH)
    qed
    have "\<not> if_branch_ast e" by (simp add: match if_branch_ast_def expr_node_def)
    then show ?thesis unfolding control_image_def using f by blast
  qed
qed

end

end
