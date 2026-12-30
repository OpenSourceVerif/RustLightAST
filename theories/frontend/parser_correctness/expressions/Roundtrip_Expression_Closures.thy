theory Roundtrip_Expression_Closures
  imports Roundtrip_Expression_Prefixes Roundtrip_Source_Closures Roundtrip_Control_Expressions
begin

context begin

private lemma closure_expression_image:
  assumes print: "\<And>p. expression_text tab p e = parenthesize p 0 xs"
    and lexer: "scans_as k xs ts" "k \<le> length xs"
    and first: "xs \<noteq> []" "\<not> lx_space (hd xs)"
    and head: "expression_tail_tokens ts" "hd ts \<noteq> token_name ''mut''"
      "\<And>rest. \<not> starts_block_expression (ts @ rest)"
    and clean: "ty_sym '';'' \<notin> set ts" "ty_sym ''=>'' \<notin> set ts" "last ts \<noteq> ty_sym '',''"
    and names: "printed_token_names_known tab ts"
    and read: "\<And>n rest. 4 * weight ts + 1 \<le> n \<Longrightarrow> operator_boundary 0 rest \<Longrightarrow>
      read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) (ts @ rest) = Some (e,rest)"
  shows "expression_image tab e"
proof -
  have scan: "scanned_expression tab xs ts"
    using lexer first clean names by (cases xs; auto simp: scanned_expression_def)
  have front: "expression_front 0 e xs ts"
    using head(1,2) head(3)[of "[]"] by (simp add: expression_front_def unary_precedence_def postfix_precedence_def)
  have ready: "parses_operand tab 0 ts e"
    unfolding parses_operand_def
  proof (intro allI impI)
    fix n rest
    assume budget: "4 * weight ts + 2 \<le> n" and rest: "operator_boundary 0 rest"
    obtain m where n: "n = Suc m" and m: "4 * weight ts + 1 \<le> m" using budget by (cases n; auto)
    have stmt: "read_statement_expr (read_prefix m tab True) (read_suffix m tab True 0) (ts @ rest) = Some (e,rest)"
      by (rule read[OF m rest])
    show "read_expr n tab True 0 (ts @ rest) = Some (e,rest)"
      using stmt unfolding n read_statement_expr_def
      by (simp only: read_expr.simps(2) head(3) simp_thms if_False split: option.splits prod.splits)
  qed
  show ?thesis by (rule expression_image_at_zero[OF print scan front clean(3,2) ready])
qed

lemma expression_image_closure:
  assumes hs: "list_all (\<lambda>h. closure_param_valid tab h \<and> printed_token_names_known tab (closure_param_tokens h)) hs"
    and ok: "closure_result_valid tab t b"
    and body: "printed_token_names_known tab (argument_tokens b)" "ty_sym '';'' \<notin> set (argument_tokens b)"
      "ty_sym ''=>'' \<notin> set (argument_tokens b)" "last (argument_tokens b) \<noteq> ty_sym '',''"
    and moved: "printed_token_names_known tab (parameter_closure_prefix moved)"
  shows "expression_image tab (parameter_closure_ast moved hs t b)"
proof -
  let ?e = "parameter_closure_ast moved hs t b"
  let ?result = "closure_result_tokens t b"
  have marker: "ty_sym sep \<notin> set ?result"
    if sep: "sep = '';'' \<or> sep = ''=>''" for sep
  proof (cases t)
    case None
    show ?thesis using body(2,3) sep by (auto simp: None closure_result_tokens_def)
  next
    case (Some r)
    have valid: "compound_type_valid tab r" using ok Some by (simp add: closure_result_valid_def all_opt_def)
    have "ty_sym sep \<notin> set (compound_type_tokens r)"
      by (rule compound_type_no_top_level_separator[OF valid]; use sep in auto)
    then show ?thesis using body(2,3) sep by (auto simp: Some closure_result_tokens_def ty_sym_def)
  qed
  have ready: "list_all (closure_param_valid tab) hs" using hs by (auto simp: list_all_iff)
  have result: "printed_token_names_known tab ?result"
  proof (cases t)
    case None
    then show ?thesis using body(1) by (simp add: closure_result_tokens_def)
  next
    case (Some r)
    have "compound_type_valid tab r" using ok Some by (simp add: closure_result_valid_def all_opt_def)
    from compound_type_names_known[OF this] show ?thesis using body(1)
      by (simp add: Some closure_result_tokens_def printed_token_names_known_def list_all_append ty_sym_def)
  qed
  have ne: "argument_tokens b \<noteq> []"
    using ok by (simp add: closure_result_valid_def printed_argument_valid_def)
  have last: "last ?result \<noteq> ty_sym '',''" using ne body(4) by (simp add: closure_result_tokens_def)
  have rn: "?result \<noteq> []" using ne by (simp add: closure_result_tokens_def)
  have clean: "ty_sym '';'' \<notin> set ?result" "ty_sym ''=>'' \<notin> set ?result" by (rule marker; simp)+
  show ?thesis
  proof (cases "hs = []")
    case True
    let ?ts = "closure_tail_tokens moved t b"
    let ?xs = "closure_head_text moved @ closure_result_text t b"
    have ast: "?e = expr_node (EClosure moved [] (map_option compound_type_ast t) (argument_ast b))"
      by (simp add: True parameter_closure_ast_def closure_parameters_ast_def)
    have render: "expression_text tab p ?e = parenthesize p 0 ?xs" for p
      unfolding ast by (rule empty_closure_layout[OF ok])
    have head: "expression_tail_tokens ?ts" "hd ?ts \<noteq> token_name ''mut''" "\<not> starts_block_expression (?ts @ rest)"
      for rest by (cases moved; simp add: closure_tail_tokens_def closure_head_tokens_def expression_tail_tokens_def
        token_name_def ty_sym_def)+
    have names: "printed_token_names_known tab ?ts" using result moved
      by (cases moved; simp add: closure_tail_tokens_def closure_head_tokens_def parameter_closure_prefix_def
        printed_token_names_known_def ty_sym_def)
    have clean: "ty_sym '';'' \<notin> set ?ts" "ty_sym ''=>'' \<notin> set ?ts" "last ?ts \<noteq> ty_sym '',''"
      using clean last rn by (cases moved; simp add: closure_tail_tokens_def closure_head_tokens_def token_name_def ty_sym_def)+
    show ?thesis by (rule closure_expression_image[OF render scan_empty_closure[OF ok] empty_closure_layout(2-4)[OF ok]
        head clean names]; unfold ast; rule read_empty_closure_before[OF ok]; assumption)
  next
    case False
    let ?ts = "parameter_closure_tokens moved hs t b"
    let ?xs = "parameter_closure_text moved hs t b"
    have print: "expression_text tab p ?e = parenthesize p 0 ?xs" for p
      using print_parameter_closure[OF ok ready, of moved] by
        (simp add: parameter_closure_ast_def expr_node_def parenthesize_def)
    have head: "expression_tail_tokens ?ts" "hd ?ts \<noteq> token_name ''mut''" "\<not> starts_block_expression (?ts @ rest)"
      for rest by (cases moved; simp add: parameter_closure_tokens_def parameter_closure_prefix_def
          expression_tail_tokens_def token_name_def ty_sym_def)+
    have known: "list_all (\<lambda>h. printed_token_names_known tab (closure_param_tokens h)) hs"
      using hs by (auto simp: list_all_iff)
    have joined: "printed_token_names_known tab (closure_parameters_tokens hs)" using known
      unfolding closure_parameters_tokens_def by (induction hs; simp add: printed_token_names_known_def ty_sym_def)
    have names: "printed_token_names_known tab ?ts" using moved joined result
      by (simp add: parameter_closure_tokens_def printed_token_names_known_def ty_sym_def)
    have clean: "ty_sym '';'' \<notin> set ?ts" "ty_sym ''=>'' \<notin> set ?ts" "last ?ts \<noteq> ty_sym '',''"
      using clean last rn closure_parameters_clean(2,3)[OF ready]
      by (cases moved; simp add: parameter_closure_tokens_def parameter_closure_prefix_def token_name_def ty_sym_def)+
    show ?thesis
      by (rule closure_expression_image[OF print scan_parameter_closure[OF ok ready False]
        parameter_closure_width[OF ok ready] parameter_closure_text_front head clean names];
        rule read_parameter_closure_at[OF ok ready]; (assumption | drule zero_binding_boundary;
        auto simp: ty_sym_def assignment_tokens_def read_operator_def operators_code))
  qed
qed

private lemma read_single_braced_body:
  assumes read: "read_expr n tab True 0 [Group Curly ts] = Some (e,rest)"
  obtains k b where "k < n" "read_rust_block k tab ts = Some b" "e = expr_node (EBlock b)"
proof -
  obtain m where n: "n = Suc m" using read by (cases n; auto)
  obtain head tail where head: "read_prefix m tab True [Group Curly ts] = Some (head,tail)"
    and suffix: "read_suffix m tab True 0 head tail = Some (e,rest)"
    using read unfolding n by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  obtain k where m: "m = Suc k" using head by (cases m; auto)
  obtain b where block: "read_rust_block k tab ts = Some b" and ast: "head = expr_node (EBlock b)" "tail = []"
    using head[unfolded m] by (subst (asm) read_prefix.simps(2); auto simp: Let_def read_lit_def map_option_eq_Some)
  have equal: "e = expr_node (EBlock b)" using suffix unfolding ast by (simp add: operator_stop)
  show thesis by (rule that[OF _ block equal]; simp add: n m)
qed

private lemma braced_closure_body_argument:
  assumes valid: "printed_block_valid tab f" and names: "printed_token_names_known tab (printed_block_tokens f)"
  obtains b where "printed_argument_valid tab b" "argument_ast b = expr_node (EBlock (printed_block_ast f))"
    "printed_token_names_known tab (argument_tokens b)" "ty_sym '';'' \<notin> set (argument_tokens b)"
    "ty_sym ''=>'' \<notin> set (argument_tokens b)" "last (argument_tokens b) \<noteq> ty_sym '',''"
    "argument_tokens b = [Group Curly (printed_block_tokens f)]"
proof -
  let ?f = "native_block_expression False f"
  let ?e = "printed_control_ast ?f"
  let ?ts = "printed_control_tokens ?f"
  let ?xs = "printed_control_text ?f"
  let ?n = "printed_control_steps ?f"
  have ready: "printed_control_valid tab ?f" by (rule native_block_expression_valid[OF valid])
  have ast: "?e = expr_node (EBlock (printed_block_ast f))"
    by (simp add: native_block_expression_def native_block_node_def)
  have ts: "?ts = [Group Curly (printed_block_tokens f)]"
    by (simp add: native_block_expression_def native_block_tokens_def)
  have scan: "scans_as ?n ?xs ?ts" using ready unfolding printed_control_valid_def scans_as_def by blast
  have parse: "parses_operand tab 0 ?ts ?e"
    using ready unfolding parses_operand_def
  proof (intro allI impI)
    fix n rest
    assume n: "4 * weight ?ts + 2 \<le> n" and stop: "operator_boundary 0 rest"
    obtain k where n1: "n = Suc k" and k: "4 * weight ?ts + 1 \<le> k" using n by (cases n; auto)
    have no_else: "\<not> ty_starts (token_name ''else'') rest"
      using zero_binding_boundary[OF stop] by (auto simp: token_name_def ty_sym_def)
    have prefix: "read_prefix k tab True (?ts @ rest) = Some (?e,rest)"
      using ready k no_else unfolding printed_control_valid_def by blast
    show "read_expr n tab True 0 (?ts @ rest) = Some (?e,rest)"
      unfolding n1 by (simp only: read_expr.simps(2) prefix Option.bind.simps prod.case operator_stop[OF stop])
  qed
  let ?b = "\<lparr>argument_ast = ?e, argument_text = ?xs, argument_tokens = ?ts, argument_steps = ?n\<rparr>"
  have ok: "printed_argument_valid tab ?b"
    using ready parse scan by (simp add: printed_argument_valid_def printed_control_valid_def parenthesize_def)
  show thesis using names by (intro that[OF ok]; simp add: ast ts printed_token_names_known_def ty_sym_def)
qed

lemma read_closure_image:
  assumes read: "read_prefix (Suc n) tab records ts = Some (expr_node (EClosure moved params ret body),rest)"
    and source: "list_all (source_token_valid tab) ts"
    and child: "\<And>input e suffix. read_expr n tab True 0 input = Some (e,suffix) \<Longrightarrow>
         list_all (source_token_valid tab) input \<Longrightarrow>
         expression_image tab e \<and> list_all (source_token_valid tab) suffix"
    and block: "\<And>k tokens b. k < n \<Longrightarrow> read_rust_block k tab tokens = Some b \<Longrightarrow>
        list_all (source_token_valid tab) tokens \<Longrightarrow>
        \<exists>f. printed_block_valid tab f \<and> printed_block_ast f = b \<and> printed_token_names_known tab (printed_block_tokens f)"
  shows "expression_image tab (expr_node (EClosure moved params ret body)) \<and> list_all (source_token_valid tab) rest"
  using read_parameter_closure_prefix[OF read source]
proof
  assume "\<exists>inside after. ts = Group Round inside # rest \<and>
      read_expr n tab True 0 inside = Some (expr_node (EClosure moved params ret body),after) \<and>
      list_all (source_token_valid tab) inside"
  then obtain inner after where ts: "ts = Group Round inner # rest"
    and read: "read_expr n tab True 0 inner = Some (expr_node (EClosure moved params ret body),after)"
    and inner: "list_all (source_token_valid tab) inner" by blast
  show ?thesis using child[OF read inner] source unfolding ts by simp
next
  let ?ok = "\<lambda>h. closure_param_valid tab h \<and> printed_token_names_known tab (closure_param_tokens h)"
  assume raw: "\<exists>hs t input suffix. all_opt (compound_type_valid tab) t \<and> map_option compound_type_ast t = ret \<and>
       list_all ?ok hs \<and> closure_parameters_ast hs = params \<and> read_expr n tab True 0 input = Some (body,suffix) \<and>
       list_all (source_token_valid tab) input \<and> printed_token_names_known tab (parameter_closure_prefix moved) \<and>
       (ret \<noteq> None \<longrightarrow> (\<exists>ts. input = [Group Curly ts])) \<and> (ret = None \<longrightarrow> suffix = rest) \<and>
       (ret \<noteq> None \<longrightarrow> list_all (source_token_valid tab) rest)"
  from raw show ?thesis
  proof (elim exE conjE)
    fix hs t input suffix
    assume t: "all_opt (compound_type_valid tab) t" "map_option compound_type_ast t = ret"
      and hs: "list_all ?ok hs" "closure_parameters_ast hs = params"
      and inner: "read_expr n tab True 0 input = Some (body,suffix)" "list_all (source_token_valid tab) input"
      and moved: "printed_token_names_known tab (parameter_closure_prefix moved)"
      and shape: "ret \<noteq> None \<longrightarrow> (\<exists>ts. input = [Group Curly ts])"
      and remaining: "ret = None \<longrightarrow> suffix = rest" "ret \<noteq> None \<longrightarrow> list_all (source_token_valid tab) rest"
    have form: "\<exists>b. closure_result_valid tab t b \<and>
         argument_ast b = body \<and> printed_token_names_known tab (argument_tokens b) \<and>
         ty_sym '';'' \<notin> set (argument_tokens b) \<and> ty_sym ''=>'' \<notin> set (argument_tokens b) \<and>
         last (argument_tokens b) \<noteq> ty_sym '','' \<and> list_all (source_token_valid tab) rest"
    proof (cases ret)
      case None
      have t: "t = None" using None t(2) by (cases t; simp)
      have img: "expression_image tab body" and tail: "list_all (source_token_valid tab) rest"
        using child[OF inner] remaining(1)[rule_format, OF None] by simp_all
      obtain a where a: "source_argument_form tab a body" "ty_sym '';'' \<notin> set (argument_tokens a)"
        "ty_sym ''=>'' \<notin> set (argument_tokens a)"
        using expression_image_argument[OF img] by blast
      show ?thesis using a tail by (intro exI[of _ a]; simp add: t source_argument_form_def closure_result_valid_def all_opt_def)
    next
      case (Some r)
      obtain ts where ts: "input = [Group Curly ts]" using shape Some by auto
      obtain k b where k: "k < n" and b: "read_rust_block k tab ts = Some b" and body: "body = expr_node (EBlock b)"
        by (rule read_single_braced_body[OF inner(1)[unfolded ts]])
      have inner_group: "source_token_valid tab (Group Curly ts)" using inner(2) unfolding ts by simp
      have ts: "list_all (source_token_valid tab) ts" by (rule source_valid_curly[OF inner_group])
      obtain f where f: "printed_block_valid tab f" "printed_block_ast f = b" "printed_token_names_known tab (printed_block_tokens f)"
        using block[OF k b ts] by blast
      obtain a where a: "printed_argument_valid tab a" "argument_ast a = body"
        "printed_token_names_known tab (argument_tokens a)" "ty_sym '';'' \<notin> set (argument_tokens a)"
        "ty_sym ''=>'' \<notin> set (argument_tokens a)" "last (argument_tokens a) \<noteq> ty_sym '',''"
        "argument_tokens a = [Group Curly (printed_block_tokens f)]"
        by (rule braced_closure_body_argument[OF f(1,3)]; simp add: body f(2))
      show ?thesis using a t(1) Some by (intro exI[of _ a];
        auto simp: closure_result_valid_def intro: remaining(2)[rule_format])
    qed
    obtain b where b: "closure_result_valid tab t b" "argument_ast b = body"
      "printed_token_names_known tab (argument_tokens b)" "ty_sym '';'' \<notin> set (argument_tokens b)"
      "ty_sym ''=>'' \<notin> set (argument_tokens b)" "last (argument_tokens b) \<noteq> ty_sym '',''"
      and tail: "list_all (source_token_valid tab) rest" using form by blast
    show ?thesis using expression_image_closure[OF hs(1) b(1,3-6) moved] tail
      unfolding parameter_closure_ast_def hs(2) t(2) b(2) by blast
  qed
qed

end

end
