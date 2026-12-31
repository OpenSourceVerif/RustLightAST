theory Roundtrip_Frontend_Images
  imports Roundtrip_Block_Images Roundtrip_Expression_Closures
begin

context begin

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

lemma printed_control_image:
  assumes valid: "printed_control_valid tab f"
    and known: "printed_token_names_known tab (printed_control_tokens f)"
    and markers: "ty_sym '';'' \<notin> set (printed_control_tokens f)"
      "ty_sym ''=>'' \<notin> set (printed_control_tokens f)"
      "last (printed_control_tokens f) \<noteq> ty_sym '',''"
  shows "expression_image tab (printed_control_ast f)"
proof -
  let ?e = "printed_control_ast f"
  let ?xs = "printed_control_text f"
  let ?ts = "printed_control_tokens f"
  let ?k = "printed_control_steps f"
  have block: "block_expression ?e" and p: "expression_text tab q ?e = parenthesize q 0 ?xs" for q
    using valid unfolding printed_control_valid_def by blast+
  have ne: "?ts \<noteq> []" and starts: "\<forall>rest. starts_block_expression (?ts @ rest)"
    using valid[unfolded printed_control_valid_def] by blast+
  have head: "starts_block_expression ?ts" using starts[rule_format, of "[]"] by simp
  have front: "expression_front 0 ?e ?xs ?ts"
    using ne head block by (cases ?ts; auto simp: expression_front_def expression_tail_tokens_def
      ty_sym_def token_name_def unary_precedence_def postfix_precedence_def split: lexeme.splits delim.splits lex_kind.splits)
  have lex: "scans_as ?k ?xs ?ts" using valid unfolding printed_control_valid_def scans_as_def by blast
  have width: "?k \<le> length ?xs" and first: "?xs \<noteq> []" "\<not> lx_space (hd ?xs)"
    using valid unfolding printed_control_valid_def by blast+
  have scan: "scanned_expression tab ?xs ?ts"
    using lex width first known markers(1) by (cases ?xs; auto simp: scanned_expression_def)
  show ?thesis by (rule expression_image_at_zero[OF p scan front markers(3,2) printed_control_operand[OF valid]])
qed


lemma read_statement_expression_image:
  assumes parse: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ts = Some (e, rest)"
    and source: "list_all (source_token_valid tab) ts"
    and prefix: "\<And>input lhs more. read_prefix n tab True input = Some (lhs,more) \<Longrightarrow>
        list_all (source_token_valid tab) input \<Longrightarrow>
        expression_image tab lhs \<and> list_all (source_token_valid tab) more"
    and child: "\<And>k rec q input x suffix. k < n \<Longrightarrow> read_expr k tab rec q input = Some (x,suffix) \<Longrightarrow>
        list_all (source_token_valid tab) input \<Longrightarrow>
        expression_image tab x \<and> list_all (source_token_valid tab) suffix"
  shows "expression_image tab e \<and> list_all (source_token_valid tab) rest"
proof -
  obtain lhs tail where head: "read_prefix n tab True ts = Some (lhs,tail)"
    using parse unfolding read_statement_expr_def by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have img: "expression_image tab lhs" and tail: "list_all (source_token_valid tab) tail"
    using prefix[OF head source] by simp_all
  show ?thesis
  proof (cases "starts_block_expression ts \<and> \<not> ty_starts (ty_sym ''.'') tail")
    case True
    show ?thesis using parse img tail unfolding read_statement_expr_def
      by (simp add: head True)
  next
    case False
    have read: "read_suffix n tab True 0 lhs tail = Some (e,rest)"
      using parse unfolding read_statement_expr_def by (simp add: head False)
    show ?thesis by (rule read_expression_image_suffix[OF read tail img]; rule child; assumption)
  qed
qed


definition parsed_expression_image where
  "parsed_expression_image tab e rest =
    (expression_image tab e \<and> list_all (source_token_valid tab) rest \<and>
     (block_expression e \<longrightarrow> (\<exists>f. control_image tab f e)))"

private lemma read_printed_match_result:
  assumes read: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ts = Some (e,rest)"
    and source: "list_all (source_token_valid tab) ts"
    and prefix: "\<And>ts e rest. read_prefix n tab True ts = Some (e,rest) \<Longrightarrow>
        list_all (source_token_valid tab) ts \<Longrightarrow> parsed_expression_image tab e rest"
    and child: "\<And>k rec p input e suffix. k < n \<Longrightarrow> read_expr k tab rec p input = Some (e,suffix) \<Longrightarrow>
        list_all (source_token_valid tab) input \<Longrightarrow>
        expression_image tab e \<and> list_all (source_token_valid tab) suffix"
  shows "\<exists>f. match_rendered_result_valid tab f \<and> match_result_ast f = e \<and>
       printed_token_names_known tab (match_result_tokens f) \<and> list_all (source_token_valid tab) rest"
proof (cases "block_expression e")
  case True
  have read: "read_prefix n tab True ts = Some (e,rest)" by (rule read_statement_block_origin[OF read True])
  from prefix[OF read source] True obtain f where f: "printed_control_valid tab f" "printed_control_ast f = e"
    "printed_token_names_known tab (printed_control_tokens f)" and rest: "list_all (source_token_valid tab) rest"
    unfolding parsed_expression_image_def control_image_def by blast
  show ?thesis using match_control_result_valid[OF f(1)] f(2,3) rest
    by (intro exI[of _ "match_control_result f"]; simp add: match_control_result_def)
next
  case False
  have image: "expression_image tab e \<and> list_all (source_token_valid tab) rest"
  proof (rule read_statement_expression_image[OF read source])
    fix ts x more assume "read_prefix n tab True ts = Some (x,more)" "list_all (source_token_valid tab) ts"
    from prefix[OF this] show "expression_image tab x \<and> list_all (source_token_valid tab) more"
      unfolding parsed_expression_image_def by simp
  next
    fix k rec p ts x more
    assume "k < n" "read_expr k tab rec p ts = Some (x,more)" "list_all (source_token_valid tab) ts"
    then show "expression_image tab x \<and> list_all (source_token_valid tab) more" by (rule child)
  qed
  obtain a where form: "source_argument_form tab a e"
    and start: "starts_block_expression (argument_tokens a) \<longrightarrow> block_expression e"
    using expression_image_argument[OF image[THEN conjunct1]] by blast
  have plain: "\<not> starts_block_expression (argument_tokens a)" using False start by blast
  have a: "printed_argument_valid tab a" "argument_ast a = e" "printed_token_names_known tab (argument_tokens a)"
    using form unfolding source_argument_form_def by simp_all
  show ?thesis using match_argument_result_valid[OF a(1) plain] a(2,3) image
    by (intro exI[of _ "match_argument_result a"]; simp add: match_argument_result_def)
qed

private lemma prefix_image_with_children:
  assumes read: "read_prefix (Suc n) tab records ts = Some (e,rest)"
    and source: "list_all (source_token_valid tab) ts"
    and ex: "\<And>k rec p tokens x tail. k < Suc n \<Longrightarrow> read_expr k tab rec p tokens = Some (x,tail) \<Longrightarrow>
        list_all (source_token_valid tab) tokens \<Longrightarrow> parsed_expression_image tab x tail"
    and pre: "\<And>k rec tokens x tail. k < Suc n \<Longrightarrow> read_prefix k tab rec tokens = Some (x,tail) \<Longrightarrow>
        list_all (source_token_valid tab) tokens \<Longrightarrow> parsed_expression_image tab x tail"
    and body: "\<And>k tokens b. k < Suc n \<Longrightarrow> read_rust_block k tab tokens = Some b \<Longrightarrow>
        list_all (source_token_valid tab) tokens \<Longrightarrow> \<exists>f. source_printed_body_form tab f b"
  shows "parsed_expression_image tab e rest"
proof -
  have expr: "\<And>k rec p tokens x tail. k < Suc n \<Longrightarrow> read_expr k tab rec p tokens = Some (x,tail) \<Longrightarrow>
        list_all (source_token_valid tab) tokens \<Longrightarrow>
        expression_image tab x \<and> list_all (source_token_valid tab) tail"
    using ex unfolding parsed_expression_image_def by blast
  have control: "\<And>k tokens x tail. k < Suc n \<Longrightarrow> read_prefix k tab True tokens = Some (x,tail) \<Longrightarrow>
      list_all (source_token_valid tab) tokens \<Longrightarrow> block_expression x \<Longrightarrow>
      \<exists>f. control_image tab f x \<and> list_all (source_token_valid tab) tail"
    using pre unfolding parsed_expression_image_def by blast
  have arm: "\<exists>f. match_rendered_result_valid tab f \<and> match_result_ast f = x \<and>
       printed_token_names_known tab (match_result_tokens f) \<and> list_all (source_token_valid tab) tail"
    if k: "k < Suc n" and read: "read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0) tokens = Some (x,tail)"
      and source: "list_all (source_token_valid tab) tokens" for k tokens x tail
  proof (rule read_printed_match_result[OF read source])
    fix ts e rest
    assume "read_prefix k tab True ts = Some (e,rest)" "list_all (source_token_valid tab) ts"
    then show "parsed_expression_image tab e rest" by (rule pre[OF k])
  next
    fix m rec p ts e rest
    assume "m < k" "read_expr m tab rec p ts = Some (e,rest)" "list_all (source_token_valid tab) ts"
    then show "expression_image tab e \<and> list_all (source_token_valid tab) rest" by (rule expr[OF less_trans[OF _ k]])
  qed
  show ?thesis
  proof (cases "starts_block_expression ts")
    case True
    have "\<exists>f. control_image tab f e \<and> list_all (source_token_valid tab) rest"
    proof (rule read_bare_control_image[OF read source True])
      fix k tokens b
      assume "k < Suc n" "read_rust_block k tab tokens = Some b" "list_all (source_token_valid tab) tokens"
      then show "\<exists>f. source_printed_body_form tab f b" by (rule body)
    next
      fix k rec p tokens x tail
      assume "k < Suc n" "read_expr k tab rec p tokens = Some (x,tail)" "list_all (source_token_valid tab) tokens"
      then show "expression_image tab x \<and> list_all (source_token_valid tab) tail" by (rule expr)
    next
      fix k tokens x tail
      assume "k < Suc n" "read_prefix k tab True tokens = Some (x,tail)"
        "list_all (source_token_valid tab) tokens" "block_expression x"
      then show "\<exists>f. control_image tab f x \<and> list_all (source_token_valid tab) tail" by (rule control)
    next
      fix k tokens x tail
      assume "k < Suc n" "read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0) tokens = Some (x,tail)"
        "list_all (source_token_valid tab) tokens"
      then show "\<exists>f. match_rendered_result_valid tab f \<and> match_result_ast f = x \<and>
       printed_token_names_known tab (match_result_tokens f) \<and> list_all (source_token_valid tab) tail" by (rule arm)
    qed
    then obtain f where image: "control_image tab f e" and rest: "list_all (source_token_valid tab) rest" by blast
    have props: "printed_control_valid tab f" "printed_control_ast f = e"
      "printed_token_names_known tab (printed_control_tokens f)"
      "ty_sym '';'' \<notin> set (printed_control_tokens f)" "ty_sym ''=>'' \<notin> set (printed_control_tokens f)"
      "last (printed_control_tokens f) \<noteq> ty_sym '',''"
      using image unfolding control_image_def by simp_all
    have expr: "expression_image tab e" using printed_control_image[OF props(1,3-6)] unfolding props(2) .
    show ?thesis using expr image rest unfolding parsed_expression_image_def by blast
  next
    case False
    have child_n: "n < Suc n" by simp
    have img: "expression_image tab e \<and> list_all (source_token_valid tab) rest"
    proof (rule read_expression_image_prefix[OF read source])
      fix rec q tokens x tail
      assume "read_expr n tab rec q tokens = Some (x,tail)" "list_all (source_token_valid tab) tokens"
      then show "expression_image tab x \<and> list_all (source_token_valid tab) tail" by (rule expr[OF child_n])
    next
      assume "starts_block_expression ts"
      with False show "expression_image tab e \<and> list_all (source_token_valid tab) rest" by contradiction
    next
      fix moved params ret b
      assume ast: "e = expr_node (EClosure moved params ret b)"
      show "expression_image tab e \<and> list_all (source_token_valid tab) rest" unfolding ast
      proof (rule read_closure_image[OF read[unfolded ast] source])
        fix tokens x tail
        assume "read_expr n tab True 0 tokens = Some (x,tail)" "list_all (source_token_valid tab) tokens"
        then show "expression_image tab x \<and> list_all (source_token_valid tab) tail" by (rule expr[OF child_n])
      next
        fix k tokens b
        assume k: "k < n" and read: "read_rust_block k tab tokens = Some b" and source: "list_all (source_token_valid tab) tokens"
        have smaller: "k < Suc n" by (rule less_trans[OF k child_n])
        show "\<exists>f. printed_block_valid tab f \<and> printed_block_ast f = b \<and> printed_token_names_known tab (printed_block_tokens f)"
          using body[OF smaller read source] unfolding source_printed_body_form_def by blast
      qed
    qed
    have certified: "\<exists>f. control_image tab f e" if is_block: "block_expression e"
    proof -
      obtain inner tail where ts: "ts = Group Round inner # rest" and expr: "read_expr n tab True 0 inner = Some (e,tail)"
        using read_prefix_block_origin[OF read is_block] False by blast
      have input: "list_all (source_token_valid tab) inner" using source unfolding ts
        by (simp add: source_token_valid_def list_all_iff)
      show ?thesis using ex[OF child_n expr input] is_block unfolding parsed_expression_image_def by blast
    qed
    show ?thesis using img certified unfolding parsed_expression_image_def by blast
  qed
qed

lemma read_frontend_images:
  "(\<forall>records ts e rest. read_prefix fuel tab records ts = Some (e,rest) \<longrightarrow>
      list_all (source_token_valid tab) ts \<longrightarrow> parsed_expression_image tab e rest) \<and>
   (\<forall>records p ts e rest. read_expr fuel tab records p ts = Some (e,rest) \<longrightarrow>
      list_all (source_token_valid tab) ts \<longrightarrow> parsed_expression_image tab e rest) \<and>
   (\<forall>ts b. read_rust_block fuel tab ts = Some b \<longrightarrow> list_all (source_token_valid tab) ts \<longrightarrow>
      (\<exists>f. source_printed_body_form tab f b))"
proof (induction fuel rule: less_induct)
  case (less fuel)
  note IH = less.IH
  have pre: "parsed_expression_image tab e rest"
    if "k < fuel" "read_prefix k tab rec ts = Some (e,rest)" "list_all (source_token_valid tab) ts"
    for k rec ts e rest
    using IH[OF that(1)] that(2,3) by blast
  have ex: "parsed_expression_image tab e rest"
    if "k < fuel" "read_expr k tab rec p ts = Some (e,rest)" "list_all (source_token_valid tab) ts"
    for k rec p ts e rest
    using IH[OF that(1)] that(2,3) by blast
  have blocks: "\<exists>f. source_printed_body_form tab f b"
    if "k < fuel" "read_rust_block k tab ts = Some b" "list_all (source_token_valid tab) ts" for k ts b
    using IH[OF that(1)] that(2,3) by blast
  have small_expr: "expression_image tab e \<and> list_all (source_token_valid tab) rest"
    if "k < fuel" "read_expr k tab rec p ts = Some (e,rest)" "list_all (source_token_valid tab) ts" for k rec p ts e rest
    using ex[OF that] unfolding parsed_expression_image_def by simp
  show ?case
  proof (cases fuel)
    case 0
    have "binary_block_valid tab [] None" by (simp add: binary_block_valid_def)
    from ordinary_printed_block_valid[OF this] show ?thesis unfolding 0
      by (intro conjI allI impI; simp add: source_printed_body_form_def ordinary_printed_block_def binary_block_ast_def
          printed_token_names_known_def split: if_splits; intro exI[of _ "ordinary_printed_block [] None"];
          simp add: ordinary_printed_block_def binary_block_ast_def printed_token_names_known_def)
  next
    case (Suc n)
    have small: "n < fuel" unfolding Suc by simp
    have prefix: "parsed_expression_image tab e rest"
      if "read_prefix n tab rec ts = Some (e,rest)" "list_all (source_token_valid tab) ts" for rec ts e rest
      by (rule pre[OF small that])
    have result: "parsed_expression_image tab e rest"
      if parse: "read_expr fuel tab rec p ts = Some (e,rest)" and source: "list_all (source_token_valid tab) ts"
      for rec p ts e rest
    proof -
      obtain lhs more where first: "read_prefix n tab rec ts = Some (lhs,more)" and suffix: "read_suffix n tab rec p lhs more = Some (e,rest)"
        using parse unfolding Suc by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
      have first: "parsed_expression_image tab lhs more" by (rule prefix[OF first source])
      have img: "expression_image tab lhs" "list_all (source_token_valid tab) more"
        using first unfolding parsed_expression_image_def by simp_all
      have tail_image: "expression_image tab e \<and> list_all (source_token_valid tab) rest"
        by (rule read_expression_image_suffix[OF suffix img(2,1)]; rule small_expr; (assumption | use small in arith))
      have block: "\<exists>f. control_image tab f e" if "block_expression e"
        using first read_suffix_block_origin[OF suffix that] that unfolding parsed_expression_image_def by blast
      show ?thesis using block tail_image unfolding parsed_expression_image_def by blast
    qed
    have head: "parsed_expression_image tab e rest"
      if "read_prefix fuel tab rec ts = Some (e,rest)" "list_all (source_token_valid tab) ts" for rec ts e rest
      unfolding Suc
    proof (rule prefix_image_with_children[OF that(1)[unfolded Suc] that(2)])
      fix k rec p ts e rest
      assume "k < Suc n" "read_expr k tab rec p ts = Some (e,rest)" "list_all (source_token_valid tab) ts"
      then show "parsed_expression_image tab e rest" by (rule ex[unfolded Suc])
    next
      fix k rec ts e rest
      assume "k < Suc n" "read_prefix k tab rec ts = Some (e,rest)" "list_all (source_token_valid tab) ts"
      then show "parsed_expression_image tab e rest" by (rule pre[unfolded Suc])
    next
      fix k ts b
      assume "k < Suc n" "read_rust_block k tab ts = Some b" "list_all (source_token_valid tab) ts"
      then show "\<exists>f. source_printed_body_form tab f b" by (rule blocks[unfolded Suc])
    qed
    have body: "\<exists>f. source_printed_body_form tab f b"
      if "read_rust_block fuel tab ts = Some b" "list_all (source_token_valid tab) ts" for ts b
    proof (rule read_module_body_image_step[OF that(1)[unfolded Suc] that(2)])
      fix k ts b
      assume "k < Suc n" "read_rust_block k tab ts = Some b" "list_all (source_token_valid tab) ts"
      then show "\<exists>f. source_printed_body_form tab f b" by (rule blocks[unfolded Suc])
    next
      fix ts e
      assume "read_expr n tab True 0 ts = Some (e,[])" "list_all (source_token_valid tab) ts"
      then show "expression_image tab e" using small_expr[OF small] by blast
    next
      fix ts e rest
      assume parsed: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ts = Some (e,rest)"
        and source: "list_all (source_token_valid tab) ts"
      show "expression_image tab e \<and> list_all (source_token_valid tab) rest"
      proof (rule read_statement_expression_image[OF parsed source])
        fix ts x tail
        assume "read_prefix n tab True ts = Some (x,tail)" "list_all (source_token_valid tab) ts"
        from prefix[OF this] show "expression_image tab x \<and> list_all (source_token_valid tab) tail"
          unfolding parsed_expression_image_def by simp
      next
        fix k rec p ts x tail
        assume k: "k < n" and parse: "read_expr k tab rec p ts = Some (x,tail)" and valid: "list_all (source_token_valid tab) ts"
        show "expression_image tab x \<and> list_all (source_token_valid tab) tail"
          by (rule small_expr[OF less_trans[OF k small] parse valid])
      qed
    next
      fix ts e rest
      assume "read_prefix n tab True ts = Some (e,rest)" "list_all (source_token_valid tab) ts" "block_expression e"
      then show "\<exists>f. control_image tab f e \<and> list_all (source_token_valid tab) rest"
        using prefix unfolding parsed_expression_image_def by blast
    qed
    show ?thesis using head result body by blast
  qed
qed

lemma read_expr_image:
  assumes "read_expr n tab records p ts = Some (e,rest)" "list_all (source_token_valid tab) ts"
  shows "expression_image tab e \<and> list_all (source_token_valid tab) rest"
  using read_frontend_images[of n tab] assms unfolding parsed_expression_image_def by blast

lemma read_rust_block_image:
  assumes "read_rust_block n tab ts = Some b" "list_all (source_token_valid tab) ts"
  shows "\<exists>f. source_printed_body_form tab f b"
  using read_frontend_images[of n tab] assms by blast

end

end
