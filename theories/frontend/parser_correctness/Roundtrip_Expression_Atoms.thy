theory Roundtrip_Expression_Atoms
  imports Roundtrip_Expression_Images
begin

context begin

private lemma scan_binary_at_receiver:
  assumes valid: "binary_tree_valid tab t"
  shows "receiver_scan (binary_text postfix_precedence t) (binary_tokens postfix_precedence t)"
  unfolding receiver_scan_def
proof (intro exI[of _ "binary_steps postfix_precedence t"] conjI allI impI)
  show "binary_steps postfix_precedence t \<le> length (binary_text postfix_precedence t)"
    by (rule binary_fuel[OF valid])
next
  fix n c rest a st
  assume end_char: "postfix_end_char c"
  show "lx_scan (binary_steps postfix_precedence t + n) (binary_text postfix_precedence t @ c # rest) a st =
     lx_scan n (c # rest) (rev (binary_tokens postfix_precedence t) @ a) st"
  proof (cases "c = CHR ''.'' \<or> c = CHR ''['' \<or> c = CHR ''(''")
    case True
    show ?thesis by (rule scan_binary_receiver[OF valid True])
  next
    case False
    show ?thesis by (rule scans[OF binary_lexes[OF valid]]; use end_char False in \<open>auto simp: postfix_end_char_def\<close>)
  qed
qed

private lemma binary_piece_head:
  assumes valid: "binary_tree_valid tab t" and leaf: "\<And>op l r. t \<noteq> InfixValue op l r"
  shows "expression_front p (binary_ast t) (binary_text p t) (binary_tokens p t)"
proof -
  have first: "hd (binary_tokens p t) \<noteq> token_name ''mut''"
  proof (cases t)
    case (PathValue path)
    have ok: "expression_path_valid tab path" using valid unfolding PathValue by simp
    from expression_path_first_token[OF ok] show ?thesis unfolding PathValue
      by (auto simp: token_name_def ty_ident_def ty_sym_def)
  next
    case (InfixValue op l r)
    with leaf show ?thesis by blast
  qed (use valid in \<open>auto simp: panic_value_tokens_def token_name_def ty_ident_def ty_sym_def Let_def split: if_splits\<close>)
  obtain c cs where chars: "binary_text p t = c # cs" and safe: "c \<noteq> CHR ''=''" "c \<noteq> CHR ''>''"
    using binary_safe_start[OF valid, of p] by blast
  have amp: "c \<noteq> CHR ''&''" if "p = postfix_precedence"
  proof -
    have hi: "p = Suc unary_precedence" using that unfolding unary_precedence_def postfix_precedence_def by arith
    show ?thesis by (rule binary_high_start_not_amp[OF valid chars[unfolded hi]])
  qed
  show ?thesis using first safe amp binary_expression_head[OF valid, of p "[]"]
    by (simp add: expression_front_def chars)
qed

lemma expression_image_binary:
  assumes valid: "binary_tree_valid tab t" and known: "printed_token_names_known tab (binary_tokens 0 t)"
  shows "expression_image tab (binary_ast t)"
  using valid known
proof (induction t rule: measure_induct_rule[where f=size])
  case (less t)
  note valid = less.prems(1) and known = less.prems(2)
  show ?case
  proof (cases "\<exists>op l r. t = InfixValue op l r")
    case True
    then obtain op l r where t: "t = InfixValue op l r" by blast
    have op: "infix_supported op" and l: "binary_tree_valid tab l" and r: "binary_tree_valid tab r"
      using valid unfolding t by simp_all
    have names: "printed_token_names_known tab (binary_tokens (left_binding op) l)"
      "printed_token_names_known tab (binary_tokens (right_binding op) r)"
      using known unfolding t by (simp_all add: printed_token_names_known_def ty_sym_def)
    have left: "expression_image tab (binary_ast l)"
      by (rule less.IH[OF _ l names(1)[unfolded binary_tokens_know_context[where p="left_binding op"]]]; simp add: t)
    have right: "expression_image tab (binary_ast r)"
      by (rule less.IH[OF _ r names(2)[unfolded binary_tokens_know_context[where p="right_binding op"]]]; simp add: t)
    show ?thesis unfolding t binary_ast.simps by (rule expression_image_infix[OF op left right])
  next
    case False
    then have leaf: "t \<noteq> InfixValue op l r" for op l r by blast
    show ?thesis unfolding expression_image_def
    proof (intro allI impI)
      fix p
      let ?ts = "binary_tokens p t"
      let ?xs = "binary_text p t"
      have empty: "binary_spine p t = []" using leaf by (cases t; auto)
      have tokens: "?ts = prefix_tokens p t" and ast: "binary_ast t = first_ast p t"
        using tokens_split[of p t] ast_split[of t p] empty by simp_all
      have read: "reads_to_suffix tab p ?ts (binary_ast t)"
      proof (rule prefix_reads_to_suffix)
        fix k rest
        assume budget: "4 * weight ?ts \<le> k" and edge: "continuation_allowed p (binary_ast t) rest"
        have ready: "prefix_ready tab p t" using binary_parses[OF valid] by blast
        show "read_prefix k tab True (?ts @ rest) = Some (binary_ast t, rest)"
          unfolding tokens ast by (rule ready[unfolded prefix_ready_def, rule_format,
              OF budget[unfolded tokens] continuation_prefix_boundary[OF edge]])
      qed
      have names: "printed_token_names_known tab ?ts" using known by (subst binary_tokens_know_context; assumption)
      have scan: "scanned_expression tab ?xs ?ts" unfolding scanned_expression_def
        using names binary_start[OF valid, of p] binary_lexes[OF valid, of p] binary_fuel[OF valid, of p]
          expression_no_semicolons[of p t] by blast
      have last: "last ?ts \<noteq> ty_sym '',''" using last_in_set[OF binary_tokens_nonempty[of p t]] tokens_no_comma[of p t] by metis
      have high: "p = postfix_precedence \<Longrightarrow> receiver_scan ?xs ?ts" using scan_binary_at_receiver[OF valid] by simp
      have ok: "expression_piece tab p (binary_ast t) ?xs ?ts" unfolding expression_piece_def
        using scan binary_piece_head[OF valid leaf, of p] last binary_match_no_arrow[of p t] high read by blast
      show "\<exists>ts. expression_piece tab p (binary_ast t) (expression_text tab p (binary_ast t)) ts"
        unfolding print_binary[OF valid] using ok by blast
    qed
  qed
qed

lemma read_binary_prefix_image:
  assumes read: "read_prefix k tab records ts = Some (e,rest)"
    and source: "list_all (source_token_valid tab) ts" and atom: "source_binary_expr e"
  shows "expression_image tab e \<and> list_all (source_token_valid tab) rest"
proof -
  obtain t where f: "binary_tree_valid tab t" "binary_ast t = e" "printed_token_names_known tab (binary_tokens 0 t)"
    and tail: "list_all (source_token_valid tab) rest"
    using read_source_binary_prefix_form[OF read atom source] unfolding expression_form_def by blast
  show ?thesis using expression_image_binary[OF f(1,3)] f(2) tail by simp
qed

definition argument_image where
  "argument_image tab a = (printed_argument_valid tab a \<and> printed_token_names_known tab (argument_tokens a))"

lemma expression_argument_images:
  assumes "list_all (expression_image tab) es"
  shows "\<exists>fs. list_all (argument_image tab) fs \<and> map argument_ast fs = es"
  using assms
proof (induction es)
  case Nil
  then show ?case by (intro exI[of _ "[]"]; simp)
next
  case (Cons e es)
  have head: "expression_image tab e" and tail: "list_all (expression_image tab) es" using Cons.prems by simp_all
  obtain f where f: "source_argument_form tab f e" by (rule expression_image_argument[OF head])
  obtain fs where fs: "list_all (argument_image tab) fs" "map argument_ast fs = es" using Cons.IH[OF tail] by blast
  show ?case using f fs by (intro exI[of _ "f # fs"]; auto simp: argument_image_def source_argument_form_def list_all_iff)
qed

lemma argument_images_print:
  assumes "list_all (argument_image tab) fs"
  shows "map (expression_text tab 0) (map argument_ast fs) = map argument_text fs"
  unfolding map_map by (rule map_cong[OF refl]; use assms in
    \<open>auto simp: argument_image_def printed_argument_valid_def list_all_iff\<close>)

lemma argument_images_known:
  "list_all (argument_image tab) fs \<Longrightarrow> printed_token_names_known tab (printed_arguments_tokens fs)"
  by (rule printed_arguments_names; auto simp: list_all_iff argument_image_def)

lemma argument_images_valid:
  "list_all (argument_image tab) fs \<Longrightarrow> list_all (printed_argument_valid tab) fs"
  by (auto simp: list_all_iff argument_image_def)

private lemma argument_image_pieces:
  assumes ready: "list_all (argument_image tab) fs" and ending: "c = CHR '')'' \<or> c = CHR '']''"
  shows "list_all (piece_valid_before c argument_steps argument_text argument_tokens) fs"
  unfolding list_all_iff
proof (intro ballI)
  fix f assume "f \<in> set fs"
  then have valid: "printed_argument_valid tab f" using ready by (auto simp: list_all_iff argument_image_def)
  have lex: "scans_as (argument_steps f) (argument_text f) (argument_tokens f)"
    and start: "argument_text f \<noteq> []" "\<not> lx_space (hd (argument_text f))"
    using valid unfolding printed_argument_valid_def by blast+
  have scan: "lexes_piece_before c (argument_steps f) (argument_text f) (argument_tokens f)"
    unfolding lexes_piece_before_def by (intro allI impI; rule scans[OF lex]; use ending in blast)
  show "piece_valid_before c argument_steps argument_text argument_tokens f"
    using scan start by (cases "argument_text f"; auto simp: piece_valid_before_def)
qed

lemma expression_image_group:
  assumes layout: "\<And>p. expression_text tab p e = xs"
    and head: "d = Round \<and> hd xs = CHR ''('' \<or> d = Square \<and> hd xs = CHR ''[''"
    and chars: "xs \<noteq> []"
    and known: "printed_token_names_known tab inner" and scan: "scans_closed_piece k xs [Group d inner]"
    and width: "k \<le> length xs"
    and prefix: "\<And>n rest. 4 * weight inner + 2 \<le> n \<Longrightarrow>
      read_prefix (Suc n) tab True (Group d inner # rest) = Some (e,rest)"
  shows "expression_image tab e"
proof -
  let ?ts = "[Group d inner]"
  have recv: "receiver_scan xs ?ts" by (rule receiver_closed[OF scan width])
  have start: "\<exists>c cs. xs = c # cs \<and> \<not> lx_space c" using head chars by (cases xs; auto simp: lx_space_def)
  have scanned: "scanned_expression tab xs ?ts" using receiver_standard_scan[OF recv] known start
    unfolding scanned_expression_def by (simp add: printed_token_names_known_def ty_sym_def)
  show ?thesis unfolding expression_image_def layout
  proof (intro allI impI)
    fix p :: nat
    have front: "expression_front p e xs ?ts" using head
      by (auto simp: expression_front_def expression_tail_tokens_def token_name_def ty_sym_def)
    have read: "reads_to_suffix tab p ?ts e"
    proof (rule prefix_reads_to_suffix)
      fix fuel rest
      assume "4 * weight ?ts \<le> fuel"
      then obtain n where fuel: "fuel = Suc n" and budget: "4 * weight inner + 2 \<le> n"
        by (cases fuel; auto simp: weight_def)
      show "read_prefix fuel tab True (?ts @ rest) = Some (e,rest)"
        unfolding fuel by (simp only: append_Cons append_Nil prefix[OF budget])
    qed
    show "\<exists>ts. expression_piece tab p e xs ts" using read recv front scanned
      by (intro exI[of _ ?ts]; simp add: expression_piece_def ty_sym_def)
  qed
qed

lemma expression_image_array:
  assumes ready: "list_all (argument_image tab) fs"
  shows "expression_image tab (expr_node (EArray (map argument_ast fs)))"
proof -
  let ?xs = "enclosure ''['' '']'' (comma_join (map argument_text fs))"
  have print: "expression_text tab p (expr_node (EArray (map argument_ast fs))) = ?xs" for p
    by (simp only: expr_node_def expression_text.simps expression_kind_text.simps argument_images_print[OF ready])
  have pieces: "list_all (piece_valid_before (CHR '']'') argument_steps argument_text argument_tokens) fs"
    by (rule argument_image_pieces[OF ready]; simp)
  have scan: "scans_closed_piece (printed_arguments_steps fs) ?xs [Group Square (printed_arguments_tokens fs)]"
    using scan_array_closed_piece[OF pieces] unfolding printed_arguments_steps_def printed_arguments_tokens_def .
  have width: "printed_arguments_steps fs \<le> length ?xs"
    using printed_arguments_width[OF argument_images_valid[OF ready]]
    by (simp add: printed_arguments_text_def parens_def enclosure_def)
  show ?thesis
    by (rule expression_image_group[OF print _ _ argument_images_known[OF ready] scan width];
        (rule read_array_prefix[OF read_printed_arguments[OF argument_images_valid[OF ready]]] | simp add: enclosure_def); assumption)
qed

private lemma tuple_arguments_read:
  assumes valid: "list_all (printed_argument_valid tab) fs" and fuel:
    "4 * weight (tuple_argument_tokens (map argument_tokens fs)) + 2 \<le> n"
  shows "whole (delimited_list (Suc (length (tuple_argument_tokens (map argument_tokens fs))))
     (read_expr n tab True 0)) (tuple_argument_tokens (map argument_tokens fs)) = Some (map argument_ast fs)"
proof -
  have eq: "tuple_argument_tokens (map argument_tokens fs) = delimited_expr_tokens argument_tokens fs (length fs = 1)"
    by (cases fs; simp add: tuple_argument_tokens_def delimited_expr_tokens_def)
  have ne: "argument_tokens f \<noteq> []" and read: "parses_operand tab 0 (argument_tokens f) (argument_ast f)"
    if f: "f \<in> set fs" for f
    using f valid unfolding list_all_iff printed_argument_valid_def by blast+
  have bound: "4 * weight (argument_tokens f) + 2 \<le> n" if f: "f \<in> set fs" for f
  proof -
    have member: "argument_tokens f \<in> set (map argument_tokens fs)" using f by simp
    have w: "weight (argument_tokens f) \<le> weight (join_tokens (ty_sym '','') (map argument_tokens fs))"
      by (rule weight_join_contains[OF member])
    show ?thesis using w fuel unfolding tuple_argument_tokens_def weight_append by arith
  qed
  show ?thesis unfolding eq by (rule delimited_arguments_parse[OF ne bound read])
qed

lemma expression_image_tuple:
  assumes ready: "list_all (argument_image tab) fs" and nonempty: "fs \<noteq> []"
  shows "expression_image tab (expr_node (ETuple (map argument_ast fs)))"
proof -
  let ?xs = "tuple_text (map argument_text fs)"
  let ?ts = "tuple_argument_tokens (map argument_tokens fs)"
  let ?k = "tuple_scan_steps (map argument_steps fs)"
  have valid: "list_all (printed_argument_valid tab) fs" by (rule argument_images_valid[OF ready])
  have layout: "expression_text tab p (expr_node (ETuple (map argument_ast fs))) = ?xs" for p
    by (simp only: expr_node_def expression_text.simps expression_kind_text.simps argument_images_print[OF ready])
  have pieces: "list_all (piece_valid argument_steps argument_text argument_tokens) fs"
    by (rule argument_image_pieces[OF ready]; simp)
  have known: "printed_token_names_known tab ?ts" using argument_images_known[OF ready]
    by (simp add: printed_arguments_tokens_def tuple_argument_tokens_def printed_token_names_known_def ty_sym_def split: if_splits)
  obtain f more where fs: "fs = f # more" using nonempty by (cases fs; auto)
  have first: "argument_tokens f \<noteq> []" using valid unfolding fs by (simp add: printed_argument_valid_def)
  have width: "?k \<le> length ?xs" using printed_arguments_width[OF valid]
    unfolding tuple_scan_steps_def tuple_count_map printed_arguments_steps_def printed_arguments_text_def
    by (cases more; simp add: fs parens_def enclosure_def comma_join_def)
  have start: "hd ?xs = CHR ''(''" "?xs \<noteq> []" by (cases more; simp add: fs parens_def enclosure_def)+
  have tokens: "?ts \<noteq> []" using first by (simp add: fs tuple_argument_tokens_def)
  show ?thesis
  proof (rule expression_image_group[OF layout _ start(2) known scan_tuple_closed_piece[OF pieces] width])
    show "Round = Round \<and> hd ?xs = CHR ''('' \<or> Round = Square \<and> hd ?xs = CHR ''[''" by (simp add: start)
  next
    fix n rest
    assume fuel: "4 * weight ?ts + 2 \<le> n"
    show "read_prefix (Suc n) tab True (Group Round ?ts # rest) = Some (expr_node (ETuple (map argument_ast fs)),rest)"
      by (rule read_tuple_prefix[OF tokens tuple_arguments_read[OF valid fuel]]; cases more; simp add: fs tuple_argument_tokens_def)
  qed
qed

end

end
