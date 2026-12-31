theory Roundtrip_Attributes
  imports Roundtrip_Name_Lexer Roundtrip_Delimited_Lexer Roundtrip_Strings Roundtrip_Source_Tokens
begin

context begin

fun lint_path_tokens where
  "lint_path_tokens [] = []"
| "lint_path_tokens (name # rest) = Atom NameTok name #
     (if rest = [] then [] else ty_sym ''::'' # lint_path_tokens rest)"

definition lint_path_valid where
  "lint_path_valid = (\<lambda>lp. case lp of LintPath path \<Rightarrow> path \<noteq> [] \<and> list_all (\<lambda>n. ty_ident n \<and> printed_identifier n) path)"

definition lint_path_chunk where
  "lint_path_chunk = (\<lambda>lp. case lp of LintPath path \<Rightarrow> lint_path_tokens path)"

private lemma read_plain_lint_path:
  assumes "path \<noteq> []" "list_all ty_ident path"
  shows "read_lint_path (lint_path_tokens path) = Some path"
  using assms
proof (induction path)
  case Nil
  then show ?case by simp
next
  case (Cons n path)
  then show ?case by (cases path; simp add: ty_sym_def)
qed

private lemma read_lint_chunk:
  assumes "lint_path_valid lp"
  shows "map_option LintPath (read_lint_path (lint_path_chunk lp)) = Some lp"
  using assms by (cases lp; simp add: lint_path_valid_def lint_path_chunk_def list_all_iff
      read_plain_lint_path[unfolded list_all_iff])

private lemma lint_path_token_shape:
  "t \<in> set (lint_path_tokens path) \<Longrightarrow> (\<exists>s. t = Atom NameTok s) \<or> t = ty_sym ''::''"
  by (induction path; auto split: if_splits)

private lemma lint_chunk_flat:
  assumes "lint_path_valid path"
  shows "lint_path_chunk path \<noteq> [] \<and> flat_chunk (ty_sym '','') (lint_path_chunk path)"
proof (cases path)
  case (LintPath ns)
  have nonempty: "ns \<noteq> []" using assms by (simp add: LintPath lint_path_valid_def)
  have flat: "flat_chunk (ty_sym '','') (lint_path_tokens ns)"
    by (auto simp: flat_chunk_def list_all_iff ty_sym_def dest: lint_path_token_shape)
  show ?thesis
    using nonempty flat unfolding LintPath lint_path_chunk_def lint_path.case
    by (cases ns) simp_all
qed

private definition lint_reason_chunk where
  "lint_reason_chunk bytes = [Atom NameTok ''reason'', ty_sym ''='', Atom LiteralTok (literal_text (LStr bytes))]"

private definition lint_arg_chunks where
  "lint_arg_chunks paths reason = map lint_path_chunk paths @ case_option [] (\<lambda>b. [lint_reason_chunk b]) reason"

definition lint_arguments_tokens where
  "lint_arguments_tokens paths reason = join_tokens (ty_sym '','') (lint_arg_chunks paths reason)"

private lemma lint_csv:
  assumes "list_all lint_path_valid paths"
  shows "ty_csv (lint_arguments_tokens paths reason) = lint_arg_chunks paths reason"
proof -
  have flat: "lint_path_chunk p \<noteq> [] \<and> flat_chunk (ty_sym '','') (lint_path_chunk p)"
    if "p \<in> set paths" for p
  proof -
    have "lint_path_valid p" using assms that by (auto simp: list_all_iff)
    then show ?thesis by (rule lint_chunk_flat)
  qed
  have "list_all (\<lambda>ts. ts \<noteq> [] \<and> flat_chunk (ty_sym '','') ts) (map lint_path_chunk paths)"
    using flat by (auto simp: list_all_iff)
  then show ?thesis
    unfolding lint_arguments_tokens_def
    by (intro csv_of_joined_tokens; cases reason;
        simp add: lint_arg_chunks_def lint_reason_chunk_def flat_chunk_def ty_sym_def list_all_append)
qed

private lemma read_lint_path_list:
  assumes "list_all lint_path_valid paths"
  shows "ty_map_options (map_option LintPath \<circ> read_lint_path) (map lint_path_chunk paths) = Some paths"
proof -
  have read: "list_all (\<lambda>p. (map_option LintPath \<circ> read_lint_path) (lint_path_chunk p) = Some (id p)) paths"
    unfolding list_all_iff
  proof (intro ballI)
    fix p
    assume "p \<in> set paths"
    then have "lint_path_valid p" using assms by (simp add: list_all_iff)
    then show "(map_option LintPath \<circ> read_lint_path) (lint_path_chunk p) = Some (id p)"
      by (simp only: read_lint_chunk comp_apply id_apply)
  qed
  show ?thesis
    using read_complete_list[where reader="map_option LintPath \<circ> read_lint_path"
      and encode=lint_path_chunk and expected=id, OF read] by simp
qed

private lemma not_a_reason:
  "(\<And>xs. xs \<in> set args \<Longrightarrow> ty_sym ''='' \<notin> set xs) \<Longrightarrow>
  (case rev args of [Atom NameTok n, Atom PunctTok sep, s] # rest \<Rightarrow>
          (if n = ''reason'' \<and> sep = ''='' then f s rest else g)
        | _ \<Rightarrow> g) = g"
proof -
  assume all: "\<And>xs. xs \<in> set args \<Longrightarrow> ty_sym ''='' \<notin> set xs"
  have "\<not> list_ex (\<lambda>ts. ty_sym ''='' \<in> set ts) (rev args)"
    using all by (auto simp: list_ex_iff)
  then show ?thesis
    by (cases "rev args"; auto simp: ty_sym_def split: list.splits lexeme.splits lex_kind.splits)
qed

lemma read_lint_arguments:
  assumes "list_all lint_path_valid paths"
  shows "read_lint_settings (lint_arguments_tokens paths reason) = Some (LintSettings paths reason)"
proof (cases reason)
  case (Some bytes)
  show ?thesis
    unfolding read_lint_settings_def lint_csv[OF assms] Some
    by (simp add: lint_arg_chunks_def lint_reason_chunk_def read_printed_string ty_sym_def Let_def
        read_lint_path_list[OF assms] del: literal_text.simps)
next
  case None
  have no_equal: "\<And>ts. ts \<in> set (map lint_path_chunk paths) \<Longrightarrow> ty_sym ''='' \<notin> set ts"
  proof -
    fix ts
    assume "ts \<in> set (map lint_path_chunk paths)"
    then obtain p where "ts = lint_path_chunk p" by auto
    then show "ty_sym ''='' \<notin> set ts"
      by (cases p; fastforce simp: lint_path_chunk_def ty_sym_def dest: lint_path_token_shape)
  qed
  show ?thesis
    unfolding read_lint_settings_def lint_csv[OF assms] None
    apply (simp only: lint_arg_chunks_def option.case Let_def append_Nil2)
    by (subst not_a_reason[OF no_equal]; simp only: read_lint_path_list[OF assms] option.map)
qed


definition lint_settings_valid where
  "lint_settings_valid spec = (case spec of LintSettings paths reason \<Rightarrow> list_all lint_path_valid paths)"

fun attribute_valid where
  "attribute_valid (Allow spec) = lint_settings_valid spec"
| "attribute_valid _ = True"

fun attribute_body_tokens where
  "attribute_body_tokens Inline = [Atom NameTok ''inline'']"
| "attribute_body_tokens TestAttr = [Atom NameTok ''test'']"
| "attribute_body_tokens CfgTest = [Atom NameTok ''cfg'', Group Round [Atom NameTok ''test'']]"
| "attribute_body_tokens ReprTransparent = [Atom NameTok ''repr'', Group Round [Atom NameTok ''transparent'']]"
| "attribute_body_tokens (Derive ds) =
    [Atom NameTok ''derive'', Group Round (join_tokens (ty_sym '','') (map (\<lambda>d. [Atom NameTok (derive_text d)]) ds))]"
| "attribute_body_tokens (Allow (LintSettings paths reason)) =
    [Atom NameTok ''allow'', Group Round (lint_arguments_tokens paths reason)]"

private lemma read_derive_token:
  "read_derive [Atom NameTok (derive_text d)] = Some d"
  by (cases d; simp add: read_derive_def)

private lemma derive_read_list:
  "ty_map_options read_derive (ty_csv (join_tokens (ty_sym '','') (map (\<lambda>d. [Atom NameTok (derive_text d)]) ds))) =
    Some ds"
proof -
  have flat: "list_all (\<lambda>ts. ts \<noteq> [] \<and> flat_chunk (ty_sym '','') ts)
                   (map (\<lambda>d. [Atom NameTok (derive_text d)]) ds)"
    by (simp add: flat_chunk_def list_all_iff ty_sym_def)
  show ?thesis unfolding csv_of_joined_tokens[OF flat]
    by (induction ds; simp add: read_derive_token)
qed

lemma read_attribute_body:
  assumes "attribute_valid a"
  shows "read_attr (attribute_body_tokens a) = Some a"
  using assms by (cases a; auto simp: read_attr_def derive_read_list lint_settings_valid_def
      read_lint_arguments split: lint_settings.splits)

definition outer_attribute_tokens where
  "outer_attribute_tokens attrs = concat (map (\<lambda>a. [ty_sym ''#'', Group Square (attribute_body_tokens a)]) attrs)"

lemma read_outer_attributes:
  assumes "list_all attribute_valid attrs"
  shows "read_attrs (length attrs + Suc n) (outer_attribute_tokens attrs @ Atom NameTok keyword # rest) =
    Some (attrs, Atom NameTok keyword # rest)"
  using assms
proof (induction attrs)
  case Nil
  show ?case by (simp add: outer_attribute_tokens_def)
next
  case (Cons a attrs)
  have head: "attribute_valid a" and more: "list_all attribute_valid attrs" using Cons.prems by simp_all
  have concat: "outer_attribute_tokens (a # attrs) =
      ty_sym ''#'' # Group Square (attribute_body_tokens a) # outer_attribute_tokens attrs"
    by (simp add: outer_attribute_tokens_def)
  have more_read: "read_attrs (Suc (length attrs + n))
      (outer_attribute_tokens attrs @ Atom NameTok keyword # rest) = Some (attrs, Atom NameTok keyword # rest)"
    using Cons.IH[OF more] by simp
  show ?case
    by (simp add: concat ty_sym_def read_attribute_body[OF head] more_read)
qed

definition module_attribute_tokens where
  "module_attribute_tokens specs = concat (map (\<lambda>a.
    [ty_sym ''#'', ty_sym ''!'', Group Square (attribute_body_tokens (Allow a))]) specs)"

lemma read_inner_module_attributes:
  assumes "list_all lint_settings_valid specs"
  shows "read_module_lints (module_attribute_tokens specs @ Atom NameTok keyword # rest) =
    Some (specs, Atom NameTok keyword # rest)"
  using assms
proof (induction specs)
  case Nil
  show ?case by (simp add: module_attribute_tokens_def)
next
  case (Cons a attrs)
  have head: "attribute_valid (Allow a)" and more: "list_all lint_settings_valid attrs" using Cons.prems by simp_all
  have concat: "module_attribute_tokens (a # attrs) =
      ty_sym ''#'' # ty_sym ''!'' # Group Square (attribute_body_tokens (Allow a)) # module_attribute_tokens attrs"
    by (simp add: module_attribute_tokens_def)
  show ?case
    by (simp add: concat ty_sym_def read_attribute_body[OF head] Cons.IH[OF more])
qed

private fun lint_path_steps where
  "lint_path_steps [] = 0"
| "lint_path_steps (s # ss) = (if ss = [] then 1 else 2 + lint_path_steps ss)"

private lemma scan_path_separator:
  "lx_scan (Suc n) (''::'' @ s) a st = lx_scan n s (ty_sym ''::'' # a) st"
  by (cases s; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def ty_sym_def spelling_view_def Let_def del: lx_scan.simps)

private lemma lex_lint_path:
  assumes "ns \<noteq> []" "list_all printed_identifier ns"
  shows "lexes_piece (lint_path_steps ns) (lint_path_text (LintPath ns)) (lint_path_tokens ns)"
  using assms
proof (induction ns)
  case Nil
  then show ?case by simp
next
  case (Cons name ns)
  have good: "printed_identifier name" and tail: "list_all printed_identifier ns"
    using Cons.prems(2) by simp_all
  show ?case
    unfolding lexes_piece_def
  proof (intro allI impI)
    fix n a st c rest
    assume boundary: "c = CHR '','' \<or> c = CHR '')''"
    show "lx_scan (lint_path_steps (name # ns) + n) (lint_path_text (LintPath (name # ns)) @ c # rest) a st =
      lx_scan n (c # rest) (rev (lint_path_tokens (name # ns)) @ a) st"
    proof (cases "ns = []")
      case True
      have sep: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':''"
        using boundary by blast
      show ?thesis using scan_printed_identifier[OF good sep, of n rest a st]
        by (simp add: True del: lx_scan.simps)
    next
      case False
      let ?text = "lint_path_text (LintPath ns)"
      let ?after_delimiter = "?text @ c # rest"
      let ?tokens = "lint_path_tokens ns"
      let ?acc = "Atom NameTok name # a"
      let ?k = "lint_path_steps ns + n"
      have sep: "CHR '':'' = CHR ''('' \<or> CHR '':'' = CHR '' '' \<or> CHR '':'' = CHR '')'' \<or>
          CHR '':'' = CHR '';'' \<or> CHR '':'' = CHR '','' \<or> CHR '':'' = CHR '':''" by simp
      have first: "lx_scan (Suc (Suc ?k)) (name @ ''::'' @ ?after_delimiter) a st =
          lx_scan (Suc ?k) (''::'' @ ?after_delimiter) ?acc st"
        using scan_printed_identifier[OF good sep, of "Suc ?k" "CHR '':'' # ?after_delimiter" a st]
        by (simp only: append_assoc append_Cons append_Nil)
      have rest: "lx_scan ?k ?after_delimiter (ty_sym ''::'' # ?acc) st =
          lx_scan n (c # rest) (rev ?tokens @ ty_sym ''::'' # ?acc) st"
        by (rule scan_piece[OF Cons.IH[OF False tail] boundary])
      have scanned: "lx_scan (Suc (Suc ?k)) (name @ ''::'' @ ?after_delimiter) a st =
          lx_scan n (c # rest) (rev ?tokens @ ty_sym ''::'' # ?acc) st"
        by (rule trans[OF first trans[OF scan_path_separator rest]])
      show ?thesis using scanned
        by (simp add: False add.assoc del: lx_scan.simps)
    qed
  qed
qed

private lemma lint_path_nonspace:
  assumes "lint_path_valid lp"
  shows "\<exists>c cs. lint_path_text lp = c # cs \<and> \<not> lx_space c"
proof (cases lp)
  case (LintPath ns)
  then obtain name rest where ns: "ns = name # rest" and "printed_identifier name"
    using assms by (cases ns; auto simp: lint_path_valid_def)
  then obtain c cs where "name = c # cs" "\<not> lx_space c"
    by (cases name; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)
  then show ?thesis unfolding LintPath ns by simp
qed

datatype lint_piece = PathPiece lint_path | ReasonPiece "byte list"

private fun lint_piece_steps where
  "lint_piece_steps (PathPiece (LintPath path)) = lint_path_steps path"
| "lint_piece_steps (ReasonPiece _) = 5"

private fun lint_piece_text where
  "lint_piece_text (PathPiece p) = lint_path_text p"
| "lint_piece_text (ReasonPiece bs) = ''reason = '' @ literal_text (LStr bs)"

private fun lint_piece_tokens where
  "lint_piece_tokens (PathPiece p) = lint_path_chunk p"
| "lint_piece_tokens (ReasonPiece bs) = lint_reason_chunk bs"

private definition pieces_of_lint where
  "pieces_of_lint paths reason = map PathPiece paths @ case_option [] (\<lambda>b. [ReasonPiece b]) reason"

private lemma scan_lint_equals:
  "lx_scan (Suc n) (''= '' @ s) a st = lx_scan n (CHR '' '' # s) (ty_sym ''='' # a) st"
  by (subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def ty_sym_def spelling_view_def Let_def del: lx_scan.simps)

private lemma scan_lint_space:
  assumes "\<not> lx_space c"
  shows "lx_scan (Suc n) (CHR '' '' # c # rest) a st = lx_scan n (c # rest) a st"
  using assms by (subst lx_scan.simps; simp add: lx_space_def del: lx_scan.simps)

private lemma lex_lint_reason:
  "lexes_piece 5 (lint_piece_text (ReasonPiece bytes)) (lint_piece_tokens (ReasonPiece bytes))"
  unfolding lexes_piece_def
proof (intro allI impI)
  fix n a st c rest
  assume sep: "c = CHR '','' \<or> c = CHR '')''"
  let ?string = "literal_text (LStr bytes)"
  let ?tail = "?string @ c # rest"
  let ?acc = "Atom NameTok ''reason'' # a"
  have reason: "printed_identifier ''reason''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have space: "CHR '' '' = CHR ''('' \<or> CHR '' '' = CHR '' '' \<or> CHR '' '' = CHR '')'' \<or>
      CHR '' '' = CHR '';'' \<or> CHR '' '' = CHR '','' \<or> CHR '' '' = CHR '':''" by simp
  have name: "lx_scan (Suc (Suc (Suc (Suc (Suc n))))) (''reason = '' @ ?tail) a st =
     lx_scan (Suc (Suc (Suc (Suc n)))) ('' = '' @ ?tail) ?acc st"
    using scan_printed_identifier[OF reason space, of "Suc (Suc (Suc (Suc n)))" "CHR ''='' # CHR '' '' # ?tail" a st]
    by (simp only: append_Cons append_Nil)
  have gap: "lx_scan (Suc (Suc (Suc (Suc n)))) ('' = '' @ ?tail) ?acc st =
      lx_scan (Suc (Suc (Suc n))) (''= '' @ ?tail) ?acc st"
    by (subst lx_scan.simps; simp add: lx_space_def del: lx_scan.simps)
  have eq: "lx_scan (Suc (Suc (Suc n))) (''= '' @ ?tail) ?acc st =
      lx_scan (Suc (Suc n)) (CHR '' '' # ?tail) (ty_sym ''='' # ?acc) st" by (rule scan_lint_equals)
  have next_piece: "lx_scan (Suc (Suc n)) (CHR '' '' # ?tail) (ty_sym ''='' # ?acc) st =
      lx_scan (Suc n) ?tail (ty_sym ''='' # ?acc) st"
    by (simp add: quoted_string_def scan_lint_space lx_space_def del: lx_scan.simps)
  have boundary: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''" using sep by blast
  have fuel: "5 + n = Suc (Suc (Suc (Suc (Suc n))))" by simp
  show "lx_scan (5 + n) (lint_piece_text (ReasonPiece bytes) @ c # rest) a st =
    lx_scan n (c # rest) (rev (lint_piece_tokens (ReasonPiece bytes)) @ a) st"
    using trans[OF name trans[OF gap trans[OF eq trans[OF next_piece scan_printed_string[OF boundary]]]]]
    by (simp add: fuel lint_reason_chunk_def append_assoc del: lx_scan.simps literal_text.simps)
qed

private lemma lint_piece_admissible:
  assumes "list_all lint_path_valid paths"
  shows "list_all (piece_valid lint_piece_steps lint_piece_text lint_piece_tokens) (pieces_of_lint paths reason)"
proof -
  have path: "piece_valid lint_piece_steps lint_piece_text lint_piece_tokens (PathPiece p)"
    if "p \<in> set paths" for p
  proof -
    have "lint_path_valid p" using assms that by (auto simp: list_all_iff)
    then obtain ns where p: "p = LintPath ns" and nonempty: "ns \<noteq> []" and valid: "list_all printed_identifier ns"
      by (cases p; auto simp: lint_path_valid_def list_all_iff)
    have start: "\<exists>c cs. lint_path_text p = c # cs \<and> \<not> lx_space c"
      by (rule lint_path_nonspace; use assms that in \<open>auto simp: list_all_iff\<close>)
    show ?thesis using start lex_lint_path[OF nonempty valid]
      by (simp add: p piece_valid_def lint_path_chunk_def)
  qed
  then have paths: "list_all (piece_valid lint_piece_steps lint_piece_text lint_piece_tokens) (map PathPiece paths)"
    by (simp add: list_all_iff)
  have reason_ok: "piece_valid lint_piece_steps lint_piece_text lint_piece_tokens (ReasonPiece b)" for b
    using lex_lint_reason[of b] by (simp add: piece_valid_def lx_space_def)
  show ?thesis
    using paths by (cases reason; simp add: pieces_of_lint_def list_all_append reason_ok)
qed

private lemma lint_text_pieces:
  "lint_text (LintSettings paths reason) =
    ''allow'' @ parens (comma_join (map lint_piece_text (pieces_of_lint paths reason)))"
  by (cases reason; simp add: pieces_of_lint_def comp_def)

private lemma lint_token_pieces:
  "lint_arguments_tokens paths reason = join_tokens (ty_sym '','') (map lint_piece_tokens (pieces_of_lint paths reason))"
  by (cases reason; simp add: lint_arguments_tokens_def lint_arg_chunks_def pieces_of_lint_def comp_def)

private lemma scan_lint_pieces:
  assumes "list_all lint_path_valid paths"
  shows "lx_scan (comma_list_steps lint_piece_steps (pieces_of_lint paths reason) + n)
       (comma_join (map lint_piece_text (pieces_of_lint paths reason)) @ CHR '')'' # rest) a st =
    lx_scan n (CHR '')'' # rest) (rev (lint_arguments_tokens paths reason) @ a) st"
  unfolding lint_token_pieces
  by (rule scan_comma_list[OF lint_piece_admissible[OF assms]])

private lemma attr_scan_open_round:
  "lx_scan (Suc n) (CHR ''('' # s) a st = lx_scan n s [] ((Round, a) # st)"
  by (cases s; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def spelling_view_def Let_def del: lx_scan.simps)

private lemma attr_scan_close_round:
  "lx_scan (Suc n) (CHR '')'' # s) a ((Round, outer) # st) =
    lx_scan n s (Group Round (rev a) # outer) st"
  by (cases s; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def spelling_view_def Let_def del: lx_scan.simps)

private lemma scan_attribute_arguments:
  assumes key: "printed_identifier k"
    and args: "\<And>n rest a st. lx_scan (steps + n) (text @ CHR '')'' # rest) a st =
        lx_scan n (CHR '')'' # rest) (rev tokens @ a) st"
  shows "lx_scan (3 + steps + n) (k @ parens text @ rest) a st =
      lx_scan n rest (Group Round tokens # Atom NameTok k # a) st"
proof -
  let ?k = "steps + Suc n"
  let ?tail = "text @ CHR '')'' # rest"
  let ?outer = "Atom NameTok k # a"
  let ?frame = "(Round, ?outer) # st"
  have delimiter: "CHR ''('' = CHR ''('' \<or> CHR ''('' = CHR '' '' \<or> CHR ''('' = CHR '')'' \<or>
      CHR ''('' = CHR '';'' \<or> CHR ''('' = CHR '','' \<or> CHR ''('' = CHR '':''" by simp
  have title: "lx_scan (Suc (Suc ?k)) (k @ CHR ''('' # ?tail) a st =
      lx_scan (Suc ?k) (CHR ''('' # ?tail) ?outer st"
    by (rule scan_printed_identifier[OF key delimiter])
  have scan_items: "lx_scan ?k ?tail [] ?frame = lx_scan (Suc n) (CHR '')'' # rest) (rev tokens) ?frame"
    using args[of "Suc n" rest "[]" "?frame"] by (simp only: append_Nil2)
  have fuel: "3 + steps + n = Suc (Suc ?k)" by simp
  show ?thesis using title
    unfolding parens_def enclosure_def fuel
    by (simp only: scan_items attr_scan_open_round attr_scan_close_round append_assoc
        append_Cons append_Nil rev_rev_ident)
qed

private fun attribute_body_text where
  "attribute_body_text Inline = ''inline''"
| "attribute_body_text TestAttr = ''test''"
| "attribute_body_text CfgTest = ''cfg'' @ parens ''test''"
| "attribute_body_text ReprTransparent = ''repr'' @ parens ''transparent''"
| "attribute_body_text (Derive ds) = ''derive'' @ parens (comma_join (map derive_text ds))"
| "attribute_body_text (Allow spec) = lint_text spec"

private fun attribute_body_steps where
  "attribute_body_steps Inline = 1"
| "attribute_body_steps TestAttr = 1"
| "attribute_body_steps CfgTest = 4"
| "attribute_body_steps ReprTransparent = 4"
| "attribute_body_steps (Derive ds) = 3 + comma_list_steps (\<lambda>_. 1) ds"
| "attribute_body_steps (Allow (LintSettings paths reason)) = 3 + comma_list_steps lint_piece_steps (pieces_of_lint paths reason)"

private lemma scan_derive_pieces:
  "lx_scan (comma_list_steps (\<lambda>_. 1) ds + n) (comma_join (map derive_text ds) @ CHR '')'' # rest) a st =
     lx_scan n (CHR '')'' # rest) (rev (join_tokens (ty_sym '','') (map (\<lambda>d. [Atom NameTok (derive_text d)]) ds)) @ a) st"
proof -
  have name: "printed_identifier (derive_text d)" for d
    by (cases d; simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def lx_digit_def)
  have lexed: "lexes_piece 1 (derive_text d) [Atom NameTok (derive_text d)]" for d
    unfolding lexes_piece_def
  proof (intro allI impI)
    fix n a st c rest
    assume boundary: "c = CHR '','' \<or> c = CHR '')''"
    then have delim: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':''" by blast
    show "lx_scan (1 + n) (derive_text d @ c # rest) a st =
      lx_scan n (c # rest) (rev [Atom NameTok (derive_text d)] @ a) st"
      using scan_printed_identifier[OF name[of d] delim, of n rest a st] by (simp del: lx_scan.simps)
  qed
  have nonspace: "\<exists>c cs. derive_text d = c # cs \<and> \<not> lx_space c" for d
    by (cases d; simp add: lx_space_def)
  have pieces: "list_all (piece_valid (\<lambda>_. 1) derive_text (\<lambda>d. [Atom NameTok (derive_text d)])) ds"
    using lexed nonspace by (fastforce simp: list_all_iff piece_valid_def)
  show ?thesis by (rule scan_comma_list[OF pieces])
qed

private lemma scan_single_attr_argument:
  assumes "printed_identifier s"
  shows "lx_scan (1 + n) (s @ CHR '')'' # rest) a st =
    lx_scan n (CHR '')'' # rest) (rev [Atom NameTok s] @ a) st"
  using scan_printed_identifier[OF assms, of "CHR '')''" n rest a st]
  by (simp del: lx_scan.simps)

private lemma scan_attribute_body:
  assumes "attribute_valid attr"
  shows "lx_scan (attribute_body_steps attr + n) (attribute_body_text attr @ CHR '']'' # rest) a st =
    lx_scan n (CHR '']'' # rest) (rev (attribute_body_tokens attr) @ a) st"
  using assms
proof (cases attr)
  case Inline
  then show ?thesis
    by (subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_name_char_def
      lx_digit_def lx_word_def lx_span_def Let_def spelling_view_def del: lx_scan.simps)
next
  case TestAttr
  then show ?thesis
    by (subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_name_char_def
      lx_digit_def lx_word_def lx_span_def Let_def spelling_view_def del: lx_scan.simps)
next
  case CfgTest
  have key: "printed_identifier ''cfg''" and arg: "printed_identifier ''test''"
    by (simp_all add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def lx_digit_def)
  show ?thesis unfolding CfgTest
    using scan_attribute_arguments[OF key scan_single_attr_argument[OF arg], of n "CHR '']'' # rest" a st]
    by (simp del: lx_scan.simps)
next
  case ReprTransparent
  have key: "printed_identifier ''repr''" and arg: "printed_identifier ''transparent''"
    by (simp_all add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def lx_digit_def)
  show ?thesis unfolding ReprTransparent
    using scan_attribute_arguments[OF key scan_single_attr_argument[OF arg], of n "CHR '']'' # rest" a st]
    by (simp del: lx_scan.simps)
next
  case (Derive ds)
  have name: "printed_identifier ''derive''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  show ?thesis unfolding Derive
    using scan_attribute_arguments[OF name scan_derive_pieces[of ds], of n "CHR '']'' # rest" a st]
    by (simp del: lx_scan.simps)
next
  case (Allow spec)
  obtain paths reason where spec: "spec = LintSettings paths reason" by (cases spec) auto
  have valid: "list_all lint_path_valid paths" using assms unfolding Allow spec by (simp add: lint_settings_valid_def)
  have name: "printed_identifier ''allow''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  show ?thesis unfolding Allow spec
    using scan_attribute_arguments[OF name scan_lint_pieces[OF valid, of reason], of n "CHR '']'' # rest" a st]
    by (simp only: attribute_body_text.simps attribute_body_steps.simps attribute_body_tokens.simps
         lint_text_pieces rev.simps append_Cons append_Nil append_assoc)
qed

private lemma attr_scan_hash:
  "lx_scan (Suc n) (CHR ''#'' # s) a st = lx_scan n s (ty_sym ''#'' # a) st"
  by (cases s; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def ty_sym_def spelling_view_def Let_def del: lx_scan.simps)

private lemma attr_scan_open_square:
  "lx_scan (Suc n) (CHR ''['' # s) a st = lx_scan n s [] ((Square, a) # st)"
  by (cases s; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def spelling_view_def Let_def del: lx_scan.simps)

private lemma attr_scan_close_square:
  "lx_scan (Suc n) (CHR '']'' # s) a ((Square, outer) # st) =
    lx_scan n s (Group Square (rev a) # outer) st"
  by (cases s; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def spelling_view_def Let_def del: lx_scan.simps)

private lemma attribute_text_shape:
  "attr_text attr = ''#['' @ attribute_body_text attr @ '']'' @ newline"
  by (cases attr; simp add: parens_def enclosure_def)

private lemma attr_scan_newline:
  assumes "\<not> lx_space c"
  shows "lx_scan (Suc n) (newline @ c # rest) a st = lx_scan n (c # rest) a st"
  using assms
  unfolding newline_def
  by (subst lx_scan.simps; simp add: lx_space_def del: lx_scan.simps)

definition outer_attribute_steps where
  "outer_attribute_steps attr = 4 + attribute_body_steps attr"

lemma scan_outer_attribute:
  assumes valid: "attribute_valid attr" and next_char: "\<not> lx_space c"
  shows "lx_scan (outer_attribute_steps attr + n) (attr_text attr @ c # rest) a st =
    lx_scan n (c # rest) (rev (outer_attribute_tokens [attr]) @ a) st"
proof -
  let ?tail = "newline @ c # rest"
  let ?frame = "(Square, ty_sym ''#'' # a) # st"
  have fuel: "outer_attribute_steps attr + n = Suc (Suc (attribute_body_steps attr + Suc (Suc n)))"
    by (simp add: outer_attribute_steps_def)
  have body: "lx_scan (attribute_body_steps attr + Suc (Suc n))
      (attribute_body_text attr @ CHR '']'' # ?tail) [] ?frame =
      lx_scan (Suc (Suc n)) (CHR '']'' # ?tail) (rev (attribute_body_tokens attr)) ?frame"
    using scan_attribute_body[OF valid, of "Suc (Suc n)" "?tail" "[]" "?frame"]
    by (simp only: append_Nil2)
  show ?thesis
    by (simp only: fuel attribute_text_shape outer_attribute_tokens_def list.map concat.simps
        append_assoc append_Cons append_Nil attr_scan_hash attr_scan_open_square body
        attr_scan_close_square attr_scan_newline[OF next_char] rev_rev_ident rev.simps)
qed

definition outer_attribute_list_steps where
  "outer_attribute_list_steps attrs = sum_list (map outer_attribute_steps attrs)"

lemma scan_outer_attribute_list:
  assumes valid: "list_all attribute_valid attrs" and next_char: "\<not> lx_space c"
  shows "lx_scan (outer_attribute_list_steps attrs + n) (concat (map attr_text attrs) @ c # rest) a st =
    lx_scan n (c # rest) (rev (outer_attribute_tokens attrs) @ a) st"
  using valid
proof (induction attrs arbitrary: a n)
  case Nil
  show ?case by (simp add: outer_attribute_list_steps_def outer_attribute_tokens_def del: lx_scan.simps)
next
  case (Cons attr attrs)
  have attr: "attribute_valid attr" and more: "list_all attribute_valid attrs" using Cons.prems by simp_all
  let ?n = "outer_attribute_list_steps attrs + n"
  let ?tail = "concat (map attr_text attrs) @ c # rest"
  let ?acc = "rev (outer_attribute_tokens [attr]) @ a"
  have starts: "?tail = c # rest \<or> (\<exists>s. ?tail = CHR ''#'' # s)"
    by (cases attrs; auto simp: attribute_text_shape)
  have hash: "\<not> lx_space (CHR ''#'')" by (simp add: lx_space_def)
  obtain x xs where tail: "?tail = x # xs" and x: "\<not> lx_space x"
    using starts hash next_char by metis
  have first: "lx_scan (outer_attribute_steps attr + ?n) (attr_text attr @ ?tail) a st =
      lx_scan ?n ?tail ?acc st"
    using scan_outer_attribute[OF attr x, of ?n xs a st] by (simp only: tail)
  have after_first: "lx_scan ?n ?tail ?acc st = lx_scan n (c # rest) (rev (outer_attribute_tokens attrs) @ ?acc) st"
    by (rule Cons.IH[OF more])
  show ?case
    using trans[OF first after_first]
    by (simp add: outer_attribute_list_steps_def outer_attribute_tokens_def append_assoc add.assoc del: lx_scan.simps)
qed

lemma outer_attribute_fuel:
  assumes "attribute_valid attr"
  shows "outer_attribute_steps attr \<le> length (attr_text attr)"
proof -
  have body: "attribute_body_steps attr \<le> length (attribute_body_text attr)"
  proof (cases attr)
    case Inline
    then show ?thesis by simp
  next
    case TestAttr
    then show ?thesis by simp
  next
    case CfgTest
    then show ?thesis by (simp add: parens_def enclosure_def)
  next
    case ReprTransparent
    then show ?thesis by (simp add: parens_def enclosure_def)
  next
    case (Derive ds)
    have entry: "1 \<le> length (derive_text d)" for d
      by (cases d) simp_all
    have entries: "list_all (\<lambda>d. 1 \<le> length (derive_text d)) ds"
      by (simp only: list_all_iff entry; blast)
    have fuel: "comma_list_steps (\<lambda>_. 1) ds \<le> length (comma_join (map derive_text ds))"
      by (rule comma_list_fuel[OF entries])
    show ?thesis using fuel unfolding Derive
      by (simp add: parens_def enclosure_def; arith)
  next
    case (Allow spec)
    obtain paths reason where spec: "spec = LintSettings paths reason" by (cases spec) auto
    have good: "list_all lint_path_valid paths" using assms by (simp add: Allow spec lint_settings_valid_def)
    have len_path: "lint_path_steps ns \<le> length (lint_path_text (LintPath ns))"
      if "list_all printed_identifier ns" for ns
      using that
    proof (induction ns)
      case Nil
      show ?case by simp
    next
      case (Cons n ns)
      have start: "printed_identifier n" and more: "list_all printed_identifier ns" using Cons.prems by simp_all
      from start obtain c cs where n: "n = c # cs"
        by (cases n; auto simp: printed_identifier_def simple_identifier_def)
      show ?case using Cons.IH[OF more] by (cases ns; simp add: n; arith)
    qed
    have pieces: "list_all (\<lambda>p. lint_piece_steps p \<le> length (lint_piece_text p)) (pieces_of_lint paths reason)"
    proof -
      have path: "lint_piece_steps (PathPiece p) \<le> length (lint_piece_text (PathPiece p))"
        if "p \<in> set paths" for p
      proof -
        have "lint_path_valid p" using good that by (auto simp: list_all_iff)
        then obtain ns where p: "p = LintPath ns" and good_ns: "list_all printed_identifier ns"
          by (cases p; auto simp: lint_path_valid_def list_all_iff)
        show ?thesis unfolding p lint_piece_steps.simps lint_piece_text.simps
          by (rule len_path[OF good_ns])
      qed
      then have "list_all (\<lambda>p. lint_piece_steps p \<le> length (lint_piece_text p)) (map PathPiece paths)"
        by (simp add: list_all_iff)
      then show ?thesis by (cases reason; simp add: pieces_of_lint_def list_all_append)
    qed
    show ?thesis unfolding Allow spec attribute_body_steps.simps attribute_body_text.simps lint_text_pieces
      using comma_list_fuel[OF pieces]
      by (simp add: parens_def enclosure_def; arith)
  qed
  show ?thesis using body by (simp add: outer_attribute_steps_def attribute_text_shape newline_def)
qed

lemma outer_attribute_list_fuel:
  assumes "list_all attribute_valid attrs"
  shows "outer_attribute_list_steps attrs \<le> length (concat (map attr_text attrs))"
  using assms
  by (induction attrs; simp_all add: outer_attribute_list_steps_def outer_attribute_fuel add_le_mono)

definition inner_attribute_text where
  "inner_attribute_text spec = ''#!['' @ lint_text spec @ '']''"

definition inner_attribute_steps where
  "inner_attribute_steps spec = 4 + attribute_body_steps (Allow spec)"

private lemma attr_scan_inner_bang:
  "lx_scan (Suc n) (CHR ''!'' # CHR ''['' # s) a st =
     lx_scan n (CHR ''['' # s) (ty_sym ''!'' # a) st"
  by (cases s; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def ty_sym_def spelling_view_def Let_def del: lx_scan.simps)

lemma scan_inner_attribute:
  assumes "lint_settings_valid spec"
  shows "lx_scan (inner_attribute_steps spec + n) (inner_attribute_text spec @ rest) a st =
        lx_scan n rest (rev (module_attribute_tokens [spec]) @ a) st"
proof -
  let ?attr = "Allow spec"
  let ?frame = "(Square, ty_sym ''!'' # ty_sym ''#'' # a) # st"
  have attr: "attribute_valid ?attr" using assms by simp
  have steps: "inner_attribute_steps spec + n = Suc (Suc (Suc (attribute_body_steps ?attr + Suc n)))"
    by (simp add: inner_attribute_steps_def)
  have body: "lx_scan (attribute_body_steps ?attr + Suc n) (lint_text spec @ CHR '']'' # rest) [] ?frame =
      lx_scan (Suc n) (CHR '']'' # rest) (rev (attribute_body_tokens ?attr)) ?frame"
    using scan_attribute_body[OF attr, of "Suc n" rest "[]" "?frame"]
    by (simp only: attribute_body_text.simps append_Nil2)
  show ?thesis
    by (simp only: steps inner_attribute_text_def module_attribute_tokens_def
        list.map concat.simps append_assoc append_Cons append_Nil attr_scan_hash attr_scan_inner_bang
        attr_scan_open_square body attr_scan_close_square rev_rev_ident rev.simps)
qed

lemma read_module_lints_prefix:
  assumes valid: "list_all lint_settings_valid specs"
    and no_prefix: "read_module_lints tail = Some ([],tail)"
  shows "read_module_lints (module_attribute_tokens specs @ tail) = Some (specs,tail)"
  using valid
proof (induction specs)
  case Nil
  show ?case using no_prefix by (simp add: module_attribute_tokens_def)
next
  case (Cons spec specs)
  have spec: "attribute_valid (Allow spec)" and more: "list_all lint_settings_valid specs" using Cons.prems by simp_all
  have shape: "module_attribute_tokens (spec # specs) =
      ty_sym ''#'' # ty_sym ''!'' # Group Square (attribute_body_tokens (Allow spec)) # module_attribute_tokens specs"
    by (simp add: module_attribute_tokens_def)
  show ?case by (simp add: shape ty_sym_def read_attribute_body[OF spec] Cons.IH[OF more])
qed

lemma inner_attribute_fuel:
  assumes "lint_settings_valid spec"
  shows "inner_attribute_steps spec \<le> length (inner_attribute_text spec)"
proof -
  have "attribute_valid (Allow spec)" using assms by simp
  then have "outer_attribute_steps (Allow spec) \<le> length (attr_text (Allow spec))"
    by (rule outer_attribute_fuel)
  then show ?thesis
    by (simp add: inner_attribute_steps_def inner_attribute_text_def outer_attribute_steps_def newline_def)
qed

definition inner_attribute_list_text where
  "inner_attribute_list_text specs = text_join (newline @ newline) (map inner_attribute_text specs)"

fun inner_attribute_list_steps where
  "inner_attribute_list_steps [] = 0"
| "inner_attribute_list_steps (spec # more) =
    inner_attribute_steps spec + (if more = [] then 0 else Suc (inner_attribute_list_steps more))"

lemma scan_inner_attribute_list:
  assumes valid: "list_all lint_settings_valid specs"
  shows "lx_scan (inner_attribute_list_steps specs + n) (inner_attribute_list_text specs @ rest) a st =
      lx_scan n rest (rev (module_attribute_tokens specs) @ a) st"
  using valid
proof (induction specs arbitrary: a n)
  case Nil
  show ?case by (simp add: inner_attribute_list_text_def module_attribute_tokens_def del: lx_scan.simps)
next
  case (Cons spec specs)
  have good: "lint_settings_valid spec" and remaining: "list_all lint_settings_valid specs" using Cons.prems by simp_all
  let ?text = "inner_attribute_list_text specs"
  let ?acc = "rev (module_attribute_tokens [spec]) @ a"
  show ?case
  proof (cases specs)
    case Nil
    then show ?thesis using scan_inner_attribute[OF good, of n rest a st]
      by (simp add: inner_attribute_list_text_def del: lx_scan.simps)
  next
    case (Cons first more)
    let ?n = "inner_attribute_list_steps specs + n"
    have prefix: "\<exists>cs. ?text = CHR ''#'' # cs"
      unfolding Cons inner_attribute_list_text_def by (cases more; auto simp: inner_attribute_text_def)
    then obtain cs where cs: "?text = CHR ''#'' # cs" by blast
    have skip: "lx_scan (Suc ?n) (newline @ newline @ ?text @ rest) ?acc st =
        lx_scan ?n (?text @ rest) ?acc st"
      unfolding newline_def cs
      by (subst lx_scan.simps; simp add: lx_space_def del: lx_scan.simps)
    have head: "lx_scan (inner_attribute_steps spec + Suc ?n)
          (inner_attribute_text spec @ newline @ newline @ ?text @ rest) a st =
        lx_scan (Suc ?n) (newline @ newline @ ?text @ rest) ?acc st"
      by (rule scan_inner_attribute[OF good])
    have scan: "lx_scan (inner_attribute_steps spec + Suc ?n)
          (inner_attribute_text spec @ newline @ newline @ ?text @ rest) a st =
        lx_scan n rest (rev (module_attribute_tokens specs) @ ?acc) st"
      by (rule trans[OF head trans[OF skip Cons.IH[OF remaining]]])
    have layout: "inner_attribute_list_text (spec # specs) =
       inner_attribute_text spec @ newline @ newline @ ?text"
      using Cons by (simp add: inner_attribute_list_text_def)
    show ?thesis unfolding layout inner_attribute_list_steps.simps(2) using scan
      by (simp add: Cons module_attribute_tokens_def append_assoc add.assoc
          del: lx_scan.simps inner_attribute_list_steps.simps)
  qed
qed

lemma inner_attribute_list_fuel:
  assumes valid: "list_all lint_settings_valid specs"
  shows "inner_attribute_list_steps specs \<le> length (inner_attribute_list_text specs)"
  using valid
proof (induction specs)
  case Nil
  show ?case by (simp add: inner_attribute_list_text_def)
next
  case (Cons spec specs)
  have good: "lint_settings_valid spec" and more: "list_all lint_settings_valid specs" using Cons.prems by simp_all
  show ?case using inner_attribute_fuel[OF good] Cons.IH[OF more]
    by (cases specs; simp add: inner_attribute_list_text_def newline_def; arith)
qed

lemma read_module_items_with_lints:
  assumes valid: "list_all lint_settings_valid specs" and plain: "read_module_lints tail = Some ([],tail)"
    and read: "read_many k f tail = Some items"
  shows "read_module_items k f (module_attribute_tokens specs @ tail) =
      Some (if specs = [] then items else [IModuleLints specs items])"
  unfolding read_module_items_def by (simp only: read_module_lints_prefix[OF valid plain] read Option.bind.simps prod.case)


private lemma source_identifier_known:
  assumes "source_token_valid tab (Atom NameTok s)" "ty_ident s"
  shows "printed_identifier s" "symbol tab s \<noteq> None"
proof -
  have life: "hd s \<noteq> CHR 0x27" using assms(2) unfolding ty_ident_def by blast
  have no_lifetime: "\<not> printed_lifetime s" using life printed_lifetime_prefix by blast
  from assms(1) show "printed_identifier s" "symbol tab s \<noteq> None"
    by (simp_all only: no_lifetime source_token_valid_def lexer_identifiers.simps token_names.simps life
        if_False list_all_simps simp_thms)
qed

lemma read_lint_path_valid:
  assumes "list_all (source_token_valid tab) ts" "read_lint_path ts = Some names"
  shows "names \<noteq> [] \<and> list_all (\<lambda>s. ty_ident s \<and> printed_identifier s \<and> symbol tab s \<noteq> None) names"
  using assms
proof (induction ts arbitrary: names rule: read_lint_path.induct)
  case (1 name)
  then have src: "source_token_valid tab (Atom NameTok name)" by simp
  from "1.prems" have id: "ty_ident name" and path: "names = [name]"
    by (simp_all split: if_splits)
  show ?case using id source_identifier_known[OF src id] unfolding path by simp
next
  case (2 name sep more)
  from "2.prems" obtain tail where id: "ty_ident name" and sep: "sep = ''::''"
    and next_path: "read_lint_path more = Some tail" and path: "names = name # tail"
    by (auto simp: map_option_eq_Some split: if_splits)
  from "2.prems"(1) have src: "source_token_valid tab (Atom NameTok name)"
    and rest: "list_all (source_token_valid tab) more" by simp_all
  have suffix: "list_all (\<lambda>s. ty_ident s \<and> printed_identifier s \<and> symbol tab s \<noteq> None) tail"
    using "2.IH" id sep rest next_path by blast
  show ?case using id source_identifier_known[OF src id] suffix unfolding path by simp
qed simp_all

definition source_lint_path where
  "source_lint_path tab p = (case p of LintPath names \<Rightarrow>
      names \<noteq> [] \<and> list_all (\<lambda>s. ty_ident s \<and> printed_identifier s \<and> symbol tab s \<noteq> None) names)"

lemma parsed_lint_paths:
  assumes "list_all (list_all (source_token_valid tab)) groups"
     "ty_map_options (map_option LintPath \<circ> read_lint_path) groups = Some paths"
  shows "list_all (source_lint_path tab) paths"
  using assms
proof (induction groups arbitrary: paths)
  case Nil
  then show ?case by simp
next
  case (Cons ts groups)
  obtain names more where read: "read_lint_path ts = Some names"
    and tail: "ty_map_options (map_option LintPath \<circ> read_lint_path) groups = Some more"
    and paths: "paths = LintPath names # more"
    using Cons.prems(2) by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some comp_def split: option.splits)
  have first: "list_all (source_token_valid tab) ts" using Cons.prems(1) by simp
  have known: "source_lint_path tab (LintPath names)"
    using read_lint_path_valid[OF first read] unfolding source_lint_path_def lint_path.case .
  have rest: "list_all (source_lint_path tab) more"
    by (rule Cons.IH[OF _ tail]; use Cons.prems(1) in simp)
  show ?case unfolding paths using known rest by simp
qed

private lemma tail_reversed_lint_parts:
  assumes "list_all P xs" "rev xs = before # rest"
  shows "list_all P (rev rest)"
proof -
  have "list_all P (rev xs)" using assms(1) by (simp only: list_all_rev)
  then show ?thesis unfolding assms(2) by (simp only: list_all_simps list_all_rev)
qed

lemma read_source_lint_settings:
  assumes original: "list_all (source_token_valid tab) ts"
    and read: "read_lint_settings ts = Some (LintSettings paths why)"
  shows "list_all (source_lint_path tab) paths"
proof -
  let ?groups = "ty_csv ts"
  let ?parse = "\<lambda>tokens. ty_map_options (map_option LintPath \<circ> read_lint_path) tokens"
  have valid: "list_all (list_all (source_token_valid tab)) ?groups"
    by (rule ty_csv_keeps_tokens[OF original])
  have parsed: "\<exists>input. list_all (list_all (source_token_valid tab)) input \<and> ?parse input = Some paths"
  proof (cases "rev ?groups")
    case Nil
    show ?thesis using read valid unfolding read_lint_settings_def Let_def Nil
      by (auto simp: map_option_eq_Some)
  next
    case (Cons top rest)
    show ?thesis
      using read valid tail_reversed_lint_parts[OF valid Cons] unfolding read_lint_settings_def Let_def Cons
      by (auto simp: map_option_eq_Some split: list.splits lexeme.splits lex_kind.splits lit.splits option.splits if_splits; metis list_all_rev)
  qed
  then show ?thesis using parsed_lint_paths[of tab _ paths] by blast
qed

private lemma valid_lint_from_source:
  "source_lint_path tab path \<Longrightarrow> lint_path_valid path"
  by (cases path; auto simp: source_lint_path_def lint_path_valid_def list_all_iff)

private lemma valid_lint_settings_from_source:
  assumes "list_all (source_token_valid tab) tokens" "read_lint_settings tokens = Some spec"
  shows "lint_settings_valid spec"
proof (cases spec)
  case (LintSettings paths why)
  have read: "read_lint_settings tokens = Some (LintSettings paths why)"
    using assms(2) unfolding LintSettings .
  have "list_all (source_lint_path tab) paths" by (rule read_source_lint_settings[OF assms(1) read])
  then show ?thesis unfolding LintSettings lint_settings_valid_def
    by (simp only: lint_settings.case list_all_iff; blast intro: valid_lint_from_source)
qed

lemma read_source_attribute_valid:
  assumes "list_all (source_token_valid tab) ts" "read_attr ts = Some a"
  shows "attribute_valid a"
proof (cases a)
  case (Allow spec)
  obtain body where shape: "ts = [Atom NameTok ''allow'', Group Round body]"
    and read: "read_lint_settings body = Some spec"
    using assms(2) unfolding Allow read_attr_def
    by (auto simp: map_option_eq_Some split: list.splits lexeme.splits lex_kind.splits delim.splits if_splits)
  have valid: "list_all (source_token_valid tab) body"
  proof -
    have "source_token_valid tab (Group Round body)" using assms(1) unfolding shape by simp
    then show ?thesis by (simp add: source_token_valid_def list_all_iff)
  qed
  show ?thesis unfolding Allow attribute_valid.simps
    by (rule valid_lint_settings_from_source[OF valid read])
qed simp_all

lemma read_source_attrs_valid:
  assumes "list_all (source_token_valid tab) tokens" "read_attrs n tokens = Some (attrs,rest)"
  shows "list_all attribute_valid attrs"
  using assms
proof (induction n tokens arbitrary: attrs rest rule: read_attrs.induct)
  case (2 fuel hash spec ts)
  show ?case
  proof (cases "hash = ''#''")
    case False
    with "2.prems" show ?thesis by simp
  next
    case True
    obtain a more where attr: "read_attr spec = Some a" and attrs: "attrs = a # more"
      and remaining: "read_attrs fuel ts = Some (more,rest)"
      using "2.prems"(2) True by (simp add: Option.bind_eq_Some_conv; blast)
    have box: "source_token_valid tab (Group Square spec)" and tail: "list_all (source_token_valid tab) ts"
      using "2.prems"(1) by simp_all
    have "list_all (source_token_valid tab) spec"
      using box by (simp add: source_token_valid_def list_all_iff)
    from read_source_attribute_valid[OF this attr] "2.IH"[OF True attr tail remaining]
    show ?thesis unfolding attrs by simp
  qed
qed simp_all

private lemma known_lint_path_tokens:
  assumes "source_lint_path tab (LintPath ns)"
  shows "printed_token_names_known tab (lint_path_tokens ns)"
proof -
  have "list_all (\<lambda>s. ty_ident s \<and> symbol tab s \<noteq> None) ns"
    using assms by (simp add: source_lint_path_def list_all_iff)
  then show ?thesis
  proof (induction ns)
    case Nil
    show ?case by (simp add: printed_token_names_known_def)
  next
    case (Cons name ns)
    from Cons.prems have known: "symbol tab name \<noteq> None" and name: "ty_ident name"
      and tail: "list_all (\<lambda>s. ty_ident s \<and> symbol tab s \<noteq> None) ns" by simp_all
    have lifetime: "hd name \<noteq> CHR 0x27" using name unfolding ty_ident_def by blast
    show ?case using Cons.IH[OF tail] known lifetime
      by (cases ns; simp add: printed_token_names_known_def ty_sym_def)
  qed
qed

private lemma all_known_joined_tokens:
  assumes "list_all (printed_token_names_known tab) tokens"
  shows "printed_token_names_known tab (join_tokens (ty_sym '','') tokens)"
  using assms by (induction tokens; simp add: printed_token_names_known_def ty_sym_def list_all_append)

lemma read_lint_reason_name:
  assumes read: "read_lint_settings tokens = Some (LintSettings paths (Some reason))"
    and source: "list_all (source_token_valid tab) tokens"
  shows "symbol tab ''reason'' \<noteq> None"
proof -
  let ?csv = "ty_csv tokens"
  obtain msg rest where shape: "rev ?csv = [Atom NameTok ''reason'',Atom PunctTok ''='',msg] # rest"
    using read unfolding read_lint_settings_def Let_def
    by (cases "rev ?csv"; auto simp: map_option_eq_Some
        split: list.splits lexeme.splits lex_kind.splits option.splits lit.splits if_splits)
  have "list_all (list_all (source_token_valid tab)) (rev ?csv)"
    using ty_csv_keeps_tokens[OF source] by (simp only: list_all_rev)
  then have "source_token_valid tab (Atom NameTok ''reason'')" unfolding shape by simp
  then show ?thesis unfolding source_token_valid_def by simp
qed

lemma read_source_lint_names_known:
  assumes "list_all (source_token_valid tab) tokens"
    "read_lint_settings tokens = Some (LintSettings paths why)"
  shows "printed_token_names_known tab (lint_arguments_tokens paths why)"
proof -
  have parsed: "list_all (source_lint_path tab) paths" by (rule read_source_lint_settings[OF assms])
  have chunk: "printed_token_names_known tab (lint_path_chunk p)" if "p \<in> set paths" for p
  proof -
    have "source_lint_path tab p" using parsed that by (simp add: list_all_iff)
    then show ?thesis by (cases p; simp add: lint_path_chunk_def known_lint_path_tokens)
  qed
  have chunks: "list_all (printed_token_names_known tab) (map lint_path_chunk paths)"
    using chunk by (auto simp: list_all_iff)
  have reason: "list_all (printed_token_names_known tab) (case_option [] (\<lambda>bs. [lint_reason_chunk bs]) why)"
  proof (cases why)
    case None
    then show ?thesis by simp
  next
    case (Some bs)
    have read: "read_lint_settings tokens = Some (LintSettings paths (Some bs))" using assms(2) unfolding Some .
    then have "symbol tab ''reason'' \<noteq> None" by (rule read_lint_reason_name[OF _ assms(1)])
    then show ?thesis unfolding Some
      by (simp add: printed_token_names_known_def lint_reason_chunk_def ty_sym_def del: literal_text.simps)
  qed
  show ?thesis unfolding lint_arguments_tokens_def lint_arg_chunks_def
    using chunks reason by (intro all_known_joined_tokens; simp add: list_all_append)
qed

lemma read_source_module_lints_valid:
  assumes "list_all (source_token_valid tab) tokens"
    and "read_module_lints tokens = Some (specs,rest)"
  shows "list_all lint_settings_valid specs"
  using assms
proof (induction tokens arbitrary: specs rest rule: read_module_lints.induct)
  case (1 h b spec tokens)
  show ?case
  proof (cases "h = ''#'' \<and> b = ''!''")
    case False
    with "1.prems" show ?thesis by simp
  next
    case True
    obtain a more where attr: "read_attr spec = Some (Allow a)"
      and tail: "read_module_lints tokens = Some (more,rest)" and specs: "specs = a # more"
      using "1.prems"(2) True by (auto simp: map_option_eq_Some split: option.splits attr.splits prod.splits)
    have scope: "source_token_valid tab (Group Square spec)" and remaining: "list_all (source_token_valid tab) tokens"
      using "1.prems"(1) by simp_all
    have src: "list_all (source_token_valid tab) spec"
      using scope by (simp add: source_token_valid_def list_all_iff)
    have valid: "lint_settings_valid a" using read_source_attribute_valid[OF src attr] by simp
    have others: "list_all lint_settings_valid more" using "1.IH" True attr tail remaining by blast
    show ?thesis unfolding specs using valid others by simp
  qed
qed simp_all


private lemma source_attribute_group:
  "source_token_valid tab (Group d ts) \<Longrightarrow> list_all (source_token_valid tab) ts"
  by (simp add: source_token_valid_def list_all_iff)

private lemma read_source_derive_name:
  assumes "read_derive ts = Some d" "list_all (source_token_valid tab) ts"
  shows "printed_token_names_known tab [Atom NameTok (derive_text d)]"
proof -
  have "ts = [Atom NameTok (derive_text d)]"
    using assms(1)
    by (cases d; auto simp: read_derive_def split: list.splits lexeme.splits lex_kind.splits if_splits)
  then show ?thesis using assms(2)
    by (simp add: source_token_valid_def printed_token_names_known_def)
qed

private lemma read_source_derive_names:
  assumes "ty_map_options read_derive chunks = Some ds"
    and "list_all (list_all (source_token_valid tab)) chunks"
  shows "list_all (printed_token_names_known tab) (map (\<lambda>d. [Atom NameTok (derive_text d)]) ds)"
  using assms
proof (induction chunks arbitrary: ds)
  case Nil
  then show ?case by simp
next
  case (Cons ts chunks)
  obtain d rest where read: "read_derive ts = Some d"
    and read_rest: "ty_map_options read_derive chunks = Some rest" and ds: "ds = d # rest"
    using Cons.prems(1) by (cases "read_derive ts"; auto simp: map_option_eq_Some)
  have src: "list_all (source_token_valid tab) ts" and tail: "list_all (list_all (source_token_valid tab)) chunks"
    using Cons.prems(2) by simp_all
  show ?case unfolding ds
    using read_source_derive_name[OF read src] Cons.IH[OF read_rest tail] by simp
qed

lemma read_source_attribute_names:
  assumes source: "list_all (source_token_valid tab) ts" and read: "read_attr ts = Some a"
  shows "printed_token_names_known tab (attribute_body_tokens a)"
proof (cases a)
  case Inline
  have shape: "ts = [Atom NameTok ''inline'']" using read unfolding Inline read_attr_def
    by (auto simp: map_option_eq_Some split: list.splits lexeme.splits lex_kind.splits delim.splits if_splits)
  show ?thesis using source unfolding Inline shape
    by (simp add: source_token_valid_def printed_token_names_known_def)
next
  case TestAttr
  have shape: "ts = [Atom NameTok ''test'']" using read unfolding TestAttr read_attr_def
    by (auto simp: map_option_eq_Some split: list.splits lexeme.splits lex_kind.splits delim.splits if_splits)
  show ?thesis using source unfolding TestAttr shape
    by (simp add: source_token_valid_def printed_token_names_known_def)
next
  case CfgTest
  have shape: "ts = [Atom NameTok ''cfg'', Group Round [Atom NameTok ''test'']]" using read unfolding CfgTest read_attr_def
    by (auto simp: map_option_eq_Some split: list.splits lexeme.splits lex_kind.splits delim.splits if_splits)
  show ?thesis using source unfolding CfgTest shape
    by (simp add: source_token_valid_def printed_token_names_known_def)
next
  case ReprTransparent
  have shape: "ts = [Atom NameTok ''repr'', Group Round [Atom NameTok ''transparent'']]" using read unfolding ReprTransparent read_attr_def
    by (auto simp: map_option_eq_Some split: list.splits lexeme.splits lex_kind.splits delim.splits if_splits)
  show ?thesis using source unfolding ReprTransparent shape
    by (simp add: source_token_valid_def printed_token_names_known_def)
next
  case (Derive ds)
  obtain body where shape: "ts = [Atom NameTok ''derive'', Group Round body]"
    and parsed: "ty_map_options read_derive (ty_csv body) = Some ds"
    using read unfolding Derive read_attr_def
    by (auto simp: map_option_eq_Some split: list.splits lexeme.splits lex_kind.splits delim.splits if_splits)
  have name: "source_token_valid tab (Atom NameTok ''derive'')"
    and grp: "source_token_valid tab (Group Round body)" using source unfolding shape by simp_all
  have chunks: "list_all (list_all (source_token_valid tab)) (ty_csv body)"
    by (rule ty_csv_keeps_tokens[OF source_attribute_group[OF grp]])
  have joined: "printed_token_names_known tab (join_tokens (ty_sym '','') (map (\<lambda>d. [Atom NameTok (derive_text d)]) ds))"
    by (rule all_known_joined_tokens[OF read_source_derive_names[OF parsed chunks]])
  show ?thesis using name joined unfolding Derive
    by (simp add: source_token_valid_def printed_token_names_known_def)
next
  case (Allow spec)
  obtain body where shape: "ts = [Atom NameTok ''allow'', Group Round body]"
    and parsed: "read_lint_settings body = Some spec"
    using read unfolding Allow read_attr_def
    by (auto simp: map_option_eq_Some split: list.splits lexeme.splits lex_kind.splits delim.splits if_splits)
  have name: "source_token_valid tab (Atom NameTok ''allow'')"
    and group: "source_token_valid tab (Group Round body)" using source unfolding shape by simp_all
  obtain ps why where spec: "spec = LintSettings ps why" by (cases spec)
  have known: "printed_token_names_known tab (lint_arguments_tokens ps why)"
    using read_source_lint_names_known[OF source_attribute_group[OF group]] parsed unfolding spec by blast
  show ?thesis using name known unfolding Allow spec
    by (simp add: source_token_valid_def printed_token_names_known_def)
qed

lemma read_source_outer_attribute_names:
  assumes "list_all (source_token_valid tab) tokens" "read_attrs n tokens = Some (attrs,rest)"
  shows "printed_token_names_known tab (outer_attribute_tokens attrs)"
  using assms
proof (induction n tokens arbitrary: attrs rest rule: read_attrs.induct)
  case (2 fuel hash spec ts)
  show ?case
  proof (cases "hash = ''#''")
    case False
    with "2.prems" show ?thesis by (simp add: outer_attribute_tokens_def printed_token_names_known_def)
  next
    case True
    obtain a more where attr: "read_attr spec = Some a" and attrs: "attrs = a # more"
      and remaining: "read_attrs fuel ts = Some (more,rest)"
      using "2.prems"(2) True by (simp add: Option.bind_eq_Some_conv; blast)
    have box: "source_token_valid tab (Group Square spec)" and tail: "list_all (source_token_valid tab) ts"
      using "2.prems"(1) by simp_all
    have one: "printed_token_names_known tab (attribute_body_tokens a)"
      by (rule read_source_attribute_names[OF source_attribute_group[OF box] attr])
    have more: "printed_token_names_known tab (outer_attribute_tokens more)"
      by (rule "2.IH"[OF True attr tail remaining])
    show ?thesis unfolding attrs using one more
      by (simp add: outer_attribute_tokens_def printed_token_names_known_def ty_sym_def list_all_append)
  qed
qed (simp_all add: outer_attribute_tokens_def printed_token_names_known_def)

lemma read_source_module_lint_names:
  assumes "list_all (source_token_valid tab) tokens"
    and "read_module_lints tokens = Some (specs,rest)"
  shows "printed_token_names_known tab (module_attribute_tokens specs)"
  using assms
proof (induction tokens arbitrary: specs rest rule: read_module_lints.induct)
  case (1 h b spec tokens)
  show ?case
  proof (cases "h = ''#'' \<and> b = ''!''")
    case False
    with "1.prems" show ?thesis by (simp add: printed_token_names_known_def module_attribute_tokens_def)
  next
    case True
    obtain a more where attr: "read_attr spec = Some (Allow a)"
      and tail: "read_module_lints tokens = Some (more,rest)" and specs: "specs = a # more"
      using "1.prems"(2) True by (auto simp: map_option_eq_Some split: option.splits attr.splits prod.splits)
    have scope: "source_token_valid tab (Group Square spec)" and remaining: "list_all (source_token_valid tab) tokens"
      using "1.prems"(1) by simp_all
    have one: "printed_token_names_known tab (attribute_body_tokens (Allow a))"
      by (rule read_source_attribute_names[OF source_attribute_group[OF scope] attr])
    have others: "printed_token_names_known tab (module_attribute_tokens more)"
      using "1.IH" True attr tail remaining by blast
    show ?thesis unfolding specs using one others
      by (simp add: printed_token_names_known_def module_attribute_tokens_def ty_sym_def list_all_append)
  qed
qed (simp_all add: printed_token_names_known_def module_attribute_tokens_def)

end
end
