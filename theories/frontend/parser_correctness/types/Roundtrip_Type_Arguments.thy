theory Roundtrip_Type_Arguments
  imports Roundtrip_Compound_Types
begin

context begin

lemma source_generic_argument_forms:
  assumes parsed: "generic_args n tab tokens = Some (args,rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and child: "\<And>ts t. read_type n tab ts = Some (t,[]) \<Longrightarrow>
        list_all (source_token_valid tab) ts \<Longrightarrow>
        \<exists>f. valid f \<and> ast f = t"
  shows "\<exists>fs. list_all valid fs \<and> map ast fs = args \<and> list_all (source_token_valid tab) rest"
proof (cases "ty_starts (ty_sym ''::'') tokens")
  case False
  then show ?thesis using parsed source by (intro exI[of _ "[]"]; simp add: generic_args_def)
next
  case True
  obtain inside where angles: "ty_open_angles (tl tokens) = Some (inside,rest)"
    and args: "ty_map_options (whole (read_type n tab)) (ty_csv inside) = Some args"
    using parsed True unfolding generic_args_def by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have tail: "list_all (source_token_valid tab) (tl tokens)" using source by (cases tokens; simp)
  have inside: "list_all (source_token_valid tab) inside" and rest: "list_all (source_token_valid tab) rest"
    using ty_angle_result_has_source_tokens[OF tail angles] by blast+
  have forms: "\<exists>fs. list_all valid fs \<and> map ast fs = args"
  proof (rule reader_list_images[OF args ty_csv_keeps_tokens[OF inside]])
    fix ts t
    assume ts: "list_all (source_token_valid tab) ts"
      and read: "whole (read_type n tab) ts = Some t"
    have parsed: "read_type n tab ts = Some (t,[])" using read by (cases "read_type n tab ts"; auto simp: whole_def split: prod.splits list.splits if_splits)
    show "\<exists>f. valid f \<and> ast f = t"
      by (rule child[OF parsed ts])
  qed
  show ?thesis using forms rest by blast
qed

lemma read_source_generic_type_arguments:
  assumes parsed: "generic_args n tab tokens = Some (args,rest)"
    and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>fs. list_all (compound_type_valid tab) fs \<and>
    map compound_type_ast fs = args \<and> list_all (source_token_valid tab) rest"
proof (rule source_generic_argument_forms[OF parsed source])
  fix ts t
  assume "read_type n tab ts = Some (t,[])" "list_all (source_token_valid tab) ts"
  from read_source_compound_type[OF this] show "\<exists>f. compound_type_valid tab f \<and> compound_type_ast f = t" by simp
qed

lemma read_source_generic_path_arguments:
  assumes parsed: "generic_args n tab tokens = Some (args,rest)"
    and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>fs. list_all (type_path_tree_valid tab) fs \<and>
    map (type_path_tree_ast tab) fs = args \<and> list_all (source_token_valid tab) rest"
proof (rule source_generic_argument_forms[OF parsed source])
  fix ts t
  assume "read_type n tab ts = Some (t,[])" "list_all (source_token_valid tab) ts"
  from read_source_generic_path_tree[OF this] show
    "\<exists>f. type_path_tree_valid tab f \<and> type_path_tree_ast tab f = t" by simp
qed

lemma generic_argument_source_names:
  assumes forms: "list_all (compound_type_valid tab) fs"
  shows "list_all (printed_token_names_known tab) (map compound_type_tokens fs)"
  using forms compound_type_names_known by (simp add: list_all_iff)

definition turbofish_prefix where
  "turbofish_prefix fs =
    (let args = join_type_prefixes fs in
      \<lparr>type_prefix_text = ''::<'' @ type_prefix_text args,
       type_prefix_tokens = ty_sym ''::'' # ty_sym ''<'' # type_prefix_tokens args,
       type_prefix_steps = 2 + type_prefix_steps args,
       type_closing_count = Suc (type_closing_count args)\<rparr>)"

lemma scan_turbofish_double_colon:
  "lx_scan (Suc n) (''::'' @ rest) a st = lx_scan n rest (ty_sym ''::'' # a) st"
  by (cases rest; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_name_start_def lx_digit_def
      lx_punctuation_def lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

lemma turbofish_prefix_lexes:
  assumes args: "list_all type_prefix_lexes fs" "list_all type_prefix_has_start fs" "fs \<noteq> []"
  shows "type_prefix_lexes (turbofish_prefix fs)"
proof -
  let ?args = "join_type_prefixes fs"
  let ?prefix = "turbofish_prefix fs"
  have scan: "type_prefix_lexes ?args" by (rule joined_type_prefix_lexes[OF args(1,2)])
  obtain c cs where arg: "type_prefix_text ?args = c # cs" and stops: "c \<noteq> CHR ''<''" "c \<noteq> CHR ''=''"
    using joined_type_prefix_starts[OF args(2,3)] unfolding type_prefix_has_start_def by blast
  show ?thesis unfolding type_prefix_lexes_def
  proof (intro allI impI)
    fix n :: nat and b :: char and rest :: string and a :: "lexeme list"
      and st :: "(delim \<times> lexeme list) list"
    assume sep: "type_prefix_separator b"
    let ?left = "b # rest"
    let ?acc = "ty_sym ''<'' # ty_sym ''::'' # a"
    let ?fuel = "type_prefix_steps ?args + n"
    have first: "lx_scan (Suc (Suc ?fuel)) (''::<'' @ type_prefix_text ?args @ ?left) a st =
        lx_scan ?fuel (type_prefix_text ?args @ ?left) ?acc st"
      unfolding arg by (simp only: append_Cons append_Nil scan_turbofish_double_colon[unfolded append_Cons append_Nil]
         scan_opening_type_angle[OF stops])
    have read: "lx_scan ?fuel (type_prefix_text ?args @ ?left) ?acc st =
        lx_scan n ?left (rev (type_prefix_tokens ?args) @ ?acc) st"
      using scan sep unfolding type_prefix_lexes_def by blast
    have cost: "2 + type_prefix_steps ?args + n = Suc (Suc ?fuel)" by simp
    show "lx_scan (type_prefix_steps ?prefix + n) (type_prefix_text ?prefix @ ?left) a st =
        lx_scan n ?left (rev (type_prefix_tokens ?prefix) @ a) st"
      using trans[OF first read]
      unfolding turbofish_prefix_def Let_def printed_type_prefix.select_convs
      by (simp only: append_assoc append_Cons append_Nil rev.simps cost)
  qed
qed

lemma print_turbofish_prefix:
  assumes "fs \<noteq> []"
  shows "complete_type_prefix_text (turbofish_prefix fs) =
    ''::'' @ angles (map complete_type_prefix_text fs)"
proof -
  have tail: "replicate (Suc j) (CHR ''>'') = replicate j (CHR ''>'') @ ''>''" for j
    by (induction j; simp)
  have layout: "complete_type_prefix_text (turbofish_prefix fs) =
      ''::<'' @ complete_type_prefix_text (join_type_prefixes fs) @ ''>''"
    unfolding turbofish_prefix_def Let_def complete_type_prefix_text_def printed_type_prefix.select_convs
    by (simp only: tail append_assoc)
  show ?thesis unfolding layout complete_joined_type_text using assms by (simp add: angles_def enclosure_def)
qed

private lemma normalized_turbofish_tokens:
  "expand_type_tokens (complete_type_prefix_tokens (turbofish_prefix fs)) =
    ty_sym ''::'' # ty_sym ''<'' #
    join_tokens (ty_sym '','') (map (expand_type_tokens \<circ> complete_type_prefix_tokens) fs) @ [ty_sym ''>'']"
proof -
  let ?args = "join_type_prefixes fs"
  have extra: "replicate (Suc j) (ty_sym ''>'') = replicate j (ty_sym ''>'') @ [ty_sym ''>'']" for j
    by (induction j; simp)
  have split: "expand_type_tokens (complete_type_prefix_tokens (turbofish_prefix fs)) =
    ty_sym ''::'' # ty_sym ''<'' # expand_type_tokens (complete_type_prefix_tokens ?args) @ [ty_sym ''>'']"
    unfolding expand_type_prefix_closers turbofish_prefix_def Let_def printed_type_prefix.select_convs
    by (simp add: extra[unfolded replicate.simps(2) ty_sym_def] ty_sym_def)
  show ?thesis unfolding split expanded_joined_type_tokens by (rule refl)
qed

lemma read_printed_turbofish:
  assumes forms: "list_all (type_path_tree_valid tab) fs"
    and budget: "list_all (\<lambda>f. type_path_tree_depth f \<le> n) fs"
  shows "generic_args n tab
       (complete_type_prefix_tokens (turbofish_prefix (map type_path_tree_prefix fs)) @ rest) =
    Some (map (type_path_tree_ast tab) fs,rest)"
proof -
  let ?prefix = "turbofish_prefix (map type_path_tree_prefix fs)"
  let ?ts = "complete_type_prefix_tokens ?prefix"
  let ?chunks = "map normalized_tree_tokens fs"
  let ?body = "join_tokens (ty_sym '','') ?chunks"
  have joined: "list_all balanced_angles ?chunks"
    "list_all (\<lambda>x. x \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 x) ?chunks"
    using forms normalized_tree_parts by (auto simp: list_all_iff)
  have tokens: "expand_type_tokens ?ts = ty_sym ''::'' # ty_sym ''<'' # ?body @ [ty_sym ''>'']"
    using normalized_turbofish_tokens[of "map type_path_tree_prefix fs"]
    by (simp add: normalized_tree_tokens_def[symmetric] map_map comp_def)
  have first: "\<exists>tail. ?ts = ty_sym ''::'' # tail"
    by (simp add: complete_type_prefix_tokens_def turbofish_prefix_def Let_def)
  then obtain tail where ts: "?ts = ty_sym ''::'' # tail" by blast
  have normalized: "expand_type_tokens tail = ty_sym ''<'' # ?body @ [ty_sym ''>'']"
    using tokens unfolding ts by (simp add: ty_sym_def)
  have open_normal: "ty_open_angles (expand_type_tokens tail) = Some (?body,[])"
    unfolding normalized using open_balanced_angles[OF generic_type_many_balanced[OF joined(1)], of "[]"] by simp
  obtain raw where open_raw: "ty_open_angles tail = Some (raw,[])"
    and raw: "expand_type_tokens raw = ?body"
    using open_normal unfolding angle_open_expands_types
    by (cases "ty_open_angles tail"; auto simp: expand_type_tokens_empty split: prod.splits)
  have read: "whole (read_type n tab) (normalized_tree_tokens f) = Some (type_path_tree_ast tab f)"
    if "f \<in> set fs" for f
  proof -
    have "type_path_tree_valid tab f" "type_path_tree_depth f \<le> n"
      using forms budget that by (simp_all add: list_all_iff)
    then show ?thesis by (rule read_normalized_type_path_tree)
  qed
  have parsed: "ty_map_options (whole (read_type n tab)) (ty_csv ?body) = Some (map (type_path_tree_ast tab) fs)"
    unfolding csv_of_angle_chunks[OF joined(2)]
    by (rule read_complete_list[where reader="whole (read_type n tab)" and encode=normalized_tree_tokens
          and expected="type_path_tree_ast tab"]; simp add: list_all_iff read)
  have read_raw: "ty_map_options (whole (read_type n tab)) (ty_csv raw) = Some (map (type_path_tree_ast tab) fs)"
  proof -
    have invariant: "ty_map_options (whole (read_type n tab)) (map expand_type_tokens cs) =
          ty_map_options (whole (read_type n tab)) cs" for cs
      by (induction cs; simp add: whole_type_after_expanding split: option.splits)
    show ?thesis using parsed unfolding raw[symmetric] type_csv_expands invariant .
  qed
  show ?thesis unfolding ts append_Cons generic_args_def
    by (simp add: ty_sym_def closed_opening_angle_list_append[OF open_raw] read_raw)
qed

lemma turbofish_argument_depth:
  assumes f: "f \<in> set fs" and valid: "type_path_tree_valid tab f"
  shows "type_path_tree_depth f \<le> 2 * weight (complete_type_prefix_tokens (turbofish_prefix (map type_path_tree_prefix fs)))"
proof -
  have member: "type_path_tree_prefix f \<in> set (map type_path_tree_prefix fs)" using f by simp
  show ?thesis using type_path_tree_weight[OF valid] joined_type_prefix_weight[OF member]
    by (simp add: complete_type_prefix_tokens_def turbofish_prefix_def Let_def; arith)
qed

lemma turbofish_path_tree_layout:
  assumes "fs \<noteq> []"
  shows "complete_type_prefix_tokens (turbofish_prefix (map type_path_tree_prefix fs)) =
        ty_sym ''::'' # complete_type_prefix_tokens (type_path_tree_prefix (TypePathTree (PlainRelative []) fs))"
  using assms
  by (simp add: turbofish_prefix_def complete_type_prefix_tokens_def generic_type_path_prefix_def Let_def)

lemma turbofish_path_tree_span:
  assumes "fs \<noteq> []" and sep: "sep \<notin> {''::'', ''<'', ''<<'', ''>'', ''>>'', ''!'', ''->'', ''&'', ''&&''}"
  shows "angle_span (ty_sym sep) 0 (complete_type_prefix_tokens (turbofish_prefix (map type_path_tree_prefix fs))) = Some 0"
proof -
  have "angle_span (ty_sym sep) 0 (complete_type_prefix_tokens (type_path_tree_prefix (TypePathTree (PlainRelative []) fs))) = Some 0"
    by (rule complete_type_path_tree_span; use sep in simp_all)
  then show ?thesis unfolding turbofish_path_tree_layout[OF assms(1)] using sep by (simp add: ty_sym_def)
qed

lemma turbofish_path_tree_no_marker:
  assumes "fs \<noteq> []" and sep: "sep \<notin> {''::'', ''<'', ''>'', ''>>'', '','', ''!'', ''->'', ''&'', ''&&''}"
  shows "ty_sym sep \<notin> set (complete_type_prefix_tokens (turbofish_prefix (map type_path_tree_prefix fs)))"
  unfolding turbofish_path_tree_layout[OF assms(1)]
  using no_separator_punct_in_path_tree[OF sep, of "TypePathTree (PlainRelative []) fs"] sep
  by (simp add: ty_sym_def)

abbreviation path_type_arguments where
  "path_type_arguments fs \<equiv> turbofish_prefix (map type_path_tree_prefix fs)"

lemma turbofish_path_tree_width:
  assumes forms: "list_all (type_path_tree_valid tab) fs"
  shows "complete_type_prefix_steps (path_type_arguments fs) \<le> length (complete_type_prefix_text (path_type_arguments fs))"
proof -
  let ?prefixes = "map type_path_tree_prefix fs"
  let ?args = "join_type_prefixes ?prefixes"
  have forms: "list_all (\<lambda>f. type_prefix_steps f \<le> length (type_prefix_text f)) ?prefixes"
    using forms type_path_tree_width by (auto simp: list_all_iff)
  have costs: "type_prefix_steps ?args \<le> length (type_prefix_text ?args)"
    by (rule joined_type_prefix_width[OF forms])
  show ?thesis using costs closing_angle_count_bound[of "Suc (type_closing_count ?args)"]
    unfolding complete_type_prefix_steps_def complete_type_prefix_text_def turbofish_prefix_def Let_def
    by (simp only: printed_type_prefix.select_convs length_append length_replicate; simp; arith)
qed

lemma turbofish_path_tree_names:
  assumes forms: "list_all (type_path_tree_valid tab) fs"
  shows "printed_token_names_known tab (complete_type_prefix_tokens (path_type_arguments fs))"
proof -
  have names: "list_all (\<lambda>f. printed_token_names_known tab (type_prefix_tokens f)) (map type_path_tree_prefix fs)"
    using forms type_path_tree_names by (simp add: list_all_iff)
  have joined: "printed_token_names_known tab (type_prefix_tokens (join_type_prefixes (map type_path_tree_prefix fs)))"
    by (rule joined_type_prefix_names[OF names])
  show ?thesis by (rule complete_type_prefix_known; use joined in
      \<open>simp add: turbofish_prefix_def Let_def printed_token_names_known_def ty_sym_def\<close>)
qed

lemma written_path_excludes_kw:
  assumes names: "written_path_names tab ns" and blocked: "\<not> ty_ident kw"
  shows "token_name kw \<notin> set (written_path_tokens ns)"
proof -
  have safe: "fst e \<noteq> kw" if "e \<in> set ns" for e
  proof -
    have "case e of (s,i) \<Rightarrow> ty_ident s \<and> symbol tab s = Some i"
      using names that unfolding written_path_names_def list_all_iff by blast
    then show ?thesis using blocked by (cases e; auto)
  qed
  have "list_all (\<lambda>e. fst e \<noteq> kw) ns" by (simp add: list_all_iff safe)
  then show ?thesis by (induction ns; auto simp: token_name_def ty_sym_def)
qed

private lemma close_tokens_excludes_kw:
  "token_name kw \<notin> set (closing_angle_tokens n)"
  by (induction n rule: closing_angle_tokens.induct; simp add: ty_sym_def token_name_def)

private lemma joined_prefix_excludes_kw:
  "list_all (\<lambda>f. token_name kw \<notin> set (type_prefix_tokens f)) fs \<Longrightarrow>
    token_name kw \<notin> set (type_prefix_tokens (join_type_prefixes fs))"
  by (induction fs; auto simp: Let_def complete_type_prefix_tokens_def ty_sym_def token_name_def
    close_tokens_excludes_kw[unfolded token_name_def] split: if_splits)

lemma type_tree_prefix_excludes_kw:
  assumes valid: "type_path_tree_valid tab f" and blocked: "\<not> ty_ident kw" and not_hole: "kw \<noteq> ''_''" and not_dyn: "kw \<noteq> ''dyn''"
    and not_ref: "kw \<noteq> ''mut''" "hd kw \<noteq> CHR 0x27"
  shows "token_name kw \<notin> set (type_prefix_tokens (type_path_tree_prefix f))"
  using valid
proof (induction f)
  case (SquareTypeTree len child)
  show ?case by (cases len; simp add: token_name_def)
next
  case (CallableTypeTree fs ret)
  have f: "kw \<noteq> ''Fn''" using blocked by (auto simp: ty_ident_def)
  show ?case using CallableTypeTree.prems CallableTypeTree.IH(2) not_dyn f
    by (simp add: callable_type_prefix_def token_name_def ty_sym_def)
next
  case (ReferenceTypeTree count l m child)
  have amps: "token_name kw \<notin> set (reference_ampersands n)" for n
    by (induction n rule: reference_ampersands.induct; simp add: token_name_def ty_sym_def)
  have other: "kw \<noteq> CHR 0x27 # s" for s using not_ref(2) by auto
  show ?case using ReferenceTypeTree.IH ReferenceTypeTree.prems amps[of "Suc count"] not_ref(1)
    by (cases l; cases m; simp add: reference_run_prefix_def reference_lifetime_tokens_def token_name_def other split: prod.splits)
next
  case (TupleTypeTree fs)
  show ?case by (simp add: tuple_type_prefix_def token_name_def)
next
  case NeverTypeTree
  show ?case by (simp add: ty_sym_def token_name_def)
next
  case UnitTypeTree
  show ?case by (simp add: token_name_def)
next
  case InferredTypeTree
  show ?case using not_hole by (simp add: token_name_def)
next
  case (TypePathTree p ts)
  have path: "plain_path_valid tab p" and valid: "list_all (type_path_tree_valid tab) ts"
    using TypePathTree.prems by simp_all
  have first: "token_name kw \<notin> set (plain_type_tokens p)"
  proof (cases p)
    case (PlainRelative ns)
    have "written_path_names tab ns" using path unfolding PlainRelative by simp
    then show ?thesis unfolding PlainRelative plain_type_tokens.simps by (rule written_path_excludes_kw[OF _ blocked])
  next
    case (PlainAbsolute root ns)
    have "written_path_names tab ns" using path unfolding PlainAbsolute by simp
    then show ?thesis using written_path_excludes_kw[OF _ blocked, of tab ns] unfolding PlainAbsolute
      by (simp add: token_name_def ty_sym_def)
  qed
  have args: "list_all (\<lambda>f. token_name kw \<notin> set (type_prefix_tokens f)) (map type_path_tree_prefix ts)"
    using TypePathTree.IH valid by (auto simp: list_all_iff)
  show ?case using first joined_prefix_excludes_kw[OF args]
    by (cases "ts = []"; simp add: type_path_prefix_def generic_type_path_prefix_def Let_def ty_sym_def
        token_name_def)
qed

lemma written_path_no_if:
  assumes "written_path_names tab ns"
  shows "token_name ''if'' \<notin> set (written_path_tokens ns)"
  by (rule written_path_excludes_kw[OF assms]; simp add: ty_ident_def)

lemma complete_tree_excludes_kw:
  assumes "type_path_tree_valid tab f" "\<not> ty_ident kw" "kw \<noteq> ''_''" "kw \<noteq> ''dyn''"
    "kw \<noteq> ''mut''" "hd kw \<noteq> CHR 0x27"
  shows "token_name kw \<notin> set (complete_type_prefix_tokens (type_path_tree_prefix f))"
  using type_tree_prefix_excludes_kw[OF assms] close_tokens_excludes_kw
  by (simp add: complete_type_prefix_tokens_def)

lemma turbofish_path_tree_no_if:
  assumes forms: "list_all (type_path_tree_valid tab) fs"
  shows "token_name ''if'' \<notin> set (complete_type_prefix_tokens (path_type_arguments fs))"
proof -
  have blocked: "\<not> ty_ident ''if''" "''if'' \<noteq> ''_''" "''if'' \<noteq> ''dyn''"
      "''if'' \<noteq> ''mut''" "hd ''if'' \<noteq> CHR 0x27" by (simp_all add: ty_ident_def)
  have args: "list_all (\<lambda>f. token_name ''if'' \<notin> set (type_prefix_tokens f)) (map type_path_tree_prefix fs)"
    using forms type_tree_prefix_excludes_kw[OF _ blocked] by (auto simp: list_all_iff)
  show ?thesis using joined_prefix_excludes_kw[OF args] close_tokens_excludes_kw[where kw="''if''"]
    by (simp add: complete_type_prefix_tokens_def turbofish_prefix_def Let_def
        token_name_def ty_sym_def)
qed

private lemma close_tokens_no_semicolon:
  "ty_sym '';'' \<notin> set (closing_angle_tokens n)"
  by (induction n rule: closing_angle_tokens.induct; simp add: ty_sym_def)

private lemma joined_prefix_no_semicolon:
  "list_all (\<lambda>f. ty_sym '';'' \<notin> set (type_prefix_tokens f)) fs \<Longrightarrow>
    ty_sym '';'' \<notin> set (type_prefix_tokens (join_type_prefixes fs))"
  by (induction fs; auto simp: Let_def complete_type_prefix_tokens_def ty_sym_def
        close_tokens_no_semicolon[unfolded ty_sym_def] split: if_splits)

private lemma type_tree_prefix_no_semicolon:
  "ty_sym '';'' \<notin> set (type_prefix_tokens (type_path_tree_prefix f))"
  using no_separator_punct_in_path_tree[of "'';''" f] by (simp add: complete_type_prefix_tokens_def)

lemma turbofish_path_tree_no_semicolon:
  "ty_sym '';'' \<notin> set (complete_type_prefix_tokens (path_type_arguments fs))"
proof -
  have args: "list_all (\<lambda>f. ty_sym '';'' \<notin> set (type_prefix_tokens f)) (map type_path_tree_prefix fs)"
    by (simp add: list_all_iff type_tree_prefix_no_semicolon)
  show ?thesis using joined_prefix_no_semicolon[OF args] close_tokens_no_semicolon
    by (simp add: complete_type_prefix_tokens_def turbofish_prefix_def Let_def ty_sym_def
          close_tokens_no_semicolon[unfolded ty_sym_def])
qed

end

end
