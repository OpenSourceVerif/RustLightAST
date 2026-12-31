theory Roundtrip_Tuple_Patterns
  imports Roundtrip_Literal_Patterns
begin

context begin

lemma read_pattern_tuple:
  assumes commas: "ty_parts (ty_sym '','') tokens \<noteq> [tokens]" and nonempty: "tokens \<noteq> []"
    and parsed: "ty_map_options (read_pattern fuel tab) (ty_csv tokens) = Some components"
  shows "read_pattern (Suc fuel) tab [Group Round tokens] = Some (PTuple components)"
  using commas[unfolded ty_sym_def] nonempty parsed
  by (subst read_pattern.simps(2);
     cases tokens; simp add: Let_def read_integer_range_pattern_def ty_sym_def
        del: read_pattern.simps(2))

definition printed_tuple_pattern where
  "printed_tuple_pattern fs =
     \<lparr>match_pattern_ast = PTuple (map match_pattern_ast fs),
      match_pattern_text = tuple_text (map match_pattern_text fs),
      match_pattern_tokens = [Group Round (tuple_argument_tokens (map match_pattern_tokens fs))],
      match_pattern_steps = tuple_scan_steps (map match_pattern_steps fs)\<rparr>"

private lemma argument_tuple_layout:
  "tuple_argument_tokens ts = join_tokens (ty_sym '','') (type_tuple_chunks ts)"
proof (cases "length ts = 1")
  case True
  then obtain t where ts: "ts = [t]" by (cases ts; auto)
  show ?thesis by (simp add: ts tuple_argument_tokens_def type_tuple_chunks_def)
next
  case False
  then show ?thesis by (simp add: tuple_argument_tokens_def type_tuple_chunks_def)
qed

private lemma canonical_tuple_pattern_parts:
  assumes types: "list_all (\<lambda>ts. ts \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 ts) fs"
    and nonempty: "fs \<noteq> []"
  shows "ty_csv (tuple_argument_tokens fs) = fs"
    "ty_parts (ty_sym '','') (tuple_argument_tokens fs) \<noteq> [tuple_argument_tokens fs]"
    "tuple_argument_tokens fs \<noteq> []"
proof -
  let ?packed = "tuple_argument_tokens fs"
  let ?chunks = "type_tuple_chunks fs"
  have opaque: "list_all (opaque_angle_chunk (ty_sym '','') 0) ?chunks"
    using types unfolding type_tuple_chunks_def by (auto simp: list_all_append list_all_iff flat_chunk_def opaque_angle_chunk_def)
  have chunks: "?chunks \<noteq> []" using nonempty unfolding type_tuple_chunks_def by simp
  have parsed: "ty_parts (ty_sym '','') ?packed = ?chunks"
    unfolding argument_tuple_layout by (rule split_angle_joined_parts[OF opaque chunks]; simp add: ty_sym_def)
  have cleaned: "ty_csv ?packed = (if last ?chunks = [] then butlast ?chunks else ?chunks)"
    by (simp only: ty_csv_def Let_def parsed)
  have size: "1 < length ?chunks" using nonempty
    by (cases fs; simp add: type_tuple_chunks_def)
  show "ty_csv ?packed = fs"
  proof (cases "length fs = 1")
    case True
    then show ?thesis unfolding cleaned by (simp add: type_tuple_chunks_def)
  next
    case False
    have "last fs \<in> set fs" by (rule last_in_set[OF nonempty])
    then have present: "last fs \<noteq> []" using types unfolding list_all_iff by blast
    show ?thesis unfolding cleaned using False present by (simp add: type_tuple_chunks_def)
  qed
  show "ty_parts (ty_sym '','') ?packed \<noteq> [?packed]" unfolding parsed
  proof
    assume eq: "?chunks = [?packed]"
    have "length ?chunks = 1" using arg_cong[OF eq, of length] by simp
    with size show False by simp
  qed
  show "?packed \<noteq> []"
  proof
    assume empty: "?packed = []"
    have "length (ty_parts (ty_sym '','') ?packed) = 1"
      unfolding empty ty_parts_def by simp
    then show False using size unfolding parsed by simp
  qed
qed

private lemma tuple_pattern_reader:
  assumes valid: "list_all (match_rendered_pattern_valid tab) fs" and fs: "fs \<noteq> []"
    and pieces: "list_all (\<lambda>t. t \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 t) (map match_pattern_tokens fs)"
    and fuel: "2 * weight (match_pattern_tokens (printed_tuple_pattern fs)) + 1 \<le> n"
  shows "read_pattern n tab (match_pattern_tokens (printed_tuple_pattern fs)) =
      Some (match_pattern_ast (printed_tuple_pattern fs))"
proof -
  let ?pieces = "map match_pattern_tokens fs"
  let ?tokens = "tuple_argument_tokens ?pieces"
  have n_positive: "0 < n" using fuel by arith
  then obtain k where n: "n = Suc k" by (cases n; auto)
  have part_data: "ty_csv ?tokens = ?pieces" "ty_parts (ty_sym '','') ?tokens \<noteq> [?tokens]" "?tokens \<noteq> []"
    using canonical_tuple_pattern_parts[OF pieces] fs by simp_all
  have cost: "2 * weight ?tokens + 1 \<le> k"
    using fuel unfolding n printed_tuple_pattern_def
    by (simp add: group_token_count weight_def; arith)
  have child_read: "read_pattern k tab (match_pattern_tokens f) = Some (match_pattern_ast f)"
    if f: "f \<in> set fs" for f
  proof -
    have child: "match_rendered_pattern_valid tab f" using valid f unfolding list_all_iff by blast
    have member: "match_pattern_tokens f \<in> set (type_tuple_chunks ?pieces)"
      using f by (simp add: type_tuple_chunks_def)
    have size: "2 * weight (match_pattern_tokens f) + 1 \<le> k"
      using weight_join_contains[OF member, of "ty_sym '',''"] cost unfolding argument_tuple_layout by arith
    show ?thesis using child size unfolding match_rendered_pattern_valid_def by blast
  qed
  have components: "ty_map_options (read_pattern k tab) (ty_csv ?tokens) = Some (map match_pattern_ast fs)"
    unfolding part_data(1)
    by (rule read_complete_list[where reader="read_pattern k tab" and encode=match_pattern_tokens and expected=match_pattern_ast];
       simp add: list_all_iff child_read)
  show ?thesis unfolding n printed_tuple_pattern_def match_rendered_pattern.select_convs
    by (rule read_pattern_tuple[OF part_data(2,3) components])
qed

private lemma scanned_tuple_pattern:
  assumes valid: "list_all (match_rendered_pattern_valid tab) fs"
  shows "scans_closed_piece (match_pattern_steps (printed_tuple_pattern fs))
    (match_pattern_text (printed_tuple_pattern fs)) (match_pattern_tokens (printed_tuple_pattern fs))"
proof -
  have child: "match_rendered_pattern_valid tab f" if "f \<in> set fs" for f
    using valid that unfolding list_all_iff by blast
  have children: "list_all (piece_valid match_pattern_steps match_pattern_text match_pattern_tokens) fs"
    unfolding list_all_iff
  proof (intro ballI)
    fix f assume "f \<in> set fs"
    from child[OF this] have scan: "scans_as (match_pattern_steps f) (match_pattern_text f) (match_pattern_tokens f)"
      and start: "\<exists>c cs. match_pattern_text f = c # cs \<and> \<not> lx_space c"
      unfolding match_rendered_pattern_valid_def by blast+
    have piece: "lexes_piece (match_pattern_steps f) (match_pattern_text f) (match_pattern_tokens f)"
      unfolding lexes_piece_def by (intro allI impI; rule scans[OF scan]; blast)
    show "piece_valid match_pattern_steps match_pattern_text match_pattern_tokens f"
      unfolding piece_valid_def using piece start by blast
  qed
  show ?thesis unfolding printed_tuple_pattern_def match_rendered_pattern.select_convs
    by (rule scan_tuple_closed_piece[OF children])
qed

lemma printed_tuple_pattern_valid:
  assumes valid: "list_all (match_rendered_pattern_valid tab) fs" and fs: "fs \<noteq> []"
    and pieces: "list_all (\<lambda>t. t \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 t) (map match_pattern_tokens fs)"
  shows "match_rendered_pattern_valid tab (printed_tuple_pattern fs)"
proof -
  let ?f = "printed_tuple_pattern fs"
  have child: "match_rendered_pattern_valid tab f" if "f \<in> set fs" for f
    using valid that unfolding list_all_iff by blast
  have rendering: "map (pattern_text_in tab False) (map match_pattern_ast fs) = map match_pattern_text fs"
    unfolding map_map
    by (rule map_cong[OF refl]; use child in \<open>simp add: comp_def match_rendered_pattern_valid_def pattern_text_def\<close>)
  have show_text: "pattern_text tab (match_pattern_ast ?f) = match_pattern_text ?f"
    by (simp only: printed_tuple_pattern_def match_rendered_pattern.select_convs
          pattern_text_def pattern_text_in.simps rendering)
  have scan: "scans_as (match_pattern_steps ?f) (match_pattern_text ?f) (match_pattern_tokens ?f)"
    using scanned_tuple_pattern[OF valid] unfolding scans_as_def scans_closed_piece_def by blast
  have open_round: "\<exists>tail. tuple_text payload = CHR ''('' # tail" for payload
    by (cases payload; cases "tl payload"; simp add: parens_def enclosure_def)
  obtain after where shape: "tuple_text (map match_pattern_text fs) = CHR ''('' # after"
    using open_round[of "map match_pattern_text fs"] by blast
  have first: "\<exists>c cs. match_pattern_text ?f = c # cs \<and> \<not> lx_space c"
    unfolding printed_tuple_pattern_def match_rendered_pattern.select_convs shape
    by (intro exI[of _ "CHR ''(''"] exI[of _ after]; simp add: lx_space_def)
  have sizes: "list_all (\<lambda>f. match_pattern_steps f \<le> length (match_pattern_text f)) fs"
    using child unfolding list_all_iff match_rendered_pattern_valid_def by blast
  have cost: "match_pattern_steps ?f \<le> length (match_pattern_text ?f)"
  proof (cases "length fs = 1")
    case True
    then obtain f where fs: "fs = [f]" by (cases fs; auto)
    show ?thesis unfolding printed_tuple_pattern_def match_rendered_pattern.select_convs fs using sizes[unfolded fs]
      by (simp add: tuple_scan_steps_def parens_def enclosure_def)
  next
    case False
    have rendered: "tuple_text (map match_pattern_text fs) = parens (comma_join (map match_pattern_text fs))"
      using False by (cases fs; cases "tl fs"; simp)
    have budget: "comma_list_steps match_pattern_steps fs \<le> length (comma_join (map match_pattern_text fs))"
      by (rule comma_list_fuel[OF sizes])
    show ?thesis unfolding printed_tuple_pattern_def match_rendered_pattern.select_convs rendered tuple_scan_steps_def tuple_count_map length_map
      using budget False by (simp add: parens_def enclosure_def)
  qed
  show ?thesis unfolding match_rendered_pattern_valid_def
    using show_text scan first cost tuple_pattern_reader[OF valid fs pieces]
    by (simp only: printed_tuple_pattern_def match_rendered_pattern.select_convs
       ty_sym_def token_name_def list.set ty_starts.simps ty_same_atom.simps
       lexeme.distinct singletonD simp_thms; blast)
qed

private lemma other_pattern_reader_cannot_make_tuple:
  "other_pattern_reader tab k parse tokens \<noteq> Some (PTuple ps)"
proof -
  let ?p = "PTuple ps"
  have tail: "(generic_args k tab suffix \<bind> (\<lambda>(ts, tail).
             if ts = [] \<or> \<not> ty_starts (ty_sym ''::'') tail then None
             else map_option (PAssocUnit (source_path path) ts) (whole (take_name tab) (tl tail)))) \<noteq> Some ?p"
    for path suffix
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: if_splits prod.splits)
  show ?thesis unfolding other_pattern_reader_def
    by (auto simp: tail map_option_eq_Some Option.bind_eq_Some_conv comp_def Let_def
        split: prod.splits list.splits lexeme.splits delim.splits option.splits pat.splits)
qed


lemma nonempty_pattern_components:
  assumes parsed: "ty_map_options parse (ty_csv ts) = Some ps" and input: "ts \<noteq> []"
  shows "ps \<noteq> []"
proof -
  have same: "ty_same_atom t (ty_sym '','') \<Longrightarrow> t = ty_sym '',''" for t
    by (cases t; simp add: ty_sym_def)
  have joined: "join_tokens (ty_sym '','') (ty_parts (ty_sym '','') ts) \<noteq> []"
    using parts_rejoin_same_tokens[OF same, of ts] input by simp
  have chunks: "ty_csv ts \<noteq> []"
  proof (cases "ty_parts (ty_sym '','') ts")
    case Nil
    then show ?thesis using joined by simp
  next
    case (Cons hd tl)
    then show ?thesis using joined by (cases tl; simp add: ty_csv_def Let_def)
  qed
  then show ?thesis using parsed
    by (cases "ty_csv ts"; auto simp: map_option_eq_Some split: option.splits)
qed

lemma read_tuple_pattern_origin:
  assumes "read_pattern (Suc n) tab tokens = Some (PTuple ps)"
  shows "(\<exists>ts. tokens = [Group Round ts] \<and> read_pattern n tab ts = Some (PTuple ps)) \<or>
    (\<exists>ts. tokens = [Group Round ts] \<and> ty_map_options (read_pattern n tab) (ty_csv ts) = Some ps \<and> ts \<noteq> [])"
proof -
  have no_range: "read_integer_range_pattern ts \<noteq> Some (PTuple ps)" for ts
    unfolding read_integer_range_pattern_def Let_def
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits list.splits if_splits)
  show ?thesis using assms
    apply (subst (asm) read_pattern.simps(2))
    apply (fold other_pattern_reader_def)
    by (auto simp: other_pattern_reader_cannot_make_tuple no_range Let_def map_option_eq_Some comp_def
         ty_sym_def split: list.splits option.splits lexeme.splits lex_kind.splits delim.splits
         if_splits prod.splits del: read_pattern.simps)
qed

fun needs_binder_boundary where
  "needs_binder_boundary (PTuple _) = True"
| "needs_binder_boundary (PRef _ _) = True"
| "needs_binder_boundary (PAt _ _ _) = True"
| "needs_binder_boundary (PStruct _ _ _) = True"
| "needs_binder_boundary (PCtor _ _) = True"
| "needs_binder_boundary (PAssocUnit _ _ _) = True"
| "needs_binder_boundary (PLit _) = True"
| "needs_binder_boundary (PRange _ _ _) = True"
| "needs_binder_boundary _ = False"

definition certified_pattern_piece where
  "certified_pattern_piece tab f p =
    (match_rendered_pattern_valid tab f \<and> match_pattern_ast f = p \<and>
       printed_token_names_known tab (match_pattern_tokens f) \<and> comma_pattern_piece f \<and>
       (needs_binder_boundary p \<longrightarrow> binder_pattern_form f))"

private lemma tuple_child_names:
  assumes "list_all (printed_token_names_known tab) ts"
  shows "printed_token_names_known tab (tuple_argument_tokens ts)"
proof -
  have join: "printed_token_names_known tab (join_tokens (ty_sym '','') ts)" using assms
    by (induction ts; simp add: printed_token_names_known_def ty_sym_def list_all_append)
  show ?thesis using join
    unfolding tuple_argument_tokens_def printed_token_names_known_def
    by (simp add: list_all_append ty_sym_def)
qed

lemma comma_piece_from_tuple:
  "comma_pattern_piece (printed_tuple_pattern fs)"
  unfolding comma_pattern_piece_def binder_separators_clear_def printed_tuple_pattern_def match_rendered_pattern.select_convs
  by (auto simp: opaque_angle_chunk_def ty_sym_def)

lemma certify_source_tuple_members:
  assumes parsed: "ty_map_options (read_pattern n tab) (ty_csv ts) = Some ps"
    and source: "list_all (source_token_valid tab) ts"
    and nonempty: "ps \<noteq> []"
    and child: "\<And>tokens p. list_all (source_token_valid tab) tokens \<Longrightarrow>
       read_pattern n tab tokens = Some p \<Longrightarrow> \<exists>f. certified_pattern_piece tab f p"
  shows "\<exists>f. certified_pattern_piece tab f (PTuple ps)"
proof -
  let ?well_formed = "\<lambda>f. match_rendered_pattern_valid tab f \<and>
       printed_token_names_known tab (match_pattern_tokens f) \<and> comma_pattern_piece f"
  have forms: "\<exists>fs. list_all ?well_formed fs \<and> map match_pattern_ast fs = ps"
  proof (rule reader_list_images[OF parsed ty_csv_keeps_tokens[OF source]])
    fix tokens p
    assume tokens: "list_all (source_token_valid tab) tokens"
      and read: "read_pattern n tab tokens = Some p"
    show "\<exists>f. ?well_formed f \<and> match_pattern_ast f = p"
      using child[OF tokens read] unfolding certified_pattern_piece_def by blast
  qed
  obtain fs where fs: "list_all ?well_formed fs" "map match_pattern_ast fs = ps"
    using forms by blast
  have valid: "list_all (match_rendered_pattern_valid tab) fs"
    and names: "list_all (printed_token_names_known tab) (map match_pattern_tokens fs)"
    using fs(1) unfolding list_all_iff by simp_all
  have tuple: "fs \<noteq> []" using fs(2) nonempty by auto
  have pieces: "list_all (\<lambda>t. t \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 t) (map match_pattern_tokens fs)"
    using fs(1) unfolding list_all_iff comma_pattern_piece_def by simp
  have read: "match_rendered_pattern_valid tab (printed_tuple_pattern fs)"
    by (rule printed_tuple_pattern_valid[OF valid tuple pieces])
  have known: "printed_token_names_known tab (match_pattern_tokens (printed_tuple_pattern fs))"
    using tuple_child_names[OF names] by (simp add: printed_tuple_pattern_def printed_token_names_known_def)
  have start: "binder_front (tuple_text (map match_pattern_text fs))"
    by (cases fs; cases "tl fs"; simp add: binder_front_def parens_def enclosure_def)
  have colon: "binder_pattern_form (printed_tuple_pattern fs)"
    using start closed_scan_binder[OF scanned_tuple_pattern[OF valid]]
    by (simp add: binder_pattern_form_def printed_tuple_pattern_def opaque_angle_chunk_def ty_sym_def)
  have certificate: "certified_pattern_piece tab (printed_tuple_pattern fs) (PTuple ps)"
    unfolding certified_pattern_piece_def
    using read known fs(2) colon comma_piece_from_tuple[of fs] by (simp add: printed_tuple_pattern_def)
  from certificate show ?thesis by blast
qed
end

end
