theory Roundtrip_Constructor_Patterns
  imports Roundtrip_Path_Pattern_Reader
begin

context begin

private abbreviation constructor_args where
  "constructor_args fs \<equiv> join_tokens (ty_sym '','') (map match_pattern_tokens fs)"

definition printed_constructor_pattern :: "(string \<times> sym_id) list \<Rightarrow> match_rendered_pattern list option \<Rightarrow> match_rendered_pattern" where
  "printed_constructor_pattern ns fs =
     \<lparr>match_pattern_ast = PCtor (source_path (map snd ns)) (map_option (map match_pattern_ast) fs),
      match_pattern_text = text_join ''::'' (map fst ns) @
         (case fs of None \<Rightarrow> [] | Some children \<Rightarrow> parens (comma_join (map match_pattern_text children))),
      match_pattern_tokens = written_path_tokens ns @
         (case fs of None \<Rightarrow> [] | Some children \<Rightarrow> [Group Round (constructor_args children)]),
      match_pattern_steps = relative_path_steps ns +
         (case fs of None \<Rightarrow> 0 | Some children \<Rightarrow> 2 + comma_list_steps match_pattern_steps children)\<rparr>"

private lemma scan_constructor_arguments:
  assumes valid: "list_all (match_rendered_pattern_valid tab) fs"
  shows "scans_closed_piece (2 + comma_list_steps match_pattern_steps fs) (parens (comma_join (map match_pattern_text fs)))
          [Group Round (constructor_args fs)]"
proof -
  have pieces: "list_all (piece_valid match_pattern_steps match_pattern_text match_pattern_tokens) fs"
    unfolding list_all_iff
  proof (intro ballI)
    fix f assume "f \<in> set fs"
    then have "match_rendered_pattern_valid tab f" using valid by (simp add: list_all_iff)
    then have scan: "scans_as (match_pattern_steps f) (match_pattern_text f) (match_pattern_tokens f)"
      and start: "\<exists>c cs. match_pattern_text f = c # cs \<and> \<not> lx_space c"
      unfolding match_rendered_pattern_valid_def by blast+
    have piece: "lexes_piece (match_pattern_steps f) (match_pattern_text f) (match_pattern_tokens f)"
      unfolding lexes_piece_def by (intro allI impI; rule scans[OF scan]; blast)
    show "piece_valid match_pattern_steps match_pattern_text match_pattern_tokens f"
      unfolding piece_valid_def using piece start by blast
  qed
  show ?thesis unfolding scans_closed_piece_def
  proof (intro allI)
    fix n :: nat and c :: char and rest :: string and a :: "lexeme list"
      and st :: "(delim \<times> lexeme list) list"
    let ?body = "comma_join (map match_pattern_text fs)"
    let ?steps = "comma_list_steps match_pattern_steps fs"
    let ?tail = "c # rest"
    let ?frame = "(Round,a) # st"
    have inside: "lx_scan (?steps + Suc n) (?body @ CHR '')'' # ?tail) [] ?frame =
          lx_scan (Suc n) (CHR '')'' # ?tail) (rev (constructor_args fs)) ?frame"
      using scan_comma_list[OF pieces, of "Suc n" ?tail "[]" ?frame] by simp
    have fuel: "2 + ?steps + n = Suc (?steps + Suc n)" by simp
    show "lx_scan (2 + ?steps + n) (parens ?body @ ?tail) a st =
        lx_scan n ?tail (rev [Group Round (constructor_args fs)] @ a) st"
      unfolding parens_def enclosure_def fuel
      by (simp only: append_Nil2 append_Nil append_Cons append_assoc scan_open inside scan_close rev_rev_ident rev.simps)
  qed
qed

private lemma scan_constructor_application:
  assumes names: "list_all (\<lambda>x. printed_identifier (fst x)) ns"
    and fields: "list_all (match_rendered_pattern_valid tab) fs'"
  shows "scans_closed_piece (match_pattern_steps (printed_constructor_pattern ns (Some fs')))
      (match_pattern_text (printed_constructor_pattern ns (Some fs')))
      (match_pattern_tokens (printed_constructor_pattern ns (Some fs')))"
proof -
  let ?steps = "2 + comma_list_steps match_pattern_steps fs'"
  let ?body = "comma_join (map match_pattern_text fs')"
  let ?prefix = "text_join ''::'' (map fst ns)"
  let ?tokens = "written_path_tokens ns"
  have valid: "list_all (match_rendered_pattern_valid tab) fs'" using fields .
  have scan_args: "scans_closed_piece ?steps (parens ?body) [Group Round (constructor_args fs')]"
    by (rule scan_constructor_arguments[OF valid])
  show ?thesis unfolding printed_constructor_pattern_def match_rendered_pattern.select_convs
        option.case scans_closed_piece_def
  proof (intro allI)
    fix n :: nat and c :: char and rest :: string and a :: "lexeme list"
      and st :: "(delim \<times> lexeme list) list"
    have scan_path: "lx_scan (relative_path_steps ns + (?steps + n)) (?prefix @ parens ?body @ c # rest) a st =
         lx_scan (?steps + n) (parens ?body @ c # rest) (rev ?tokens @ a) st"
      using scan_relative_path[OF names, of "CHR ''(''" "?steps + n" "?body @ CHR '')'' # c # rest" a st]
      by (simp only: parens_def enclosure_def append_Cons append_Nil append_assoc simp_thms)
    show "lx_scan (relative_path_steps ns + ?steps + n) ((?prefix @ parens ?body) @ c # rest) a st =
        lx_scan n (c # rest) (rev (?tokens @ [Group Round (constructor_args fs')]) @ a) st"
      using trans[OF scan_path scans_closed_piece_at[OF scan_args, of n c rest "rev ?tokens @ a" st]]
      by (simp only: add.assoc append_assoc rev_append rev.simps append_Nil)
  qed
qed

private lemma scan_constructor_pattern:
  assumes names: "list_all (\<lambda>x. printed_identifier (fst x)) ns"
    and valid: "all_opt (list_all (match_rendered_pattern_valid tab)) fs"
  shows "scans_as (match_pattern_steps (printed_constructor_pattern ns fs))
      (match_pattern_text (printed_constructor_pattern ns fs)) (match_pattern_tokens (printed_constructor_pattern ns fs))"
proof (cases fs)
  case None
  have "scans_as (relative_path_steps ns) (text_join ''::'' (map fst ns)) (written_path_tokens ns)"
    unfolding scans_as_def by (intro allI impI; rule scan_relative_path[OF names]; blast)
  then show ?thesis unfolding None printed_constructor_pattern_def match_rendered_pattern.select_convs
    by simp
next
  case (Some fs')
  have fields: "list_all (match_rendered_pattern_valid tab) fs'" using valid by (simp add: Some all_opt_def)
  show ?thesis using scan_constructor_application[OF names fields] unfolding Some scans_as_def scans_closed_piece_def by blast
qed

private lemma read_constructor_arguments:
  assumes forms: "list_all (\<lambda>f. match_rendered_pattern_valid tab f \<and> comma_pattern_piece f) fs"
    and enough: "2 * weight (constructor_args fs) + 1 \<le> n"
  shows "ty_map_options (read_pattern n tab) (ty_csv (constructor_args fs)) = Some (map match_pattern_ast fs)"
proof -
  let ?chunks = "map match_pattern_tokens fs"
  have chunks: "list_all (\<lambda>t. t \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 t) ?chunks"
    using forms unfolding list_all_iff comma_pattern_piece_def by simp
  have csv: "ty_csv (constructor_args fs) = ?chunks" by (rule csv_of_angle_chunks[OF chunks])
  have read: "read_pattern n tab (match_pattern_tokens f) = Some (match_pattern_ast f)" if f: "f \<in> set fs" for f
  proof -
    have member: "match_pattern_tokens f \<in> set ?chunks" using f by simp
    have fuel: "2 * weight (match_pattern_tokens f) + 1 \<le> n"
      using weight_join_contains[OF member, of "ty_sym '',''"] enough by arith
    from forms f fuel show ?thesis unfolding list_all_iff match_rendered_pattern_valid_def by blast
  qed
  show ?thesis unfolding csv
    by (rule read_complete_list[where reader="read_pattern n tab" and encode=match_pattern_tokens and expected=match_pattern_ast];
        simp add: list_all_iff read)
qed

lemma printed_constructor_pattern_valid:
  assumes path: "plain_path_valid tab (PlainRelative ns)"
    and children: "all_opt (list_all (\<lambda>f. match_rendered_pattern_valid tab f \<and> comma_pattern_piece f)) fs"
    and unit: "fs = None \<Longrightarrow> 1 < length ns"
  shows "match_rendered_pattern_valid tab (printed_constructor_pattern ns fs)"
proof -
  let ?f = "printed_constructor_pattern ns fs"
  let ?ts = "match_pattern_tokens ?f"
  have ns: "ns \<noteq> []" and names: "written_path_names tab ns" and words: "list_all (\<lambda>x. printed_identifier (fst x)) ns"
    using path by simp_all
  have path_text: "path_text tab (map snd ns) = text_join ''::'' (map fst ns)"
    by (rule print_relative_written_path[OF names])
  have valid: "all_opt (list_all (match_rendered_pattern_valid tab)) fs"
    using children by (cases fs; auto simp: all_opt_def list_all_iff)
  have display: "pattern_text tab (match_pattern_ast ?f) = match_pattern_text ?f"
  proof (cases fs)
    case None
    show ?thesis by (simp add: None printed_constructor_pattern_def pattern_text_def path_text)
  next
    case (Some c)
    have child: "pattern_text_in tab False (match_pattern_ast f) = match_pattern_text f" if "f \<in> set c" for f
    proof -
      have "match_rendered_pattern_valid tab f" using valid that by (simp add: Some all_opt_def list_all_iff)
      then show ?thesis unfolding match_rendered_pattern_valid_def pattern_text_def by blast
    qed
    have render: "map (pattern_text_in tab False) (map match_pattern_ast c) = map match_pattern_text c"
      unfolding map_map by (rule map_cong[OF refl]; simp add: child)
    show ?thesis by (simp add: Some printed_constructor_pattern_def pattern_text_def path_text render[unfolded map_map])
  qed
  have scan: "scans_as (match_pattern_steps ?f) (match_pattern_text ?f) ?ts" by (rule scan_constructor_pattern[OF words valid])
  obtain h remain where list: "ns = h # remain" using ns by (cases ns; auto)
  have first: "printed_identifier (fst h)" using words unfolding list by simp
  obtain x xs where word: "fst h = x # xs" and nonspace: "\<not> lx_space x"
    using first by (cases "fst h"; auto simp: printed_identifier_def simple_identifier_def lx_space_def lx_name_start_def)
  have start: "\<exists>c cs. match_pattern_text ?f = c # cs \<and> \<not> lx_space c"
    using nonspace unfolding printed_constructor_pattern_def match_rendered_pattern.select_convs list
    by (cases remain; simp add: word)
  have width: "match_pattern_steps ?f \<le> length (match_pattern_text ?f)"
  proof (cases fs)
    case None
    show ?thesis using relative_path_fuel[OF words] by (simp add: None printed_constructor_pattern_def)
  next
    case (Some c)
    have certificates: "list_all (match_rendered_pattern_valid tab) c" using valid by (simp add: Some all_opt_def)
    have counts: "list_all (\<lambda>f. match_pattern_steps f \<le> length (match_pattern_text f)) c"
      using certificates unfolding list_all_iff match_rendered_pattern_valid_def by blast
    have steps: "comma_list_steps match_pattern_steps c \<le> length (comma_join (map match_pattern_text c))"
      by (rule comma_list_fuel[OF counts])
    show ?thesis using relative_path_fuel[OF words] steps
      by (simp add: Some printed_constructor_pattern_def parens_def enclosure_def; arith)
  qed
  have no_bar: "\<not> ty_starts (ty_sym ''|'') ?ts" using list
    by (cases fs; simp add: printed_constructor_pattern_def ty_sym_def)
  have name: "fst entry \<noteq> ''if''" if "entry \<in> set ns" for entry
  proof -
    have "case entry of (s,i) \<Rightarrow> ty_ident s \<and> symbol tab s = Some i"
      using names that unfolding written_path_names_def list_all_iff by blast
    then show ?thesis by (cases entry; auto simp: ty_ident_def)
  qed
  have path_has_no_guard: "token_name ''if'' \<notin> set (written_path_tokens path)"
    if "list_all (\<lambda>entry. fst entry \<noteq> ''if'') path" for path
    using that by (induction path; auto simp: ty_sym_def token_name_def)
  have no_guard: "token_name ''if'' \<notin> set (written_path_tokens ns)"
    by (rule path_has_no_guard; simp add: list_all_iff name)
  have no_arrow: "ty_sym ''=>'' \<notin> set (written_path_tokens ns)"
    by (rule written_path_has_no_marker; simp)
  have safe: "token_name ''if'' \<notin> set ?ts" "ty_sym ''=>'' \<notin> set ?ts"
    using no_guard no_arrow by (cases fs; simp_all add: printed_constructor_pattern_def token_name_def ty_sym_def)+
  have read: "read_pattern n tab ?ts = Some (match_pattern_ast ?f)"
    if enough: "2 * weight ?ts + 1 \<le> n" for n
  proof -
    obtain k where n: "n = Suc k" using enough by (cases n; auto)
    show ?thesis
    proof (cases fs)
      case None
      show ?thesis unfolding n None printed_constructor_pattern_def match_rendered_pattern.select_convs option.case append_Nil2 option.map
        by (rule read_canonical_unit_constructor_pattern[OF names unit[OF None]])
    next
      case (Some c)
      have terms: "list_all (\<lambda>f. match_rendered_pattern_valid tab f \<and> comma_pattern_piece f) c"
        using children unfolding Some all_opt_def by simp
      have size: "2 * weight (constructor_args c) + 1 \<le> k"
        using enough unfolding n Some printed_constructor_pattern_def match_rendered_pattern.select_convs option.case
        by (simp only: weight_append; simp add: group_token_count weight_def; arith)
      show ?thesis unfolding n Some printed_constructor_pattern_def match_rendered_pattern.select_convs option.case option.map
        by (rule read_canonical_tuple_constructor_pattern[OF names ns read_constructor_arguments[OF terms size]])
    qed
  qed
  show ?thesis using display scan start width no_bar safe read unfolding match_rendered_pattern_valid_def by blast
qed

private lemma constructor_pattern_piece:
  assumes ns: "ns \<noteq> []"
  shows "comma_pattern_piece (printed_constructor_pattern ns fs)"
proof -
  let ?suffix = "case fs of None \<Rightarrow> [] | Some children \<Rightarrow> [Group Round (constructor_args children)]"
  have path: "flat_chunk (ty_sym '','') (written_path_tokens ns)"
    by (induction ns; simp_all add: flat_chunk_def ty_sym_def)
  have path_bar: "ty_sym ''|'' \<notin> set (written_path_tokens ns)"
    by (rule written_path_has_no_marker; simp)
  have tail: "flat_chunk (ty_sym '','') ?suffix" "ty_sym ''|'' \<notin> set ?suffix"
    by (cases fs; simp_all add: flat_chunk_def ty_sym_def)+
  have flat: "flat_chunk (ty_sym '','') (written_path_tokens ns @ ?suffix)"
    using path tail(1) unfolding flat_chunk_def by (simp add: list_all_append)
  have nonempty: "written_path_tokens ns @ ?suffix \<noteq> []" using ns by (cases ns; simp)
  have clear: "binder_separators_clear (written_path_tokens ns @ ?suffix)"
    using written_path_has_no_marker[of "'';''" ns] written_path_has_no_marker[of "''=''" ns]
      written_path_has_no_marker[of "'':''" ns] written_path_has_no_marker[of "''=>''" ns]
    by (cases fs; simp add: binder_separators_clear_def ty_sym_def)
  show ?thesis using nonempty flat_chunk_angle_opaque[OF flat] path_bar tail(2) clear
    unfolding comma_pattern_piece_def printed_constructor_pattern_def match_rendered_pattern.select_convs by simp
qed

private lemma constructor_pattern_names:
  assumes path: "plain_path_valid tab (PlainRelative ns)"
    and children: "all_opt (list_all (\<lambda>f. printed_token_names_known tab (match_pattern_tokens f))) fs"
  shows "printed_token_names_known tab (match_pattern_tokens (printed_constructor_pattern ns fs))"
proof -
  have names: "printed_token_names_known tab (written_path_tokens ns)"
    using plain_path_tokens_known[OF path] by simp
  have joined: "list_all (printed_token_names_known tab) ts \<Longrightarrow>
      printed_token_names_known tab (join_tokens (ty_sym '','') ts)" for ts
    by (induction ts; simp add: printed_token_names_known_def list_all_append ty_sym_def)
  show ?thesis
  proof (cases fs)
    case None
    then show ?thesis using names by (simp add: printed_constructor_pattern_def)
  next
    case (Some fs')
    have ns: "list_all (printed_token_names_known tab) (map match_pattern_tokens fs')"
      using children unfolding Some all_opt_def by (simp add: list_all_iff)
    have args: "printed_token_names_known tab (constructor_args fs')" by (rule joined[OF ns])
    show ?thesis using names args unfolding Some printed_constructor_pattern_def match_rendered_pattern.select_convs
      by (simp add: printed_token_names_known_def list_all_append)
  qed
qed

lemma certify_source_constructor_pattern:
  assumes read: "read_pattern (Suc n) tab tokens = Some (PCtor p args)"
    and source: "list_all (source_token_valid tab) tokens"
    and grouped: "\<And>inside. read_pattern n tab inside = Some (PCtor p args) \<Longrightarrow>
         list_all (source_token_valid tab) inside \<Longrightarrow> \<exists>f. certified_pattern_piece tab f (PCtor p args)"
    and child: "\<And>input pat. read_pattern n tab input = Some pat \<Longrightarrow>
         list_all (source_token_valid tab) input \<Longrightarrow>
         \<exists>f. certified_pattern_piece tab f pat"
  shows "\<exists>f. certified_pattern_piece tab f (PCtor p args)"
proof (rule read_constructor_pattern_input[OF read])
  fix inside
  assume tokens: "tokens = [Group Round inside]"
    and inner: "read_pattern n tab inside = Some (PCtor p args)"
  have src: "list_all (source_token_valid tab) inside" using source unfolding tokens
    by (simp add: source_token_valid_def list_all_iff)
  show ?thesis by (rule grouped[OF inner src])
next
  fix ids suffix
  assume direct: "\<exists>s ts. tokens = Atom NameTok s # ts \<and> ts \<noteq> []"
    "p = source_path ids" "read_path tab tokens = Some (ids,suffix)"
    "case args of None \<Rightarrow> suffix = []
      | Some ps \<Rightarrow> (\<exists>inside. suffix = [Group Round inside] \<and>
           ty_map_options (read_pattern n tab) (ty_csv inside) = Some ps)"
  obtain name more where tokens: "tokens = Atom NameTok name # more" and multiple: "more \<noteq> []"
    using direct(1) by blast
  obtain path where path: "plain_path_valid tab path" "plain_type_ids path = ids"
    "tokens = plain_type_tokens path @ suffix"
    using read_path_image[OF direct(3) source] by blast
  obtain ns where relative: "path = PlainRelative ns" using tokens path(3)
    by (cases path; auto simp: ty_sym_def)
  have ns: "ns \<noteq> []" and valid: "plain_path_valid tab (PlainRelative ns)" using path(1) unfolding relative by simp_all
  have input: "tokens = written_path_tokens ns @ suffix" using path(3) by (simp add: relative)
  have ast: "p = source_path (map snd ns)" using direct(2) path(2) by (simp add: relative)
  show ?thesis
  proof (cases args)
    case None
    have suffix: "suffix = []" using direct(4) unfolding None by simp
    have count: "1 < length ns" using tokens multiple input ns unfolding suffix
      by (cases ns; cases "tl ns"; auto)
    let ?form = "printed_constructor_pattern ns None"
    have none: "all_opt (list_all (\<lambda>f. match_rendered_pattern_valid tab f \<and> comma_pattern_piece f)) None"
      by (simp add: all_opt_def)
    have v: "match_rendered_pattern_valid tab ?form"
      by (rule printed_constructor_pattern_valid[OF valid none]; rule count)
    have known: "printed_token_names_known tab (match_pattern_tokens ?form)"
      by (rule constructor_pattern_names[OF valid]; simp add: all_opt_def)
    have names: "list_all (\<lambda>n. printed_identifier (fst n)) ns" using valid by simp
    have front: "binder_front (text_join ''::'' (map fst ns))"
      using binder_path_front[OF ns names, of "[]"] by simp
    have colon: "opaque_angle_chunk (ty_sym '':'') 0 (written_path_tokens ns)"
      by (rule flat_chunk_angle_opaque; induction ns; simp add: flat_chunk_def ty_sym_def)
    have scan: "scans_at_binder_separator (relative_path_steps ns) (text_join ''::'' (map fst ns)) (written_path_tokens ns)"
      unfolding scans_at_binder_separator_def
      by (intro allI impI; rule scan_relative_type_path[OF names]; auto simp: type_prefix_separator_def)
    have boundary: "binder_pattern_form ?form" using front colon scan
      by (simp add: binder_pattern_form_def printed_constructor_pattern_def)
    show ?thesis unfolding None ast certified_pattern_piece_def
      using boundary v known constructor_pattern_piece[OF ns, of None]
      by (intro exI[of _ ?form]; simp add: printed_constructor_pattern_def)
  next
    case (Some ps)
    obtain inside where suffix: "suffix = [Group Round inside]"
      and parsed: "ty_map_options (read_pattern n tab) (ty_csv inside) = Some ps"
      using direct(4) unfolding Some by auto
    have src: "list_all (source_token_valid tab) inside"
      using source unfolding input suffix by (simp add: list_all_append source_token_valid_def list_all_iff)
    let ?good = "\<lambda>f. match_rendered_pattern_valid tab f \<and> printed_token_names_known tab (match_pattern_tokens f) \<and> comma_pattern_piece f"
    have "\<exists>fs. list_all ?good fs \<and> map match_pattern_ast fs = ps"
    proof (rule reader_list_images[OF parsed ty_csv_keeps_tokens[OF src]])
      fix chunk q
      assume chunk: "list_all (source_token_valid tab) chunk"
        and read: "read_pattern n tab chunk = Some q"
      show "\<exists>f. ?good f \<and> match_pattern_ast f = q"
        using child[OF read chunk] unfolding certified_pattern_piece_def by blast
    qed
    then obtain fs where fs: "list_all ?good fs" "map match_pattern_ast fs = ps" by blast
    let ?form = "printed_constructor_pattern ns (Some fs)"
    have forms: "all_opt (list_all (\<lambda>f. match_rendered_pattern_valid tab f \<and> comma_pattern_piece f)) (Some fs)"
      and names: "all_opt (list_all (\<lambda>f. printed_token_names_known tab (match_pattern_tokens f))) (Some fs)"
      using fs(1) unfolding all_opt_def list_all_iff by auto
    have v: "match_rendered_pattern_valid tab ?form"
      by (rule printed_constructor_pattern_valid[OF valid forms]; simp)
    have known: "printed_token_names_known tab (match_pattern_tokens ?form)"
      by (rule constructor_pattern_names[OF valid names])
    have lex_names: "list_all (\<lambda>n. printed_identifier (fst n)) ns" using valid by simp
    have valid_fs: "list_all (match_rendered_pattern_valid tab) fs" using fs(1) by (simp add: list_all_iff)
    have safe: "flat_chunk (ty_sym '':'') (written_path_tokens ns)"
      by (induction ns; simp add: flat_chunk_def ty_sym_def)
    have flat: "flat_chunk (ty_sym '':'') (match_pattern_tokens ?form)"
      using safe by (simp add: flat_chunk_def printed_constructor_pattern_def list_all_append ty_sym_def)
    have front: "binder_front (match_pattern_text ?form)"
      unfolding printed_constructor_pattern_def match_rendered_pattern.select_convs by (rule binder_path_front[OF ns lex_names])
    have closed: "binder_pattern_form ?form" unfolding binder_pattern_form_def
      by (intro conjI front flat_chunk_angle_opaque[OF flat] closed_scan_binder[OF scan_constructor_application[OF lex_names valid_fs]])
    show ?thesis unfolding Some ast certified_pattern_piece_def
      using v known closed fs(2) constructor_pattern_piece[OF ns, of "Some fs"]
      by (intro exI[of _ ?form]; simp add: printed_constructor_pattern_def)
  qed
qed

end

end
