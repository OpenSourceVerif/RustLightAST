theory Roundtrip_Associated_Patterns
  imports Roundtrip_Type_Arguments Roundtrip_Record_Patterns
begin

context begin

private lemma other_associated_pattern_origin:
  assumes read: "other_pattern_reader tab n (read_pattern n tab) tokens = Some (PAssocUnit p args i)"
  obtains ids suffix following where
    "p = source_path ids" "read_path tab tokens = Some (ids,suffix)"
    "generic_args n tab suffix = Some (args,following)" "args \<noteq> []"
    "ty_starts (ty_sym ''::'') following" "whole (take_name tab) (tl following) = Some i"
proof -
  obtain left after where split: "split_plain (ty_sym ''@'') tokens = (left,after)"
    by (cases "split_plain (ty_sym ''@'') tokens")
  have tail: "after = []"
  proof (cases after)
    case (Cons marker rhs)
    obtain lhs_pat rhs_pat where
      pat: "(case lhs_pat of PRawIdent i \<Rightarrow> Some (PAt Shared (Raw i) rhs_pat)
        | PVar m x \<Rightarrow> Some (PAt m x rhs_pat) | _ \<Rightarrow> None) = Some (PAssocUnit p args i)"
      using read unfolding other_pattern_reader_def split Cons by (auto simp: Option.bind_eq_Some_conv)
    from pat show ?thesis by (cases lhs_pat; simp)
  qed simp
  obtain ids suffix where path: "read_path tab tokens = Some (ids,suffix)"
    using read unfolding other_pattern_reader_def split tail by (cases "read_path tab tokens"; auto)
  let ?assoc = "generic_args n tab suffix \<bind> (\<lambda>(ts, rem).
       if ts = [] \<or> \<not> ty_starts (ty_sym ''::'') rem then None
       else map_option (PAssocUnit (source_path ids) ts) (whole (take_name tab) (tl rem)))"
  have direct: "?assoc = Some (PAssocUnit p args i)"
    using read[unfolded other_pattern_reader_def split tail, simplified path]
    by (cases suffix; auto simp: Let_def map_option_eq_Some comp_def split: lexeme.splits delim.splits list.splits)
  obtain following where p: "p = source_path ids"
    and generic: "generic_args n tab suffix = Some (args,following)" "args \<noteq> []"
    "ty_starts (ty_sym ''::'') following" "whole (take_name tab) (tl following) = Some i"
    using direct by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: if_splits prod.splits)
  show thesis by (rule that[OF p path generic])
qed

lemma source_associated_pattern_input:
  assumes read: "read_pattern (Suc n) tab tokens = Some (PAssocUnit p args i)"
  obtains (grouped) inside where "tokens = [Group Round inside]"
       "read_pattern n tab inside = Some (PAssocUnit p args i)"
    | (direct) ids suffix following where "\<forall>s tail. tokens \<noteq> Atom PunctTok s # tail"
       "p = source_path ids" "read_path tab tokens = Some (ids,suffix)"
       "generic_args n tab suffix = Some (args,following)" "args \<noteq> []"
       "ty_starts (ty_sym ''::'') following" "whole (take_name tab) (tl following) = Some i"
proof -
  have no_range: "read_integer_range_pattern ts \<noteq> Some (PAssocUnit p args i)" for ts
    unfolding read_integer_range_pattern_def Let_def
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits list.splits if_splits)
  have no_literal: "map_option PLit (read_lit t) \<noteq> Some (PAssocUnit p args i)" for t
    by (cases "read_lit t"; simp)
  from read have decoded: "(\<exists>inside. tokens = [Group Round inside] \<and> read_pattern n tab inside = Some (PAssocUnit p args i))
      \<or> (other_pattern_reader tab n (read_pattern n tab) tokens = Some (PAssocUnit p args i) \<and>
          (\<forall>s tail. tokens \<noteq> Atom PunctTok s # tail))"
    apply (subst (asm) read_pattern.simps(2))
    apply (fold other_pattern_reader_def)
    by (auto simp: no_range no_literal Let_def map_option_eq_Some comp_def ty_sym_def
         split: list.splits option.splits lexeme.splits lex_kind.splits delim.splits if_splits prod.splits
         del: read_pattern.simps)
  then show thesis
  proof (elim disjE)
    assume "\<exists>inside. tokens = [Group Round inside] \<and> read_pattern n tab inside = Some (PAssocUnit p args i)"
    then obtain inside where tokens: "tokens = [Group Round inside]"
      and inner: "read_pattern n tab inside = Some (PAssocUnit p args i)" by blast
    show thesis by (rule grouped[OF tokens inner])
  next
    assume parts: "other_pattern_reader tab n (read_pattern n tab) tokens = Some (PAssocUnit p args i) \<and>
       (\<forall>s tail. tokens \<noteq> Atom PunctTok s # tail)"
    have other: "other_pattern_reader tab n (read_pattern n tab) tokens = Some (PAssocUnit p args i)"
      and prefix: "\<forall>s tail. tokens \<noteq> Atom PunctTok s # tail" using parts by blast+
    from other_associated_pattern_origin[OF other] obtain ids suffix following where ast: "p = source_path ids"
      and path: "read_path tab tokens = Some (ids,suffix)"
      and generic: "generic_args n tab suffix = Some (args,following)" "args \<noteq> []"
      "ty_starts (ty_sym ''::'') following" "whole (take_name tab) (tl following) = Some i" .
    show thesis by (rule direct[OF prefix ast path generic])
  qed
qed

abbreviation associated_pattern_tokens where
  "associated_pattern_tokens ns fs name \<equiv> written_path_tokens ns @
      complete_type_prefix_tokens (path_type_arguments fs) @ [ty_sym ''::'',Atom NameTok name]"

lemma associated_pattern_prefix_shape:
  "\<exists>tail. complete_type_prefix_tokens (path_type_arguments fs) = ty_sym ''::'' # ty_sym ''<'' # tail"
  by (simp add: complete_type_prefix_tokens_def turbofish_prefix_def Let_def)

lemma associated_pattern_tokens_no_marker:
  assumes "fs \<noteq> []" "sep \<notin> {''::'', ''<'', ''>'', ''>>'', '','', ''!'', ''->'', ''&'', ''&&''}"
  shows "ty_sym sep \<notin> set (associated_pattern_tokens ns fs name)"
  using written_path_has_no_marker[of sep ns] turbofish_path_tree_no_marker[OF assms] assms(2)
  by (simp add: ty_sym_def)

private lemma split_associated_pattern_is_single:
  assumes "ty_sym ''|'' \<notin> set ts" "ts \<noteq> []"
  shows "split_delimited (ty_sym ''|'') ts = [ts]"
  using assms
proof (induction ts)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  have "ty_same_atom (ty_sym ''|'') t = False" using Cons.prems by (cases t; simp add: ty_sym_def)
  with Cons show ?case by (cases ts; simp add: Let_def)
qed

lemma read_printed_associated_pattern:
  assumes path: "written_path_names tab ns" and ns: "ns \<noteq> []"
    and args: "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
    and name: "decl_name name" "symbol tab name = Some i"
    and budget: "2 * weight (associated_pattern_tokens ns fs name) + 1 \<le> n"
  shows "read_pattern n tab (associated_pattern_tokens ns fs name) =
    Some (PAssocUnit (source_path (map snd ns)) (map (type_path_tree_ast tab) fs) i)"
proof -
  let ?ts = "associated_pattern_tokens ns fs name"
  let ?suffix = "complete_type_prefix_tokens (path_type_arguments fs) @ [ty_sym ''::'',Atom NameTok name]"
  let ?tail = "[ty_sym ''::'',Atom NameTok name]"
  have no_marker: "ty_sym sep \<notin> set ?ts" if "sep \<notin> {''::'', ''<'', ''>'', ''>>'', '','', ''!'', ''->'', ''&'', ''&&''}" for sep
    by (rule associated_pattern_tokens_no_marker[OF args(2) that])
  obtain h rs where shape: "ns = h # rs" using ns by (cases ns; auto)
  from associated_pattern_prefix_shape[of fs] obtain more where marker:
     "complete_type_prefix_tokens (path_type_arguments fs) = ty_sym ''::'' # ty_sym ''<'' # more" by blast
  have suffix: "?suffix = ty_sym ''::'' # ty_sym ''<'' # more @ ?tail" unfolding marker by simp
  have left: "\<exists>s a b ts. ?ts = Atom NameTok s # a # b # ts"
    unfolding shape suffix by (cases rs; auto)
  have path_end: "path_end ?suffix" unfolding suffix by (simp add: ty_sym_def)
  have path: "read_path tab ?ts = Some (map snd ns,?suffix)"
    by (rule read_relative_written_path[OF path ns path_end])
  have no_bar: "split_delimited (ty_sym ''|'') ?ts = [?ts]"
    by (rule split_associated_pattern_is_single[OF no_marker]; simp add: shape)
  have absent: "ty_sym ''..'' \<notin> set ?ts" "ty_sym ''..='' \<notin> set ?ts"
    "ty_sym ''@'' \<notin> set ?ts" by (rule no_marker; simp)+
  have no_range: "read_integer_range_pattern ?ts = None"
    unfolding read_integer_range_pattern_def Let_def
    by (simp add: split_plain_without_marker[OF absent(1)] split_plain_without_marker[OF absent(2)])
  obtain k where n: "n = Suc k" using budget by (cases n; auto)
  have bounds: "list_all (\<lambda>f. type_path_tree_depth f \<le> k) fs"
    unfolding list_all_iff
  proof (intro ballI)
    fix f
    assume f: "f \<in> set fs"
    have valid: "type_path_tree_valid tab f" using args(1) f by (simp add: list_all_iff)
    show "type_path_tree_depth f \<le> k"
      using turbofish_argument_depth[OF f valid] budget unfolding n by (simp; arith)
  qed
  have read_args: "generic_args k tab ?suffix = Some (map (type_path_tree_ast tab) fs,?tail)"
    by (rule read_printed_turbofish[OF args(1) bounds])
  have result: "(generic_args k tab ?suffix \<bind> (\<lambda>(ts,tail).
       if ts = [] \<or> \<not> ty_starts (ty_sym ''::'') tail then None
       else map_option (PAssocUnit (source_path (map snd ns)) ts) (whole (take_name tab) (tl tail)))) =
    Some (PAssocUnit (source_path (map snd ns)) (map (type_path_tree_ast tab) fs) i)"
    unfolding read_args using args(2) name by (simp add: whole_def ty_sym_def)
  have reduced: "other_pattern_reader tab k (read_pattern k tab) ?ts =
     (generic_args k tab ?suffix \<bind> (\<lambda>(ts,tail).
       if ts = [] \<or> \<not> ty_starts (ty_sym ''::'') tail then None
       else map_option (PAssocUnit (source_path (map snd ns)) ts) (whole (take_name tab) (tl tail))))"
    unfolding other_pattern_reader_def
    apply (simp only: split_plain_without_marker[OF absent(3)] prod.case list.case path option.case)
    by (simp only: marker ty_sym_def append_Cons list.case prod.case lexeme.case)
  have other: "other_pattern_reader tab k (read_pattern k tab) ?ts =
    Some (PAssocUnit (source_path (map snd ns)) (map (type_path_tree_ast tab) fs) i)"
    unfolding reduced by (rule result)
  show ?thesis unfolding n using left other
    apply (subst read_pattern.simps(2))
    apply (fold other_pattern_reader_def)
    apply (simp only: Let_def no_bar no_range list.size numeral_1_eq_Suc_0 not_less_eq_eq less_irrefl add_0_right option.case if_False)
    by (auto del: read_pattern.simps split: lexeme.splits lex_kind.splits)
qed

definition printed_associated_pattern where
  "printed_associated_pattern tab ns fs name i =
    \<lparr>match_pattern_ast = PAssocUnit (source_path (map snd ns)) (map (type_path_tree_ast tab) fs) i,
     match_pattern_text = text_join ''::'' (map fst ns) @ complete_type_prefix_text (path_type_arguments fs) @ ''::'' @ name,
     match_pattern_tokens = associated_pattern_tokens ns fs name,
     match_pattern_steps = relative_path_steps ns + complete_type_prefix_steps (path_type_arguments fs) + 2\<rparr>"

private lemma scan_associated_pattern_separator:
  "lx_scan (Suc n) (''::'' @ rest) a st = lx_scan n rest (ty_sym ''::'' # a) st"
  by (cases rest; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_name_start_def lx_digit_def
      lx_punctuation_def lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

private lemma scan_associated_pattern:
  assumes path: "list_all (\<lambda>x. printed_identifier (fst x)) ns"
    and args: "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
    and name: "printed_identifier name"
    and boundary: "type_prefix_separator c"
  shows "lx_scan (match_pattern_steps (printed_associated_pattern tab ns fs name i) + n)
      (match_pattern_text (printed_associated_pattern tab ns fs name i) @ c # rest) a st =
      lx_scan n (c # rest) (rev (match_pattern_tokens (printed_associated_pattern tab ns fs name i)) @ a) st"
  unfolding printed_associated_pattern_def match_rendered_pattern.select_convs
proof -
  let ?args = "path_type_arguments fs"
  let ?body = "complete_type_prefix_text ?args"
  let ?body_tokens = "complete_type_prefix_tokens ?args"
  let ?head = "text_join ''::'' (map fst ns)"
  let ?acc = "rev (written_path_tokens ns) @ a"
  let ?suffix = "name @ c # rest"
  let ?k = "complete_type_prefix_steps ?args + Suc (Suc n)"
  have lex: "list_all type_prefix_lexes (map type_path_tree_prefix fs)"
    "list_all type_prefix_has_start (map type_path_tree_prefix fs)" using args(1) type_path_tree_lexes
    by (auto simp: list_all_iff)
  have tube: "type_prefix_lexes ?args"
    by (rule turbofish_prefix_lexes[OF lex]; simp add: args(2))
  have colon: "type_prefix_separator (CHR '':'')" "CHR '':'' \<noteq> CHR ''>''"
    by (simp_all add: type_prefix_separator_def)
  have first: "lx_scan (relative_path_steps ns + ?k) (?head @ ?body @ ''::'' @ ?suffix) a st =
     lx_scan ?k (?body @ ''::'' @ ?suffix) ?acc st"
    using scan_relative_path[OF path, of "CHR '':''" ?k "CHR '':'' # CHR ''<'' # type_prefix_text (join_type_prefixes (map type_path_tree_prefix fs)) @
        replicate (type_closing_count ?args) (CHR ''>'') @ ''::'' @ ?suffix" a st]
    by (simp only: complete_type_prefix_text_def turbofish_prefix_def Let_def printed_type_prefix.select_convs append_Cons append_Nil
          append_assoc simp_thms)
  have second: "lx_scan ?k (?body @ ''::'' @ ?suffix) ?acc st =
       lx_scan (Suc (Suc n)) (''::'' @ ?suffix) (rev ?body_tokens @ ?acc) st"
    using scan_complete_type_prefix[OF tube colon, of "Suc (Suc n)" "CHR '':'' # ?suffix" ?acc st]
    by (simp only: append_Cons append_Nil)
  have name: "lx_scan (Suc (Suc n)) (''::'' @ ?suffix) (rev ?body_tokens @ ?acc) st =
      lx_scan n (c # rest) (Atom NameTok name # ty_sym ''::'' # rev ?body_tokens @ ?acc) st"
    using scan_identifier_at_type_separator[OF name boundary, of n rest "ty_sym ''::'' # rev ?body_tokens @ ?acc" st]
    by (simp only: scan_associated_pattern_separator)
  have cost: "relative_path_steps ns + complete_type_prefix_steps ?args + 2 + n = relative_path_steps ns + ?k"
    by simp
  show "lx_scan (relative_path_steps ns + complete_type_prefix_steps ?args + 2 + n)
      ((?head @ ?body @ ''::'' @ name) @ c # rest) a st =
      lx_scan n (c # rest) (rev (associated_pattern_tokens ns fs name) @ a) st"
    using trans[OF first trans[OF second name]]
    by (simp only: cost append_assoc append_Cons append_Nil rev.simps rev_append)
qed

lemma printed_associated_pattern_valid:
  assumes path: "plain_path_valid tab (PlainRelative ns)"
    and args: "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
    and name: "printed_identifier name" "decl_name name" "symbol tab name = Some i"
  shows "match_rendered_pattern_valid tab (printed_associated_pattern tab ns fs name i)"
proof -
  let ?f = "printed_associated_pattern tab ns fs name i"
  let ?ts = "match_pattern_tokens ?f"
  have ns: "ns \<noteq> []" and path_names: "written_path_names tab ns"
    and path_words: "list_all (\<lambda>x. printed_identifier (fst x)) ns" using path by simp_all
  have path_text: "path_text tab (map snd ns) = text_join ''::'' (map fst ns)"
    by (rule print_relative_written_path[OF path_names])
  have render: "map (type_text tab \<circ> type_path_tree_ast tab) fs =
      map (complete_type_prefix_text \<circ> type_path_tree_prefix) fs"
    by (rule map_cong[OF refl]; use args(1) print_type_path_tree in \<open>auto simp: list_all_iff\<close>)
  have display: "pattern_text tab (match_pattern_ast ?f) = match_pattern_text ?f"
    by (simp add: printed_associated_pattern_def pattern_text_def assoc_path_text_def turbofish_def args(2)
        path_text print_turbofish_prefix[OF _] render printed_name[OF name(3)])
  have scanned: "scans_as (match_pattern_steps ?f) (match_pattern_text ?f) ?ts"
    unfolding scans_as_def
    by (intro allI impI; rule scan_associated_pattern[OF path_words args name(1)]; auto simp: type_prefix_separator_def)
  obtain h ts where head: "ns = h # ts" using ns by (cases ns; auto)
  have "printed_identifier (fst h)" using path_words unfolding head by simp
  then obtain c cs where word: "fst h = c # cs" "\<not> lx_space c"
    by (cases "fst h"; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)
  have start: "\<exists>c cs. match_pattern_text ?f = c # cs \<and> \<not> lx_space c"
    unfolding printed_associated_pattern_def match_rendered_pattern.select_convs head
    using word by (cases ts; simp)
  have name_width: "1 \<le> length name"
    using name(1) by (cases name; simp add: printed_identifier_def simple_identifier_def)
  have width: "match_pattern_steps ?f \<le> length (match_pattern_text ?f)"
    using relative_path_fuel[OF path_words] turbofish_path_tree_width[OF args(1)] name_width
    unfolding printed_associated_pattern_def match_rendered_pattern.select_convs
    by (simp; arith)
  have no_bar: "\<not> ty_starts (ty_sym ''|'') ?ts"
    by (simp add: printed_associated_pattern_def head ty_sym_def)
  have no_if: "name \<noteq> ''if''" using name(2) by (auto simp: decl_name_def ty_ident_def)
  have guard: "token_name ''if'' \<notin> set ?ts"
    using written_path_no_if[OF path_names] turbofish_path_tree_no_if[OF args(1)] no_if
    by (simp add: printed_associated_pattern_def ty_sym_def token_name_def)
  have arrow: "ty_sym ''=>'' \<notin> set ?ts"
    unfolding printed_associated_pattern_def match_rendered_pattern.select_convs
    by (rule associated_pattern_tokens_no_marker[OF args(2)]; simp)
  have read: "read_pattern n tab ?ts = Some (match_pattern_ast ?f)" if "2 * weight ?ts + 1 \<le> n" for n
    using read_printed_associated_pattern[OF path_names ns args name(2,3), of n] that
    by (simp add: printed_associated_pattern_def)
  show ?thesis using display scanned start width no_bar guard arrow read
    unfolding match_rendered_pattern_valid_def by blast
qed

private lemma associated_pattern_piece:
  assumes ns: "ns \<noteq> []" and fs: "fs \<noteq> []"
  shows "comma_pattern_piece (printed_associated_pattern tab ns fs name i)"
proof -
  let ?path = "written_path_tokens ns"
  let ?args = "complete_type_prefix_tokens (path_type_arguments fs)"
  let ?after = "[ty_sym ''::'',Atom NameTok name]"
  have path: "flat_chunk (ty_sym '','') ?path" by (induction ns; simp add: flat_chunk_def ty_sym_def)
  have after: "flat_chunk (ty_sym '','') ?after" by (simp add: flat_chunk_def ty_sym_def)
  have args: "opaque_angle_chunk (ty_sym '','') 0 ?args"
    by (rule zero_angle_span_opaque; rule turbofish_path_tree_span[OF fs]; simp)
  have all: "opaque_angle_chunk (ty_sym '','') 0 (?path @ ?args @ ?after)"
    by (rule opaque_angle_chunk_append[OF flat_chunk_angle_opaque[OF path]
         opaque_angle_chunk_append[OF args flat_chunk_angle_opaque[OF after]]])
  have bar: "ty_sym ''|'' \<notin> set (?path @ ?args @ ?after)"
    by (rule associated_pattern_tokens_no_marker[OF fs]; simp)
  have present: "?path @ ?args @ ?after \<noteq> []" by simp
  have clear: "binder_separators_clear (?path @ ?args @ ?after)"
    unfolding binder_separators_clear_def
    by (intro conjI associated_pattern_tokens_no_marker[OF fs]; simp)
  show ?thesis using all bar present clear
    unfolding comma_pattern_piece_def printed_associated_pattern_def match_rendered_pattern.select_convs by simp
qed

private lemma associated_pattern_names:
  assumes path: "plain_path_valid tab (PlainRelative ns)"
    and args: "list_all (type_path_tree_valid tab) fs"
    and name: "decl_name name" "symbol tab name = Some i"
  shows "printed_token_names_known tab (match_pattern_tokens (printed_associated_pattern tab ns fs name i))"
proof -
  have path: "printed_token_names_known tab (written_path_tokens ns)" using plain_path_tokens_known[OF path] by simp
  have regular_name: "hd name \<noteq> CHR 0x27" using name(1) by (simp add: ty_ident_def decl_name_def)
  show ?thesis using path turbofish_path_tree_names[OF args] regular_name name(2)
    by (simp add: printed_associated_pattern_def printed_token_names_known_def list_all_append ty_sym_def)
qed

lemma certify_source_associated_pattern:
  assumes parsed: "read_pattern (Suc n) tab tokens = Some (PAssocUnit p args i)"
    and source: "list_all (source_token_valid tab) tokens"
    and grouped: "\<And>inside. read_pattern n tab inside = Some (PAssocUnit p args i) \<Longrightarrow>
        list_all (source_token_valid tab) inside \<Longrightarrow> \<exists>f. certified_pattern_piece tab f (PAssocUnit p args i)"
  shows "\<exists>f. certified_pattern_piece tab f (PAssocUnit p args i)"
proof (rule source_associated_pattern_input[OF parsed])
  fix inside
  assume tokens: "tokens = [Group Round inside]" and read: "read_pattern n tab inside = Some (PAssocUnit p args i)"
  have src: "list_all (source_token_valid tab) inside" using source unfolding tokens
    by (simp add: source_token_valid_def list_all_iff)
  show ?thesis by (rule grouped[OF read src])
next
  fix ids suffix following
  assume prefix: "\<forall>s tail. tokens \<noteq> Atom PunctTok s # tail"
    and ast: "p = source_path ids"
    and path: "read_path tab tokens = Some (ids,suffix)"
    and generic: "generic_args n tab suffix = Some (args,following)" and args: "args \<noteq> []"
    and sep: "ty_starts (ty_sym ''::'') following"
    and member: "whole (take_name tab) (tl following) = Some i"
  obtain path where path: "plain_path_valid tab path" "plain_type_ids path = ids"
    and input: "tokens = plain_type_tokens path @ suffix"
    using read_path_image[OF path source] by blast
  obtain ns where ns: "path = PlainRelative ns" using prefix input by (cases path; auto simp: ty_sym_def)
  have path_valid: "plain_path_valid tab (PlainRelative ns)" and nonempty: "ns \<noteq> []"
    using path(1) unfolding ns by simp_all
  have suffix: "list_all (source_token_valid tab) suffix"
    using source unfolding input by (simp add: list_all_append)
  obtain fs where fs: "list_all (type_path_tree_valid tab) fs" "map (type_path_tree_ast tab) fs = args"
    and final: "list_all (source_token_valid tab) following"
    using read_source_generic_path_arguments[OF generic suffix] by blast
  have types: "fs \<noteq> []" using fs(2) args by auto
  have after: "list_all (source_token_valid tab) (tl following)" using final by (cases following; simp)
  have member: "take_name tab (tl following) = Some (i,[])"
    using member by (cases "take_name tab (tl following)"; auto simp: whole_def split: prod.splits list.splits)
  obtain name where name: "printed_identifier name" "decl_name name" "symbol tab name = Some i"
    using read_source_declared_name[OF member source_tokens_are_lexed[OF after]] by blast
  let ?f = "printed_associated_pattern tab ns fs name i"
  have valid: "match_rendered_pattern_valid tab ?f"
    by (rule printed_associated_pattern_valid[OF path_valid fs(1) types name])
  have known: "printed_token_names_known tab (match_pattern_tokens ?f)"
    by (rule associated_pattern_names[OF path_valid fs(1) name(2,3)])
  have shape: "match_pattern_ast ?f = PAssocUnit p args i"
    using ast path(2) fs(2) unfolding ns by (simp add: printed_associated_pattern_def)
  have piece: "comma_pattern_piece ?f" by (rule associated_pattern_piece[OF nonempty types])
  have path_words: "list_all (\<lambda>x. printed_identifier (fst x)) ns" using path_valid by simp
  have front: "binder_front (match_pattern_text ?f)"
    unfolding printed_associated_pattern_def match_rendered_pattern.select_convs
    by (rule binder_path_front[OF nonempty path_words])
  have colon: "opaque_angle_chunk (ty_sym '':'') 0 (match_pattern_tokens ?f)"
  proof -
    have path: "flat_chunk (ty_sym '':'') (written_path_tokens ns)"
      by (induction ns; simp add: flat_chunk_def ty_sym_def)
    have args: "opaque_angle_chunk (ty_sym '':'') 0 (complete_type_prefix_tokens (path_type_arguments fs))"
      by (rule zero_angle_span_opaque; rule turbofish_path_tree_span[OF types]; simp)
    have suffix: "flat_chunk (ty_sym '':'') [ty_sym ''::'', Atom NameTok name]"
      by (simp add: flat_chunk_def ty_sym_def)
    show ?thesis unfolding printed_associated_pattern_def match_rendered_pattern.select_convs
      by (rule opaque_angle_chunk_append[OF flat_chunk_angle_opaque[OF path]
          opaque_angle_chunk_append[OF args flat_chunk_angle_opaque[OF suffix]]])
  qed
  have scan: "scans_at_binder_separator (match_pattern_steps ?f) (match_pattern_text ?f) (match_pattern_tokens ?f)"
    unfolding scans_at_binder_separator_def
    by (intro allI impI; rule scan_associated_pattern[OF path_words fs(1) types name(1)]; auto simp: type_prefix_separator_def)
  have boundary: "binder_pattern_form ?f" using front colon scan unfolding binder_pattern_form_def by blast
  show ?thesis unfolding certified_pattern_piece_def
    by (intro exI[of _ ?f] conjI valid known shape piece impI boundary)
qed

end

end
