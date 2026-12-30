theory Roundtrip_Wrapped_Patterns
  imports Roundtrip_Tuple_Patterns
begin

context begin

definition ref_pattern_form where
  "ref_pattern_form m f =
    \<lparr>match_pattern_ast = PRef m (match_pattern_ast f),
     match_pattern_text = ''&'' @ mut_text m @ parens (match_pattern_text f),
     match_pattern_tokens = ty_sym ''&'' # (if m = Mut then [token_name ''mut''] else []) @ [Group Round (match_pattern_tokens f)],
     match_pattern_steps = (if m = Mut then 5 else 3) + match_pattern_steps f\<rparr>"

definition at_pattern_form where
  "at_pattern_form m s i f =
    \<lparr>match_pattern_ast = PAt m (Raw i) (match_pattern_ast f),
     match_pattern_text = parameter_head_text (Named m s i) @ '' @ '' @ parens (match_pattern_text f),
     match_pattern_tokens = parameter_head_tokens (Named m s i) @ ty_sym ''@'' # [Group Round (match_pattern_tokens f)],
     match_pattern_steps = parameter_head_steps (Named m s i) + 5 + match_pattern_steps f\<rparr>"

private lemma read_certified_parenthesized_pattern:
  assumes read: "match_rendered_pattern_valid tab f" and piece: "comma_pattern_piece f"
    and enough: "2 * weight (match_pattern_tokens f) + 1 \<le> n"
  shows "read_pattern (Suc n) tab [Group Round (match_pattern_tokens f)] = Some (match_pattern_ast f)"
proof -
  let ?tokens = "match_pattern_tokens f"
  have opaque: "list_all (opaque_angle_chunk (ty_sym '','') 0) [?tokens]"
    using piece unfolding comma_pattern_piece_def binder_separators_clear_def by simp
  have ts: "?tokens \<noteq> []" using piece unfolding comma_pattern_piece_def binder_separators_clear_def by simp
  have singleton: "[?tokens] \<noteq> []" by simp
  have one: "ty_parts (ty_sym '','') ?tokens = [?tokens]"
  proof -
    have separator: "ty_same_atom (ty_sym '','') (ty_sym '','')" by (simp add: ty_sym_def)
    show ?thesis using split_angle_joined_parts[OF opaque singleton separator] by simp
  qed
  have inner: "read_pattern n tab ?tokens = Some (match_pattern_ast f)"
    using read enough unfolding match_rendered_pattern_valid_def by blast
  show ?thesis by (rule read_pattern_parentheses[OF one ts inner])
qed

lemma ref_pattern_form_valid:
  assumes valid: "match_rendered_pattern_valid tab f" and piece: "comma_pattern_piece f"
  shows "match_rendered_pattern_valid tab (ref_pattern_form m f)"
proof -
  let ?wrapped = "ref_pattern_form m f"
  let ?ts = "match_pattern_tokens ?wrapped"
  have display: "pattern_text tab (match_pattern_ast f) = match_pattern_text f"
    using valid unfolding match_rendered_pattern_valid_def by blast
  have show_text: "pattern_text tab (match_pattern_ast ?wrapped) = match_pattern_text ?wrapped"
    using display unfolding ref_pattern_form_def match_rendered_pattern.select_convs pattern_text_def by simp
  have exact: "scans_as (match_pattern_steps f) (match_pattern_text f) (match_pattern_tokens f)"
    using valid unfolding match_rendered_pattern_valid_def by blast
  have lexed: "scans_as (match_pattern_steps ?wrapped) (match_pattern_text ?wrapped) ?ts"
    unfolding ref_pattern_form_def match_rendered_pattern.select_convs by (rule scan_referenced_pattern[OF exact])
  have start: "\<exists>c cs. match_pattern_text ?wrapped = c # cs \<and> \<not> lx_space c"
    by (simp add: ref_pattern_form_def lx_space_def)
  have cost: "match_pattern_steps ?wrapped \<le> length (match_pattern_text ?wrapped)"
    using valid unfolding match_rendered_pattern_valid_def
    by (cases m; simp add: ref_pattern_form_def parens_def enclosure_def)
  have safe: "\<not> ty_starts (ty_sym ''|'') ?ts" "token_name ''if'' \<notin> set ?ts" "ty_sym ''=>'' \<notin> set ?ts"
    by (cases m; simp add: ref_pattern_form_def ty_sym_def token_name_def)+
  have read: "read_pattern n tab ?ts = Some (match_pattern_ast ?wrapped)" if budget: "2 * weight ?ts + 1 \<le> n" for n
  proof -
    have n_pos: "1 < n" using budget unfolding ref_pattern_form_def
      by (cases m; simp add: token_name_def ty_sym_def group_token_count weight_def; arith)
    obtain k where n: "n = Suc (Suc k)" using n_pos by (cases n; cases "n - 1"; auto)
    have enough: "2 * weight (match_pattern_tokens f) + 1 \<le> k"
      using budget unfolding n ref_pattern_form_def match_rendered_pattern.select_convs
      by (cases m; simp add: ty_sym_def token_name_def group_token_count weight_def; arith)
    show ?thesis unfolding n ref_pattern_form_def match_rendered_pattern.select_convs
      by (rule read_canonical_pattern_reference[OF read_certified_parenthesized_pattern[OF valid piece enough]])
  qed
  show ?thesis unfolding match_rendered_pattern_valid_def using show_text lexed start cost safe read by blast
qed

lemma at_pattern_form_valid:
  assumes valid: "match_rendered_pattern_valid tab f" and piece: "comma_pattern_piece f"
    and head_valid: "parameter_head_valid tab (Named m s i)"
  shows "match_rendered_pattern_valid tab (at_pattern_form m s i f)"
proof -
  let ?head = "Named m s i"
  let ?wrapped = "at_pattern_form m s i f"
  let ?ts = "match_pattern_tokens ?wrapped"
  have name: "printed_identifier s" and decl: "binding_name s" and ids: "symbol tab s = Some i"
    using head_valid by simp_all
  have display: "pattern_text tab (match_pattern_ast f) = match_pattern_text f"
    using valid unfolding match_rendered_pattern_valid_def by blast
  have show_text: "pattern_text tab (match_pattern_ast ?wrapped) = match_pattern_text ?wrapped"
    using display unfolding at_pattern_form_def match_rendered_pattern.select_convs pattern_text_def
    by (cases m; simp add: printed_name[OF ids])
  have exact: "scans_as (match_pattern_steps f) (match_pattern_text f) (match_pattern_tokens f)"
    using valid unfolding match_rendered_pattern_valid_def by blast
  have lexed: "scans_as (match_pattern_steps ?wrapped) (match_pattern_text ?wrapped) ?ts"
    unfolding at_pattern_form_def match_rendered_pattern.select_convs
    by (rule scan_named_binding_pattern[OF head_valid exact])
  have first: "\<exists>c cs. s = c # cs \<and> \<not> lx_space c"
    using name by (cases s; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)
  have start: "\<exists>c cs. match_pattern_text ?wrapped = c # cs \<and> \<not> lx_space c"
    using first by (cases m; auto simp: at_pattern_form_def lx_space_def)
  have width: "1 \<le> length s" using first by auto
  have cost: "match_pattern_steps ?wrapped \<le> length (match_pattern_text ?wrapped)"
    using width valid unfolding match_rendered_pattern_valid_def
    by (cases m; simp add: at_pattern_form_def parens_def enclosure_def; arith)
  have no_guard: "s \<noteq> ''if''" using decl by (auto simp: binding_name_def decl_name_def ty_ident_def)
  have safe: "\<not> ty_starts (ty_sym ''|'') ?ts" "token_name ''if'' \<notin> set ?ts" "ty_sym ''=>'' \<notin> set ?ts"
    using no_guard by (cases m; simp add: at_pattern_form_def ty_sym_def token_name_def)+
  have read: "read_pattern n tab ?ts = Some (match_pattern_ast ?wrapped)" if budget: "2 * weight ?ts + 1 \<le> n" for n
  proof -
    have n_pos: "1 < n" using budget unfolding at_pattern_form_def
      by (cases m; simp add: token_name_def ty_sym_def group_token_count weight_def; arith)
    obtain k where n: "n = Suc (Suc k)" using n_pos by (cases n; cases "n - 1"; auto)
    have enough: "2 * weight (match_pattern_tokens f) + 1 \<le> k"
      using budget unfolding n at_pattern_form_def match_rendered_pattern.select_convs
      by (cases m; simp add: ty_sym_def token_name_def group_token_count weight_def; arith)
    show ?thesis unfolding n at_pattern_form_def match_rendered_pattern.select_convs
      by (rule read_canonical_bound_pattern[OF head_valid read_certified_parenthesized_pattern[OF valid piece enough]])
  qed
  show ?thesis unfolding match_rendered_pattern_valid_def using show_text lexed start cost safe read by blast
qed

lemma reference_pattern_piece:
  "comma_pattern_piece (ref_pattern_form m f)"
  unfolding comma_pattern_piece_def binder_separators_clear_def ref_pattern_form_def match_rendered_pattern.select_convs
  by (cases m; auto simp: ty_sym_def token_name_def flat_chunk_def intro!: flat_chunk_angle_opaque)

lemma named_binding_pattern_piece:
  "comma_pattern_piece (at_pattern_form m s i f)"
  unfolding comma_pattern_piece_def binder_separators_clear_def at_pattern_form_def match_rendered_pattern.select_convs
  by (cases m; auto simp: ty_sym_def token_name_def flat_chunk_def intro!: flat_chunk_angle_opaque)

private lemma certified_reference:
  assumes read: "certified_pattern_piece tab f p" and mode: "m = Mut \<Longrightarrow> source_token_valid tab (token_name ''mut'')"
  shows "certified_pattern_piece tab (ref_pattern_form m f) (PRef m p)"
proof -
  have valid: "match_rendered_pattern_valid tab f" and comma: "comma_pattern_piece f"
    and ast: "match_pattern_ast f = p" and names: "printed_token_names_known tab (match_pattern_tokens f)"
    using read unfolding certified_pattern_piece_def by blast+
  have known: "printed_token_names_known tab (match_pattern_tokens (ref_pattern_form m f))"
    using names mode unfolding ref_pattern_form_def match_rendered_pattern.select_convs
    by (cases m; simp add: printed_token_names_known_def source_token_valid_def ty_sym_def)
  have child: "scans_as (match_pattern_steps f) (match_pattern_text f) (match_pattern_tokens f)"
    using valid unfolding match_rendered_pattern_valid_def by blast
  have closed: "binder_pattern_form (ref_pattern_form m f)"
    using closed_scan_binder[OF scan_referenced_pattern_closed[where m=m, OF child]]
    by (cases m; simp add: binder_pattern_form_def binder_front_def ref_pattern_form_def opaque_angle_chunk_def ty_sym_def token_name_def)
  show ?thesis unfolding certified_pattern_piece_def
    using closed ref_pattern_form_valid[OF valid comma] reference_pattern_piece[of m f] known ast
    by (simp add: ref_pattern_form_def)
qed

private lemma certified_named_binding:
  assumes read: "certified_pattern_piece tab f p" and mode: "parameter_head_valid tab (Named m s i)"
    and names: "printed_token_names_known tab (parameter_head_tokens (Named m s i))"
  shows "certified_pattern_piece tab (at_pattern_form m s i f) (PAt m (Raw i) p)"
proof -
  have valid: "match_rendered_pattern_valid tab f" and comma: "comma_pattern_piece f"
    and ast: "match_pattern_ast f = p" and known: "printed_token_names_known tab (match_pattern_tokens f)"
    using read unfolding certified_pattern_piece_def by blast+
  have names: "printed_token_names_known tab (match_pattern_tokens (at_pattern_form m s i f))"
    using names known unfolding at_pattern_form_def match_rendered_pattern.select_convs
    by (simp add: printed_token_names_known_def list_all_append ty_sym_def)
  have child: "scans_as (match_pattern_steps f) (match_pattern_text f) (match_pattern_tokens f)"
    using valid unfolding match_rendered_pattern_valid_def by blast
  have name: "printed_identifier s" using mode by simp
  have front: "binder_front (parameter_head_text (Named m s i) @ rest)" for rest
    by (cases m; simp add: binder_identifier_front[OF name]; simp add: binder_front_def)
  have closed: "binder_pattern_form (at_pattern_form m s i f)"
    using closed_scan_binder[OF scan_named_binding_pattern_closed[OF mode child]] front[of "'' @ '' @ parens (match_pattern_text f)"]
    by (cases m; simp add: binder_pattern_form_def at_pattern_form_def opaque_angle_chunk_def ty_sym_def token_name_def)
  show ?thesis unfolding certified_pattern_piece_def
    using closed at_pattern_form_valid[OF valid comma mode] named_binding_pattern_piece[of m s i f] names ast
    by (simp add: at_pattern_form_def)
qed

lemma certify_source_pattern_wrapper:
  assumes parsed: "read_pattern (Suc n) tab tokens = Some p"
    and source: "list_all (source_token_valid tab) tokens"
    and wrapper: "(\<exists>m q. p = PRef m q) \<or> (\<exists>m x q. p = PAt m x q)"
    and recur: "\<And>ts q. read_pattern n tab ts = Some q \<Longrightarrow>
        list_all (source_token_valid tab) ts \<Longrightarrow> \<exists>f. certified_pattern_piece tab f q"
  shows "\<exists>f. certified_pattern_piece tab f p"
proof -
  have head: "native_binding_head p" using wrapper unfolding native_binding_head_def by blast
  from native_binding_shape[OF parsed head] wrapper consider
      (Grouped) body where "tokens = [Group Round body]" "read_pattern n tab body = Some p"
    | (Reference) mode child following sub where "tokens = ty_sym ''&'' # following" "take_mut following = (mode,sub)"
        "p = PRef mode child" "read_pattern n tab sub = Some child"
    | (At) mode name child lhs rhs left where "tokens = lhs @ ty_sym ''@'' # rhs" "p = PAt mode name child"
        "read_pattern n tab lhs = Some left" "read_pattern n tab rhs = Some child"
        "(mode = Shared \<and> (\<exists>i. name = Raw i \<and> left = PRawIdent i)) \<or> left = PVar mode name"
    by blast
  then show ?thesis
  proof cases
    case (Grouped body)
    have inside: "list_all (source_token_valid tab) body" using source unfolding Grouped(1)
      by (simp add: source_token_valid_def list_all_iff)
    show ?thesis by (rule recur[OF Grouped(2) inside])
  next
    case (Reference mode child following sub)
    have src: "list_all (source_token_valid tab) following" using source unfolding Reference(1) by simp
    note parts = reference_pattern_source[OF src Reference(2)]
    obtain f where f: "certified_pattern_piece tab f child" using recur[OF Reference(4) parts(1)] by blast
    show ?thesis using certified_reference[OF f parts(2)] unfolding Reference(3) by blast
  next
    case (At mode name child lhs rhs left)
    have src: "list_all (source_token_valid tab) lhs" "list_all (source_token_valid tab) rhs"
      using source unfolding At(1) by (simp_all add: list_all_append)
    obtain f where f: "certified_pattern_piece tab f child" using recur[OF At(4) src(2)] by blast
    have supported: "source_parameter_head left" using At(3,5) by (auto dest: source_pattern_is_source_binding)
    obtain h where h: "parameter_head_valid tab h" "parameter_pattern h = left"
        "printed_token_names_known tab (parameter_head_tokens h)"
      using read_source_parameter_head[OF At(3) src(1) supported] by blast
    obtain mode' s i where form: "h = Named mode' s i" using h(2) At(5) by (cases h; auto)
    have eq: "mode' = mode" "name = Raw i" using h(2) At(5) unfolding form by (cases mode'; auto)+
    show ?thesis using certified_named_binding[OF f h(1,3)[unfolded form eq(1)]] unfolding At(2) eq(2) by blast
  qed
qed

end

end
