theory Roundtrip_Or_Patterns
  imports Roundtrip_Constructor_Patterns Roundtrip_Associated_Patterns
begin

context begin

private lemma split_bars_at_boundary:
  assumes absent: "ty_sym ''|'' \<notin> set prefix"
  shows "split_delimited (ty_sym ''|'') (prefix @ ty_sym ''|'' # rest) =
          prefix # split_delimited (ty_sym ''|'') rest"
  using absent
proof (induction prefix)
  case Nil
  then show ?case by (simp add: ty_sym_def Let_def)
next
  case (Cons t prefix)
  have non_separator: "\<not> ty_same_atom (ty_sym ''|'') t" using Cons.prems
    by (cases t; auto simp: ty_sym_def)
  show ?case using Cons.IH Cons.prems non_separator by simp
qed

private lemma split_no_pattern_bar:
  assumes absent: "ty_sym ''|'' \<notin> set tokens" and nonempty: "tokens \<noteq> []"
  shows "split_delimited (ty_sym ''|'') tokens = [tokens]"
  using assms
proof (induction tokens)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  have unchanged: "\<not> ty_same_atom (ty_sym ''|'') t" using Cons.prems by (cases t; auto simp: ty_sym_def)
  show ?case using Cons.IH Cons.prems unchanged by (cases ts; simp add: Let_def)
qed

lemma split_pattern_alternatives:
  assumes ready: "list_all (\<lambda>t. t \<noteq> [] \<and> ty_sym ''|'' \<notin> set t) patterns"
  shows "split_delimited (ty_sym ''|'') (join_tokens (ty_sym ''|'') patterns) = patterns"
  using ready
proof (induction patterns)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  have t: "t \<noteq> []" "ty_sym ''|'' \<notin> set t" and rest: "list_all (\<lambda>t. t \<noteq> [] \<and> ty_sym ''|'' \<notin> set t) ts"
    using Cons.prems by simp_all
  show ?case using split_no_pattern_bar[OF t(2,1)] split_bars_at_boundary[OF t(2)]
      Cons.IH[OF rest] by (cases ts; simp)
qed

lemma read_pattern_alternatives:
  assumes enough: "1 < length pieces"
    and parts: "list_all (\<lambda>t. t \<noteq> [] \<and> ty_sym ''|'' \<notin> set t) pieces"
    and parsed: "ty_map_options (read_pattern fuel tab) pieces = Some alternatives"
  shows "read_pattern (Suc fuel) tab (join_tokens (ty_sym ''|'') pieces) = Some (POr alternatives)"
  by (simp only: read_pattern.simps(2) Let_def split_pattern_alternatives[OF parts] if_P[OF enough]
      parsed option.map)

definition nested_pattern_tokens where
  "nested_pattern_tokens f =
    (if is_or_pattern (match_pattern_ast f) then [Group Round (match_pattern_tokens f)] else match_pattern_tokens f)"

definition nested_pattern_text where
  "nested_pattern_text f =
    (if is_or_pattern (match_pattern_ast f) then parens (match_pattern_text f) else match_pattern_text f)"

definition nested_pattern_steps where
  "nested_pattern_steps f =
    (if is_or_pattern (match_pattern_ast f) then match_pattern_steps f + 2 else match_pattern_steps f)"

lemma nested_pattern_print:
  assumes "match_rendered_pattern_valid tab f"
  shows "pattern_text_in tab True (match_pattern_ast f) = nested_pattern_text f"
proof -
  have printed: "pattern_text_in tab False (match_pattern_ast f) = match_pattern_text f"
    using assms unfolding match_rendered_pattern_valid_def pattern_text_def by blast
  show ?thesis unfolding nested_pattern_text_def printed[symmetric]
    by (cases "match_pattern_ast f"; simp add: Let_def)
qed

lemma nested_pattern_read:
  assumes valid: "match_rendered_pattern_valid tab f" and piece: "comma_pattern_piece f"
    and fuel: "2 * weight (nested_pattern_tokens f) + 1 \<le> n"
  shows "read_pattern n tab (nested_pattern_tokens f) = Some (match_pattern_ast f)"
proof -
  have read: "\<forall>k. 2 * weight (match_pattern_tokens f) + 1 \<le> k \<longrightarrow>
    read_pattern k tab (match_pattern_tokens f) = Some (match_pattern_ast f)"
    using valid[unfolded match_rendered_pattern_valid_def, THEN conjunct2, THEN conjunct2, THEN conjunct2,
        THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] .
  show ?thesis
  proof (cases "is_or_pattern (match_pattern_ast f)")
  case False
  have enough: "2 * weight (match_pattern_tokens f) + 1 \<le> n" using fuel unfolding nested_pattern_tokens_def if_not_P[OF False] .
  show ?thesis unfolding nested_pattern_tokens_def if_not_P[OF False]
    by (rule read[rule_format, OF enough])
next
  case True
  let ?inner = "match_pattern_tokens f"
  have n_positive: "0 < n" using fuel by arith
  then obtain k where n: "n = Suc k" by (cases n; auto)
  have inner: "2 * weight ?inner + 1 \<le> k"
    using fuel unfolding nested_pattern_tokens_def if_P[OF True] n
    by (simp add: weight_def group_token_count; arith)
  have inside: "read_pattern k tab ?inner = Some (match_pattern_ast f)" by (rule read[rule_format, OF inner])
  have csv: "ty_parts (ty_sym '','') ?inner = [?inner]"
  proof -
    have flat: "list_all (opaque_angle_chunk (ty_sym '','') 0) [?inner]"
      using piece unfolding comma_pattern_piece_def by simp
    have present: "[?inner] \<noteq> []" by simp
    have separated: "ty_parts (ty_sym '','') (join_tokens (ty_sym '','') [?inner]) = [?inner]"
      by (rule split_angle_joined_parts[OF flat present]; simp add: ty_sym_def)
    show ?thesis using separated by simp
  qed
  have nonempty: "?inner \<noteq> []" using piece unfolding comma_pattern_piece_def by simp
  show ?thesis unfolding nested_pattern_tokens_def if_P[OF True] n
    by (rule Roundtrip_Binding_Patterns.read_pattern_parentheses[OF csv nonempty inside])
  qed
qed

lemma nested_pattern_scan:
  assumes valid: "match_rendered_pattern_valid tab f"
  shows "scans_as (nested_pattern_steps f) (nested_pattern_text f) (nested_pattern_tokens f)"
proof -
  have bare: "scans_as (match_pattern_steps f) (match_pattern_text f) (match_pattern_tokens f)"
    using valid unfolding match_rendered_pattern_valid_def by blast
  show ?thesis unfolding nested_pattern_steps_def nested_pattern_text_def nested_pattern_tokens_def
    using bare scans_as_round[OF bare] by (cases "is_or_pattern (match_pattern_ast f)"; simp add: parens_def enclosure_def)
qed

lemma nested_pattern_start:
  assumes valid: "match_rendered_pattern_valid tab f"
  shows "\<exists>c cs. nested_pattern_text f = c # cs \<and> \<not> lx_space c"
  using valid unfolding nested_pattern_text_def match_rendered_pattern_valid_def
  by (cases "is_or_pattern (match_pattern_ast f)"; auto simp: parens_def enclosure_def lx_space_def)

lemma nested_pattern_steps_bound:
  assumes valid: "match_rendered_pattern_valid tab f"
  shows "nested_pattern_steps f \<le> length (nested_pattern_text f)"
  using valid unfolding nested_pattern_steps_def nested_pattern_text_def match_rendered_pattern_valid_def
  by (cases "is_or_pattern (match_pattern_ast f)"; simp add: parens_def enclosure_def)

lemma nested_pattern_known:
  "printed_token_names_known tab (match_pattern_tokens f) \<Longrightarrow>
    printed_token_names_known tab (nested_pattern_tokens f)"
  unfolding nested_pattern_tokens_def printed_token_names_known_def
  by (cases "is_or_pattern (match_pattern_ast f)"; simp)

private lemma nested_pattern_shape:
  assumes "comma_pattern_piece f" "\<not> is_or_pattern (match_pattern_ast f) \<Longrightarrow> ty_sym ''|'' \<notin> set (match_pattern_tokens f)"
  shows "nested_pattern_tokens f \<noteq> [] \<and> ty_sym ''|'' \<notin> set (nested_pattern_tokens f)"
  using assms unfolding nested_pattern_tokens_def comma_pattern_piece_def
  by (cases "is_or_pattern (match_pattern_ast f)"; simp add: ty_sym_def)

fun or_pattern_steps where
  "or_pattern_steps [] = 0"
| "or_pattern_steps (f # fs) = nested_pattern_steps f + (if fs = [] then 0 else 3 + or_pattern_steps fs)"

definition printed_or_pattern where
  "printed_or_pattern fs =
    \<lparr>match_pattern_ast = POr (map match_pattern_ast fs),
     match_pattern_text = text_join '' | '' (map nested_pattern_text fs),
     match_pattern_tokens = join_tokens (ty_sym ''|'') (map nested_pattern_tokens fs),
     match_pattern_steps = or_pattern_steps fs\<rparr>"

private lemma or_pattern_first:
  assumes "list_all (match_rendered_pattern_valid tab) fs" and "fs \<noteq> []"
  shows "\<exists>c cs. text_join '' | '' (map nested_pattern_text fs) = c # cs \<and> \<not> lx_space c"
proof -
  obtain f rest where fs: "fs = f # rest" using assms(2) by (cases fs; auto)
  have good: "match_rendered_pattern_valid tab f" using assms unfolding fs by simp
  obtain c cs where prefix: "nested_pattern_text f = c # cs" and ns: "\<not> lx_space c"
    using nested_pattern_start[OF good] by blast
  show ?thesis unfolding fs using prefix ns by (cases rest; auto)
qed

private lemma scan_printed_or_pattern:
  assumes "list_all (match_rendered_pattern_valid tab) fs"
  shows "scans_as (or_pattern_steps fs) (text_join '' | '' (map nested_pattern_text fs))
      (join_tokens (ty_sym ''|'') (map nested_pattern_tokens fs))"
  using assms
proof (induction fs)
  case Nil
  show ?case using scans_as_empty by simp
next
  case (Cons f fs)
  have child: "match_rendered_pattern_valid tab f" and rest: "list_all (match_rendered_pattern_valid tab) fs"
    using Cons.prems by simp_all
  show ?case
  proof (cases "fs = []")
    case True
    show ?thesis unfolding True using nested_pattern_scan[OF child] by simp
  next
    case False
    have supported: "infix_supported (OrdinaryInfix OpBitOr)" by simp
    have step: "scans_as (nested_pattern_steps f + or_pattern_steps fs + 3)
       (nested_pattern_text f @ '' | '' @ text_join '' | '' (map nested_pattern_text fs))
       (nested_pattern_tokens f @ ty_sym ''|'' # join_tokens (ty_sym ''|'') (map nested_pattern_tokens fs))"
      using scans_as_operator[OF nested_pattern_scan[OF child] Cons.IH[OF rest] supported or_pattern_first[OF rest False]]
      by (simp only: infix_spelling.simps write_operator.simps fst_conv append_assoc append_Cons append_Nil)
    show ?thesis using step False by (cases fs; simp add: add.assoc add.commute add.left_commute)
  qed
qed

private lemma or_pattern_step_bound:
  assumes "list_all (match_rendered_pattern_valid tab) fs"
  shows "or_pattern_steps fs \<le> length (text_join '' | '' (map nested_pattern_text fs))"
  using assms
proof (induction fs)
  case Nil
  then show ?case by simp
next
  case (Cons f fs)
  have f: "match_rendered_pattern_valid tab f" and fs: "list_all (match_rendered_pattern_valid tab) fs"
    using Cons.prems by simp_all
  show ?case using nested_pattern_steps_bound[OF f] Cons.IH[OF fs] by (cases fs; simp; arith)
qed

private lemma weight_join_contains_with_separator:
  assumes member: "ts \<in> set tss" and nontrivial: "1 < length tss"
  shows "weight ts + 1 \<le> weight (join_tokens (ty_sym ''|'') tss)"
proof -
  obtain head rest where tss: "tss = head # rest" and rest: "rest \<noteq> []"
    using nontrivial by (cases tss; auto)
  have shape: "join_tokens (ty_sym ''|'') tss = head @ ty_sym ''|'' # join_tokens (ty_sym ''|'') rest"
    unfolding tss using rest by simp
  show ?thesis
  proof (cases "ts = head")
    case True
    show ?thesis unfolding True shape by (simp add: ty_sym_def)
  next
    case False
    have "ts \<in> set rest" using member False unfolding tss by simp
    from weight_join_contains[OF this, of "ty_sym ''|''"] show ?thesis unfolding shape by (simp add: ty_sym_def; arith)
  qed
qed

lemma read_printed_or_pattern:
  assumes valid: "list_all (match_rendered_pattern_valid tab) fs" and pieces: "list_all comma_pattern_piece fs"
    and alternatives: "1 < length fs"
    and inside: "\<And>f. f \<in> set fs \<Longrightarrow>
         \<not> is_or_pattern (match_pattern_ast f) \<Longrightarrow> ty_sym ''|'' \<notin> set (match_pattern_tokens f)"
    and fuel: "2 * weight (match_pattern_tokens (printed_or_pattern fs)) + 1 \<le> n"
  shows "read_pattern n tab (match_pattern_tokens (printed_or_pattern fs)) = Some (match_pattern_ast (printed_or_pattern fs))"
proof -
  let ?chunks = "map nested_pattern_tokens fs"
  have n_positive: "0 < n" using fuel by arith
  then obtain k where n: "n = Suc k" by (cases n; auto)
  have budget: "2 * weight (join_tokens (ty_sym ''|'') ?chunks) \<le> k"
    using fuel unfolding n printed_or_pattern_def match_rendered_pattern.select_convs by simp
  have child: "match_rendered_pattern_valid tab f" and piece: "comma_pattern_piece f" if "f \<in> set fs" for f
    using valid pieces that unfolding list_all_iff by blast+
  have ready: "list_all (\<lambda>t. t \<noteq> [] \<and> ty_sym ''|'' \<notin> set t) ?chunks"
    using nested_pattern_shape[OF piece inside] by (simp add: list_all_iff)
  have enough: "1 < length ?chunks" using alternatives by simp
  have read: "ty_map_options (read_pattern k tab) ?chunks = Some (map match_pattern_ast fs)"
  proof (rule read_complete_list[where reader="read_pattern k tab" and encode=nested_pattern_tokens and expected=match_pattern_ast])
    show "list_all (\<lambda>f. read_pattern k tab (nested_pattern_tokens f) = Some (match_pattern_ast f)) fs"
      unfolding list_all_iff
    proof (intro ballI)
      fix f assume f: "f \<in> set fs"
      have occurrence: "nested_pattern_tokens f \<in> set ?chunks" using f by simp
      have cost: "2 * weight (nested_pattern_tokens f) + 1 \<le> k"
        using weight_join_contains_with_separator[OF occurrence enough] budget by arith
      show "read_pattern k tab (nested_pattern_tokens f) = Some (match_pattern_ast f)"
        by (rule nested_pattern_read[OF child[OF f] piece[OF f] cost])
    qed
  qed
  show ?thesis unfolding n printed_or_pattern_def match_rendered_pattern.select_convs
    by (rule read_pattern_alternatives[OF enough ready read])
qed


private lemma nested_pattern_safe_tokens:
  assumes "match_rendered_pattern_valid tab f"
  shows "token_name ''if'' \<notin> set (nested_pattern_tokens f)"
    "ty_sym ''=>'' \<notin> set (nested_pattern_tokens f)"
  using assms unfolding nested_pattern_tokens_def match_rendered_pattern_valid_def
  by (cases "is_or_pattern (match_pattern_ast f)"; simp add: ty_sym_def token_name_def)+

private lemma joined_pattern_marker_absent:
  assumes "list_all (\<lambda>ts. marker \<notin> set ts) chunks" "marker \<noteq> ty_sym ''|''"
  shows "marker \<notin> set (join_tokens (ty_sym ''|'') chunks)"
  using assms by (induction chunks; simp)

lemma nested_pattern_comma:
  "comma_pattern_piece f \<Longrightarrow> opaque_angle_chunk (ty_sym '','') 0 (nested_pattern_tokens f)"
  unfolding nested_pattern_tokens_def comma_pattern_piece_def
  by (cases "is_or_pattern (match_pattern_ast f)"; auto intro: opaque_angle_chunk_with_atom simp: ty_sym_def)

lemma printed_or_pattern_valid:
  assumes valid: "list_all (match_rendered_pattern_valid tab) fs" and pieces: "list_all comma_pattern_piece fs"
    and alternatives: "1 < length fs"
    and inside: "\<And>f. f \<in> set fs \<Longrightarrow>
         \<not> is_or_pattern (match_pattern_ast f) \<Longrightarrow> ty_sym ''|'' \<notin> set (match_pattern_tokens f)"
  shows "match_rendered_pattern_valid tab (printed_or_pattern fs)"
proof -
  let ?f = "printed_or_pattern fs"
  let ?chunks = "map nested_pattern_tokens fs"
  have fs: "fs \<noteq> []" using alternatives by auto
  have child: "match_rendered_pattern_valid tab f" and piece: "comma_pattern_piece f" if "f \<in> set fs" for f
    using valid pieces that unfolding list_all_iff by blast+
  have parts: "map (pattern_text_in tab True) (map match_pattern_ast fs) = map nested_pattern_text fs"
    unfolding map_map by (rule map_cong[OF refl]; simp only: comp_apply nested_pattern_print[OF child])
  have rendered: "pattern_text tab (match_pattern_ast ?f) = match_pattern_text ?f"
    unfolding printed_or_pattern_def match_rendered_pattern.select_convs pattern_text_def
    by (simp only: pattern_text_in.simps Let_def if_False parts)
  have lex: "scans_as (match_pattern_steps ?f) (match_pattern_text ?f) (match_pattern_tokens ?f)"
    using scan_printed_or_pattern[OF valid] unfolding printed_or_pattern_def match_rendered_pattern.select_convs .
  have start: "\<exists>c cs. match_pattern_text ?f = c # cs \<and> \<not> lx_space c"
    using or_pattern_first[OF valid fs] unfolding printed_or_pattern_def match_rendered_pattern.select_convs .
  have cost: "match_pattern_steps ?f \<le> length (match_pattern_text ?f)"
    using or_pattern_step_bound[OF valid] unfolding printed_or_pattern_def match_rendered_pattern.select_convs .
  obtain first more where leading: "fs = first # more" using fs by (cases fs; auto)
  have first_scope: "first \<in> set fs" unfolding leading by simp
  have first_tokens: "nested_pattern_tokens first \<noteq> []" "ty_sym ''|'' \<notin> set (nested_pattern_tokens first)"
    using nested_pattern_shape[OF piece[OF first_scope] inside[OF first_scope]] by blast+
  obtain t ts where front: "nested_pattern_tokens first = t # ts" using first_tokens(1) by (cases "nested_pattern_tokens first"; auto)
  have no_start: "\<not> ty_starts (ty_sym ''|'') (match_pattern_tokens ?f)"
    using first_tokens(2)[unfolded front] unfolding printed_or_pattern_def match_rendered_pattern.select_convs
    by (cases t; simp_all add: leading front ty_sym_def)
  have marker: "marker \<notin> set (match_pattern_tokens ?f)"
    if marker: "marker = token_name ''if'' \<or> marker = ty_sym ''=>''" for marker
  proof -
    have absent: "list_all (\<lambda>ts. marker \<notin> set ts) ?chunks"
      using nested_pattern_safe_tokens[OF child] marker unfolding list_all_iff by auto
    show ?thesis unfolding printed_or_pattern_def match_rendered_pattern.select_convs
      by (rule joined_pattern_marker_absent[OF absent]; use marker in \<open>auto simp: token_name_def ty_sym_def\<close>)
  qed
  show ?thesis unfolding match_rendered_pattern_valid_def
    using rendered lex start cost no_start marker[of "token_name ''if''"] marker[of "ty_sym ''=>''"]
      read_printed_or_pattern[OF valid pieces alternatives inside]
    by blast
qed

lemma printed_or_pattern_piece:
  assumes "list_all comma_pattern_piece fs" "fs \<noteq> []"
    and inside: "\<And>f. f \<in> set fs \<Longrightarrow>
         \<not> is_or_pattern (match_pattern_ast f) \<Longrightarrow> ty_sym ''|'' \<notin> set (match_pattern_tokens f)"
  shows "comma_pattern_piece (printed_or_pattern fs)"
proof -
  let ?chunks = "map nested_pattern_tokens fs"
  have opaque: "list_all (opaque_angle_chunk (ty_sym '','') 0) ?chunks"
    using nested_pattern_comma assms(1) unfolding list_all_iff by force
  have bar: "opaque_angle_chunk (ty_sym '','') 0 [ty_sym ''|'']"
    by (rule opaque_angle_chunk_with_atom; simp add: ty_sym_def)
  have joined: "list_all (opaque_angle_chunk (ty_sym '','') 0) chunks \<Longrightarrow>
      opaque_angle_chunk (ty_sym '','') 0 (join_tokens (ty_sym ''|'') chunks)" for chunks
  proof (induction chunks)
    case Nil
    then show ?case by (simp add: opaque_angle_chunk_def)
  next
    case (Cons chunk chunks)
    have first: "opaque_angle_chunk (ty_sym '','') 0 chunk" and rest: "list_all (opaque_angle_chunk (ty_sym '','') 0) chunks"
      using Cons.prems by simp_all
    have tail: "opaque_angle_chunk (ty_sym '','') 0 (join_tokens (ty_sym ''|'') chunks)"
      by (rule Cons.IH[OF rest])
    have all: "opaque_angle_chunk (ty_sym '','') 0 (chunk @ [ty_sym ''|''] @ join_tokens (ty_sym ''|'') chunks)"
      by (rule opaque_angle_chunk_append[OF first opaque_angle_chunk_append[OF bar tail]])
    show ?case using first all by (cases chunks; simp)
  qed
  obtain f rest where fs: "fs = f # rest" using assms(2) by (cases fs; auto)
  have first: "f \<in> set fs" unfolding fs by simp
  have piece: "comma_pattern_piece f" using assms(1) first by (simp add: list_all_iff)
  have first_child: "nested_pattern_tokens f \<noteq> []"
    using nested_pattern_shape[OF piece inside[OF first]] by blast
  have nonempty: "join_tokens (ty_sym ''|'') ?chunks \<noteq> []"
    unfolding fs using first_child by simp
  have children: "list_all binder_separators_clear ?chunks"
  proof -
    have "binder_separators_clear (nested_pattern_tokens f)" if "comma_pattern_piece f" for f
      using that unfolding nested_pattern_tokens_def comma_pattern_piece_def
      by (cases "is_or_pattern (match_pattern_ast f)"; simp add: binder_separators_clear_def ty_sym_def)
    then show ?thesis using assms(1) by (auto simp: list_all_iff)
  qed
  have clear: "binder_separators_clear (join_tokens (ty_sym ''|'') ?chunks)"
    unfolding binder_separators_clear_def
    by (intro conjI joined_pattern_marker_absent; use children in
         \<open>auto simp: list_all_iff binder_separators_clear_def ty_sym_def\<close>)
  show ?thesis unfolding comma_pattern_piece_def printed_or_pattern_def match_rendered_pattern.select_convs
    using clear nonempty joined[OF opaque] by (simp only: is_or_pattern.simps; blast)
qed

lemma printed_or_pattern_names:
  "list_all (\<lambda>f. printed_token_names_known tab (match_pattern_tokens f)) fs \<Longrightarrow>
   printed_token_names_known tab (match_pattern_tokens (printed_or_pattern fs))"
  unfolding printed_or_pattern_def match_rendered_pattern.select_convs
  by (induction fs; simp add: printed_token_names_known_def ty_sym_def list_all_append nested_pattern_tokens_def)

private lemma other_pattern_reader_cannot_make_or:
  "other_pattern_reader tab k parse tokens \<noteq> Some (POr ps)"
proof -
  let ?p = "POr ps"
  have tail: "(generic_args k tab suffix \<bind> (\<lambda>(ts, tail).
             if ts = [] \<or> \<not> ty_starts (ty_sym ''::'') tail then None
             else map_option (PAssocUnit (source_path path) ts) (whole (take_name tab) (tl tail)))) \<noteq> Some ?p"
    for path suffix
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: if_splits prod.splits)
  show ?thesis unfolding other_pattern_reader_def
    by (auto simp: tail map_option_eq_Some Option.bind_eq_Some_conv comp_def Let_def
        split: prod.splits list.splits lexeme.splits delim.splits option.splits pat.splits)
qed



private lemma read_pattern_options_length:
  "ty_map_options read tokens = Some ps \<Longrightarrow> length ps = length tokens"
  by (induction tokens arbitrary: ps; auto simp: map_option_eq_Some split: option.splits)

lemma source_alternative_pieces:
  "list_all (source_token_valid tab) tokens \<Longrightarrow>
    list_all (list_all (source_token_valid tab)) (split_delimited (ty_sym ''|'') tokens)"
proof (induction tokens)
  case Nil
  show ?case by simp
next
  case (Cons t ts)
  have head: "source_token_valid tab t" and tail: "list_all (source_token_valid tab) ts"
    using Cons.prems by simp_all
  show ?case using head Cons.IH[OF tail]
    by (cases "split_delimited (ty_sym ''|'') ts"; simp add: Let_def)
qed

lemma read_or_pattern_origin:
  assumes "read_pattern (Suc n) tab tokens = Some (POr ps)"
  shows "(\<exists>ts. tokens = [Group Round ts] \<and> read_pattern n tab ts = Some (POr ps)) \<or>
    (1 < length ps \<and> ty_map_options (read_pattern n tab) (split_delimited (ty_sym ''|'') tokens) = Some ps)"
proof (cases "1 < length (split_delimited (ty_sym ''|'') tokens)")
  case True
  have parts: "ty_map_options (read_pattern n tab) (split_delimited (ty_sym ''|'') tokens) = Some ps"
    using assms True by (subst (asm) read_pattern.simps(2); auto simp: Let_def map_option_eq_Some)
  from parts read_pattern_options_length[OF parts] True show ?thesis by simp
next
  case False
  have no_range: "read_integer_range_pattern ts \<noteq> Some (POr ps)" for ts
    unfolding read_integer_range_pattern_def Let_def
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits list.splits if_splits)
  show ?thesis using assms False
    apply (subst (asm) read_pattern.simps(2))
    apply (fold other_pattern_reader_def)
    by (auto simp: other_pattern_reader_cannot_make_or no_range Let_def map_option_eq_Some comp_def
         ty_sym_def split: list.splits option.splits lexeme.splits lex_kind.splits delim.splits
         if_splits prod.splits del: read_pattern.simps)
qed

private lemma certify_source_or_members:
  assumes parsed: "ty_map_options (read_pattern n tab) (split_delimited (ty_sym ''|'') tokens) = Some ps"
    and alternatives: "1 < length ps" and known: "list_all (source_token_valid tab) tokens"
    and child: "\<And>us p. list_all (source_token_valid tab) us \<Longrightarrow>
        read_pattern n tab us = Some p \<Longrightarrow> \<exists>f. certified_pattern_piece tab f p"
  shows "\<exists>f. certified_pattern_piece tab f (POr ps)"
proof -
  let ?check = "\<lambda>f. match_rendered_pattern_valid tab f \<and> printed_token_names_known tab (match_pattern_tokens f) \<and> comma_pattern_piece f"
  have forms: "\<exists>fs. list_all ?check fs \<and> map match_pattern_ast fs = ps"
  proof (rule reader_list_images[OF parsed source_alternative_pieces[OF known]])
    fix us p
    assume us: "list_all (source_token_valid tab) us" and read: "read_pattern n tab us = Some p"
    show "\<exists>f. ?check f \<and> match_pattern_ast f = p"
      using child[OF us read] unfolding certified_pattern_piece_def by blast
  qed
  obtain fs where fs: "list_all ?check fs" "map match_pattern_ast fs = ps" using forms by blast
  have valid: "list_all (match_rendered_pattern_valid tab) fs"
    and pieces: "list_all comma_pattern_piece fs"
    and names: "list_all (\<lambda>f. printed_token_names_known tab (match_pattern_tokens f)) fs"
    using fs(1) unfolding list_all_iff by simp_all
  have alternatives: "1 < length fs" using alternatives arg_cong[OF fs(2), of length] by simp
  have nonempty: "fs \<noteq> []" using alternatives by auto
  have no_bar: "ty_sym ''|'' \<notin> set (match_pattern_tokens f)"
    if "f \<in> set fs" "\<not> is_or_pattern (match_pattern_ast f)" for f
    using fs(1) that unfolding list_all_iff comma_pattern_piece_def by blast
  have valid_form: "match_rendered_pattern_valid tab (printed_or_pattern fs)"
    by (rule printed_or_pattern_valid[OF valid pieces alternatives no_bar])
  have shape: "match_pattern_ast (printed_or_pattern fs) = POr ps"
    using fs(2) by (simp add: printed_or_pattern_def)
  show ?thesis using valid_form printed_or_pattern_names[OF names]
    printed_or_pattern_piece[OF pieces nonempty no_bar] shape
    unfolding certified_pattern_piece_def by (intro exI[of _ "printed_or_pattern fs"]; simp)
qed

private lemma range_pattern_comma_piece:
  "comma_pattern_piece (printed_integer_range_form lo kind hi)"
proof -
  have endpoint: "flat_chunk (ty_sym '','') (case_option [] integer_endpoint_tokens l)" for l
    by (cases l; auto simp: flat_chunk_def integer_endpoint_tokens_def ty_sym_def split: lit.splits if_splits)
  have comma: "flat_chunk (ty_sym '','') (range_pattern_tokens lo kind hi)"
    using endpoint[of lo] endpoint[of hi] unfolding range_pattern_tokens_def
    by (cases kind; simp add: flat_chunk_def list_all_append ty_sym_def)
  have bar: "ty_sym ''|'' \<notin> set (range_pattern_tokens lo kind hi)"
    by (cases lo; cases hi; cases kind; auto simp: range_pattern_tokens_def integer_endpoint_tokens_def ty_sym_def
       split: lit.splits if_splits)
  have end_clear: "binder_separators_clear (case_option [] integer_endpoint_tokens l)" for l
    by (cases l; auto simp: binder_separators_clear_def integer_endpoint_tokens_def ty_sym_def split: lit.splits if_splits)
  have clear: "binder_separators_clear (range_pattern_tokens lo kind hi)"
    using end_clear[of lo] end_clear[of hi]
    by (cases kind; simp add: binder_separators_clear_def range_pattern_tokens_def ty_sym_def)
  show ?thesis unfolding comma_pattern_piece_def printed_integer_range_form_def match_rendered_pattern.select_convs
    using clear comma bar by (auto intro: flat_chunk_angle_opaque simp: range_pattern_tokens_def)
qed

private lemma range_pattern_boundary:
  assumes valid: "supported_integer_range lo kind hi"
  shows "binder_pattern_form (printed_integer_range_form lo kind hi)"
proof -
  have lo: "all_opt integer_endpoint lo" and hi: "all_opt integer_endpoint hi"
    using valid unfolding supported_integer_range_def by blast+
  have head: "binder_front (pattern_text initial_symtab (PRange lo kind hi))"
  proof (cases lo)
    case None
    then show ?thesis unfolding printed_integer_range_text optional_endpoint_text_def
      by (cases kind; simp add: binder_front_def)
  next
    case (Some l)
    have endpoint: "integer_endpoint l" using lo unfolding Some by (simp add: all_opt_def)
    obtain c cs where first: "literal_text l = c # cs" "c \<noteq> CHR ''|''" "c \<noteq> CHR ''=''"
      by (rule first_range_endpoint[OF endpoint]; simp)
    show ?thesis unfolding printed_integer_range_text Some
      by (simp add: first optional_endpoint_text_def binder_front_def)
  qed
  have endpoint: "flat_chunk (ty_sym '':'') (case_option [] integer_endpoint_tokens l)" for l
    by (cases l; auto simp: flat_chunk_def integer_endpoint_tokens_def ty_sym_def split: lit.splits if_splits)
  have colon: "opaque_angle_chunk (ty_sym '':'') 0 (range_pattern_tokens lo kind hi)"
    using endpoint[of lo] endpoint[of hi] unfolding range_pattern_tokens_def
    by (intro flat_chunk_angle_opaque; cases kind; simp add: flat_chunk_def list_all_append ty_sym_def)
  have scan: "scans_at_binder_separator (printed_integer_range_steps lo hi)
      (pattern_text initial_symtab (PRange lo kind hi)) (range_pattern_tokens lo kind hi)"
    unfolding scans_at_binder_separator_def
    by (intro allI impI; rule scan_printed_integer_range[OF lo hi]; auto simp: range_boundary_def)
  show ?thesis using head colon scan unfolding binder_pattern_form_def printed_integer_range_form_def by simp
qed

private lemma source_match_pattern_leaf:
  assumes parsed: "read_pattern n tab tokens = Some p"
    and source: "list_all (source_token_valid tab) tokens"
    and not_tuple: "\<And>ps. p \<noteq> PTuple ps" and not_or: "\<And>ps. p \<noteq> POr ps"
    and not_wrapper: "\<not> ((\<exists>m q. p = PRef m q) \<or> (\<exists>m x q. p = PAt m x q))"
    and not_constructor: "\<And>q args. p \<noteq> PCtor q args"
    and not_record: "\<And>q fields rest. p \<noteq> PStruct q fields rest"
    and not_assoc: "\<And>q args i. p \<noteq> PAssocUnit q args i"
  shows "\<exists>f. certified_pattern_piece tab f p"
proof (cases "source_binding_pattern p")
  case True
  obtain f where f: "binding_pattern_valid tab f" "binding_pattern_ast f = p"
    "printed_token_names_known tab (binding_pattern_tokens f)"
    using read_source_binding_pattern[OF parsed source True] by blast
  have bar_reflexive: "ty_same_atom (ty_sym ''|'') (ty_sym ''|'')" by (simp add: ty_sym_def)
  have clear: "binder_separators_clear (binding_pattern_tokens f)"
    using binding_pattern_flat[of "'';''" f] binding_pattern_flat[of "''=''" f] binding_pattern_flat[of "'':''" f]
      binding_pattern_flat[of "''=>''" f]
    by (auto simp: binder_separators_clear_def flat_chunk_def list_all_iff ty_sym_def)
  have piece: "comma_pattern_piece (match_binding_pattern f)"
    using binding_pattern_flat[of "'',''" f] binding_pattern_flat[of "''|''" f] binding_pattern_nonempty[of f] bar_reflexive clear
    unfolding comma_pattern_piece_def match_binding_pattern_def match_rendered_pattern.select_convs
    by (auto intro: flat_chunk_angle_opaque simp: flat_chunk_def list_all_iff)
  have open_head: "\<not> needs_binder_boundary p" using True not_tuple not_wrapper not_constructor not_record not_assoc by (cases p; auto)
  show ?thesis using match_binding_pattern_valid[OF f(1)] f(2,3) piece open_head
    unfolding certified_pattern_piece_def by (intro exI[of _ "match_binding_pattern f"]; simp add: match_binding_pattern_def)
next
  case False
  have variable: "source_binding_pattern p" if "p = PVar m x" for m x
    using source_pattern_is_source_binding[OF parsed[unfolded that]] unfolding that by simp
  from variable False not_tuple not_or not_wrapper not_constructor not_record not_assoc consider
    (Range) lo kind hi where "p = PRange lo kind hi"
  | (Literal) l where "p = PLit l"
    by (cases p; auto)
  then show ?thesis
  proof cases
    case (Range lo kind hi)
    have valid: "supported_integer_range lo kind hi"
      by (rule source_pattern_range_supported[OF parsed[unfolded Range]])
    show ?thesis unfolding certified_pattern_piece_def Range
      using range_pattern_boundary[OF valid] integer_range_form_valid[OF valid] integer_range_form_names_known[OF valid] range_pattern_comma_piece[of lo kind hi]
      by (intro exI[of _ "printed_integer_range_form lo kind hi"]; simp add: printed_integer_range_form_def)
  next
    case (Literal l)
    show ?thesis using read_source_literal_pattern[OF parsed[unfolded Literal] source]
      unfolding Literal certified_pattern_piece_def by simp
  qed
qed

lemma source_match_pattern_witness:
  assumes parsed: "read_pattern n tab tokens = Some p"
    and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>f. certified_pattern_piece tab f p"
  using assms
proof (induction n arbitrary: p tokens)
  case 0
  then show ?case by simp
next
  case (Suc n)
  consider (Associated) q args i where "p = PAssocUnit q args i"
    | (Record) q fs rest where "p = PStruct q fs rest"
    | (Constructor) q args where "p = PCtor q args"
    | (Wrapper) "(\<exists>m q. p = PRef m q) \<or> (\<exists>m x q. p = PAt m x q)"
    | (Alternatives) ps where "p = POr ps"
    | (Tuple) ps where "p = PTuple ps"
    | (Leaf) "\<And>ps. p \<noteq> PTuple ps" "\<And>ps. p \<noteq> POr ps"
        "\<not> ((\<exists>m q. p = PRef m q) \<or> (\<exists>m x q. p = PAt m x q))"
        "\<And>q args. p \<noteq> PCtor q args" "\<And>q fs rest. p \<noteq> PStruct q fs rest"
        "\<And>q args i. p \<noteq> PAssocUnit q args i"
    by (cases p; blast)
  then show ?case
  proof cases
    case (Associated q args i)
    show ?thesis unfolding Associated
    proof (rule certify_source_associated_pattern[OF Suc.prems(1)[unfolded Associated] Suc.prems(2)])
      fix inner
      assume read: "read_pattern n tab inner = Some (PAssocUnit q args i)"
        and source: "list_all (source_token_valid tab) inner"
      show "\<exists>f. certified_pattern_piece tab f (PAssocUnit q args i)"
        by (rule Suc.IH[OF read source])
    qed
  next
    case (Record q fs rest)
    show ?thesis unfolding Record
    proof (rule certify_source_record_pattern[OF Suc.prems(1)[unfolded Record] Suc.prems(2)])
      fix inside
      assume read: "read_pattern n tab inside = Some (PStruct q fs rest)"
        and src: "list_all (source_token_valid tab) inside"
      show "\<exists>f. certified_pattern_piece tab f (PStruct q fs rest)"
        by (rule Suc.IH[OF read src])
    next
      fix input sub
      assume read: "read_pattern n tab input = Some sub"
        and src: "list_all (source_token_valid tab) input"
      show "\<exists>f. certified_pattern_piece tab f sub"
        by (rule Suc.IH[OF read src])
    qed
  next
    case (Constructor q args)
    show ?thesis unfolding Constructor
    proof (rule certify_source_constructor_pattern[OF Suc.prems(1)[unfolded Constructor] Suc.prems(2)])
      fix inside
      assume read: "read_pattern n tab inside = Some (PCtor q args)"
        and src: "list_all (source_token_valid tab) inside"
      show "\<exists>f. certified_pattern_piece tab f (PCtor q args)"
        by (rule Suc.IH[OF read src])
    next
      fix input sub
      assume read: "read_pattern n tab input = Some sub"
        and src: "list_all (source_token_valid tab) input"
      show "\<exists>f. certified_pattern_piece tab f sub"
        by (rule Suc.IH[OF read src])
    qed
  next
    case Wrapper
    show ?thesis
      by (rule certify_source_pattern_wrapper[OF Suc.prems Wrapper Suc.IH])
  next
    case (Alternatives ps)
    from read_or_pattern_origin[OF Suc.prems(1)[unfolded Alternatives]] consider
      (Grouped) ts where "tokens = [Group Round ts]" "read_pattern n tab ts = Some p"
    | (Parsed) "1 < length ps"
        "ty_map_options (read_pattern n tab) (split_delimited (ty_sym ''|'') tokens) = Some ps"
      unfolding Alternatives by blast
    then show ?thesis
    proof cases
      case (Grouped ts)
      have source: "list_all (source_token_valid tab) ts"
        using Suc.prems(2) unfolding Grouped(1) by (simp add: source_token_valid_def list_all_iff)
      show ?thesis by (rule Suc.IH[OF Grouped(2) source])
    next
      case Parsed
      show ?thesis unfolding Alternatives
      proof (rule certify_source_or_members[OF Parsed(2,1) Suc.prems(2)])
        fix us child
        assume us: "list_all (source_token_valid tab) us"
          and child: "read_pattern n tab us = Some child"
        show "\<exists>f. certified_pattern_piece tab f child" by (rule Suc.IH[OF child us])
      qed
    qed
  next
    case (Tuple ps)
    from read_tuple_pattern_origin[OF Suc.prems(1)[unfolded Tuple]] consider
      (Grouped) ts where "tokens = [Group Round ts]" "read_pattern n tab ts = Some p"
    | (Parsed) ts where "tokens = [Group Round ts]" "ty_map_options (read_pattern n tab) (ty_csv ts) = Some ps" "ts \<noteq> []"
      unfolding Tuple by blast
    then show ?thesis
    proof cases
      case (Grouped ts)
      have source: "list_all (source_token_valid tab) ts"
        using Suc.prems(2) unfolding Grouped(1) by (simp add: source_token_valid_def list_all_iff)
      show ?thesis by (rule Suc.IH[OF Grouped(2) source])
    next
      case (Parsed ts)
      have source: "list_all (source_token_valid tab) ts"
        using Suc.prems(2) unfolding Parsed(1) by (simp add: source_token_valid_def list_all_iff)
      have nonempty: "ps \<noteq> []" by (rule nonempty_pattern_components[OF Parsed(2,3)])
      show ?thesis unfolding Tuple
      proof (rule certify_source_tuple_members[OF Parsed(2) source nonempty])
        fix us child
        assume us: "list_all (source_token_valid tab) us"
          and child: "read_pattern n tab us = Some child"
        show "\<exists>f. certified_pattern_piece tab f child" by (rule Suc.IH[OF child us])
      qed
    qed
  next
    case Leaf
    show ?thesis by (rule source_match_pattern_leaf[OF Suc.prems Leaf])
  qed
qed

lemma read_source_match_pattern:
  assumes parsed: "read_pattern n tab tokens = Some p"
    and source: "list_all (source_token_valid tab) tokens"
  obtains f where "match_rendered_pattern_valid tab f" "match_pattern_ast f = p"
    "printed_token_names_known tab (match_pattern_tokens f)"
  using source_match_pattern_witness[OF parsed source] that
  unfolding certified_pattern_piece_def by blast

end

end
