theory Roundtrip_Where_Type_Clauses
  imports Roundtrip_Where_Predicates
begin

context begin

private lemma closing_type_tokens_are_header:
  "list_all (Not \<circ> header_end) (closing_angle_tokens n)"
  by (induction n rule: closing_angle_tokens.induct; simp add: ty_sym_def)

private lemma type_prefix_join_keeps_header:
  assumes "list_all (\<lambda>f. list_all (Not \<circ> header_end) (type_prefix_tokens f)) fs"
  shows "list_all (Not \<circ> header_end) (type_prefix_tokens (join_type_prefixes fs))"
  using assms by (induction fs; simp add: Let_def complete_type_prefix_tokens_def list_all_append
      closing_type_tokens_are_header ty_sym_def split: if_splits)

private lemma plain_path_tokens_are_header:
  "list_all (Not \<circ> header_end) (plain_type_tokens p)"
proof -
  have word: "list_all (Not \<circ> header_end) (written_path_tokens xs)" for xs
    by (induction xs; auto simp: ty_sym_def split: if_splits)
  show ?thesis by (cases p; simp add: word ty_sym_def)
qed

private lemma path_tree_tokens_are_header:
  "list_all (Not \<circ> header_end) (type_prefix_tokens (type_path_tree_prefix f))"
proof (induction f)
  case (SquareTypeTree len child)
  show ?case by (cases len; simp)
next
  case (CallableTypeTree fs ret)
  show ?case using CallableTypeTree.IH(2) by (simp add: callable_type_prefix_def token_name_def ty_sym_def)
next
  case (ReferenceTypeTree count l m child)
  have amps: "list_all (Not \<circ> header_end) (reference_ampersands n)" for n
    by (induction n rule: reference_ampersands.induct; simp add: ty_sym_def)
  show ?case using ReferenceTypeTree.IH amps[of "Suc count", unfolded comp_def]
    by (cases l; cases m; simp add: reference_run_prefix_def reference_lifetime_tokens_def list_all_append split: prod.splits)
next
  case (TupleTypeTree fs)
  show ?case by (simp add: tuple_type_prefix_def)
next
  case NeverTypeTree
  show ?case by (simp add: ty_sym_def)
next
  case UnitTypeTree
  show ?case by simp
next
  case InferredTypeTree
  show ?case by simp
next
  case (TypePathTree p fs)
  have rest: "list_all (\<lambda>f. list_all (Not \<circ> header_end) (type_prefix_tokens f)) (map type_path_tree_prefix fs)"
    using TypePathTree.IH by (simp add: list_all_iff)
  show ?case using type_prefix_join_keeps_header[OF rest, unfolded comp_def] plain_path_tokens_are_header[of p, unfolded comp_def]
    by (cases "fs = []"; simp add: type_path_prefix_def generic_type_path_prefix_def Let_def list_all_append ty_sym_def)
qed

private lemma complete_tree_header:
  "list_all (Not \<circ> header_end) (complete_type_prefix_tokens (type_path_tree_prefix f))"
  unfolding complete_type_prefix_tokens_def
  by (simp add: list_all_append path_tree_tokens_are_header closing_type_tokens_are_header)

lemma bound_list_tokens_are_header:
  "list_all (Not \<circ> header_end) (written_bound_list_tokens fs)"
proof -
  have each: "list_all (Not \<circ> header_end) (written_bound_tokens f)" for f
    by (cases f; simp only: written_bound_tokens.simps plain_path_tokens_are_header complete_tree_header; simp)
  show ?thesis unfolding written_bound_list_tokens_def
    by (induction fs; simp add: list_all_append each[unfolded comp_def] ty_sym_def)
qed

private lemma where_type_predicate_tokens_are_header:
  "list_all (Not \<circ> header_end) (where_type_predicate_tokens f)"
  unfolding where_type_predicate_tokens_def complete_type_prefix_tokens_def
  by (simp add: list_all_append path_tree_tokens_are_header closing_type_tokens_are_header
        bound_list_tokens_are_header ty_sym_def)

private lemma where_predicate_tokens_are_header:
  "list_all (Not \<circ> header_end) (where_predicate_tokens f)"
  by (cases f; simp add: where_type_predicate_tokens_are_header lifetime_where_header)

definition where_body_tokens where
  "where_body_tokens fs = join_tokens (ty_sym '','') (map where_predicate_tokens fs)"

definition where_clause_tokens where
  "where_clause_tokens fs =
    (if fs = [] then [] else token_name ''where'' # where_body_tokens fs)"

definition where_clause_text where
  "where_clause_text fs =
    (if fs = [] then [] else '' where '' @ comma_join (map where_predicate_text fs))"

definition where_clause_steps where
  "where_clause_steps fs =
    (if fs = [] then 0 else 3 + comma_list_steps where_predicate_steps fs)"

definition where_clause_boundary where
  "where_clause_boundary ts = (ts = [] \<or> header_end (hd ts))"

lemma empty_printed_where_clause [simp]:
  "where_clause_tokens [] = []" "where_clause_text [] = []" "where_clause_steps [] = 0"
  by (simp_all add: where_clause_tokens_def where_clause_text_def where_clause_steps_def)

private lemma where_clause_body_is_header:
  "list_all (Not \<circ> header_end) (where_body_tokens fs)"
  unfolding where_body_tokens_def
  by (induction fs; simp add: list_all_append where_predicate_tokens_are_header[unfolded comp_def] ty_sym_def)

private lemma printed_where_type_predicate_opaque:
  "opaque_angle_chunk (ty_sym '','') 0 (where_type_predicate_tokens f)"
proof -
  have first: "opaque_angle_chunk (ty_sym '','') 0
      (complete_type_prefix_tokens (type_path_tree_prefix (fst f)))"
    by (rule zero_angle_span_opaque[OF complete_type_path_tree_span]; simp)
  have sep: "opaque_angle_chunk (ty_sym '','') 0 [ty_sym '':'']"
    by (rule opaque_angle_chunk_with_atom; simp add: ty_sym_def)
  have rest: "opaque_angle_chunk (ty_sym '','') 0 (written_bound_list_tokens (snd (snd f)))"
    by (rule zero_angle_span_opaque[OF written_bound_list_span]; simp)
  show ?thesis unfolding where_type_predicate_tokens_def
    using opaque_angle_chunk_append[OF first opaque_angle_chunk_append[OF sep rest]] by simp
qed

private lemma printed_where_predicate_opaque:
  "opaque_angle_chunk (ty_sym '','') 0 (where_predicate_tokens f)"
  by (cases f; simp add: printed_where_type_predicate_opaque lifetime_where_opaque)

lemma read_where_clause:
  assumes valid: "list_all (where_predicate_valid tab) fs"
    and fuel: "2 * weight (where_clause_tokens fs) \<le> n"
    and stop_at: "where_clause_boundary rest"
  shows "read_where n tab (where_clause_tokens fs @ rest) =
    Some (map where_predicate_ast fs,rest)"
proof (cases fs)
  case Nil
  have same: "ty_same_atom (token_name ''where'') t \<Longrightarrow> t = token_name ''where''" for t
    by (cases t; simp add: token_name_def)
  have end_at: "\<not> ty_starts (token_name ''where'') rest"
    using stop_at unfolding where_clause_boundary_def
    by (cases rest; auto dest!: same[unfolded token_name_def] simp: token_name_def)
  show ?thesis unfolding Nil by (simp add: read_where_def end_at)
next
  case (Cons f more)
  have nonempty: "fs \<noteq> []" by (simp add: Cons)
  let ?body = "where_body_tokens fs"
  have start: "where_clause_tokens fs = token_name ''where'' # ?body"
    using nonempty by (simp add: where_clause_tokens_def)
  have "takeWhile (Not \<circ> header_end) rest = [] \<and> dropWhile (Not \<circ> header_end) rest = rest"
    using stop_at unfolding where_clause_boundary_def by (cases rest; simp_all)
  then have stop: "takeWhile (Not \<circ> header_end) rest = []" "dropWhile (Not \<circ> header_end) rest = rest" by simp_all
  have split: "takeWhile (Not \<circ> header_end) (?body @ rest) = ?body"
    "dropWhile (Not \<circ> header_end) (?body @ rest) = rest"
    using where_clause_body_is_header[of fs] stop by (auto simp: takeWhile_append dropWhile_append list_all_iff comp_def)
  have form: "list_all (\<lambda>t. t \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 t)
       (map where_predicate_tokens fs)"
    using printed_where_predicate_opaque
    by (auto simp: list_all_iff where_predicate_nonempty)
  have comma: "ty_csv ?body = map where_predicate_tokens fs"
    unfolding where_body_tokens_def by (rule csv_of_angle_chunks[OF form])
  have all: "list_all (\<lambda>f. read_where_pred n tab (where_predicate_tokens f) = Some (where_predicate_ast f)) fs"
    unfolding list_all_iff
  proof (intro ballI)
    fix f assume member: "f \<in> set fs"
    have f: "where_predicate_valid tab f" using valid member by (simp add: list_all_iff)
    have present: "where_predicate_tokens f \<in> set (map where_predicate_tokens fs)" using member by simp
    have size: "weight (where_predicate_tokens f) \<le> weight ?body"
      unfolding where_body_tokens_def by (rule weight_join_contains[OF present])
    have budget: "2 * weight (where_predicate_tokens f) \<le> n"
      using size fuel unfolding start weight_nil_cons by arith
    show "read_where_pred n tab (where_predicate_tokens f) = Some (where_predicate_ast f)"
      by (rule read_written_where_predicate[OF f budget])
  qed
  have read: "ty_map_options (read_where_pred n tab) (ty_csv ?body) = Some (map where_predicate_ast fs)"
    unfolding comma by (rule read_complete_list[where reader="read_where_pred n tab" and encode=where_predicate_tokens
         and expected=where_predicate_ast, OF all])
  show ?thesis unfolding start read_where_def
    by (simp add: token_name_def Let_def split read nonempty)
qed

lemma print_where_clause:
  assumes "list_all (where_predicate_valid tab) fs"
  shows "where_text tab (map where_predicate_ast fs) = where_clause_text fs"
proof -
  have words: "map (predicate_text tab \<circ> where_predicate_ast) fs = map where_predicate_text fs"
    using assms by (intro map_cong[OF refl]; auto simp: list_all_iff intro: print_where_predicate)
  show ?thesis unfolding where_text_def where_clause_text_def map_map words by simp
qed

lemma read_source_where_clause:
  assumes read: "read_where n tab tokens = Some (preds,rest)"
    and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>fs. list_all (where_predicate_valid tab) fs \<and> map where_predicate_ast fs = preds \<and>
    printed_token_names_known tab (where_clause_tokens fs) \<and> list_all (source_token_valid tab) rest"
proof (cases "ty_starts (token_name ''where'') tokens")
  case False
  show ?thesis using read source False
    by (intro exI[of _ "[]"]; simp add: read_where_def printed_token_names_known_def)
next
  case True
  have same: "ty_same_atom (token_name ''where'') t \<Longrightarrow> t = token_name ''where''" for t
    by (cases t; simp add: token_name_def)
  obtain input where input: "tokens = token_name ''where'' # input" using True by (cases tokens; auto dest: same)
  let ?body = "takeWhile (Not \<circ> header_end) input"
  have read: "ty_map_options (read_where_pred n tab) (ty_csv ?body) = Some preds"
    and rest: "rest = dropWhile (Not \<circ> header_end) input"
    using read True unfolding read_where_def input
    by (auto simp: Let_def Option.bind_eq_Some_conv split: if_splits)
  have data: "list_all (source_token_valid tab) input" and key: "source_token_valid tab (token_name ''where'')"
    using source unfolding input by simp_all
  have body: "list_all (source_token_valid tab) ?body" and rest: "list_all (source_token_valid tab) rest"
    using data unfolding rest by (auto simp: list_all_iff dest: set_takeWhileD set_dropWhileD)
  have "\<exists>fs. list_all (where_predicate_valid tab) fs \<and> map where_predicate_ast fs = preds"
    by (rule reader_list_images[OF read ty_csv_keeps_tokens[OF body]];
        rule source_where_predicate_form; assumption)
  then obtain fs where fs: "list_all (where_predicate_valid tab) fs" "map where_predicate_ast fs = preds" by blast
  have printed: "printed_token_names_known tab (where_body_tokens fs)"
    using fs(1) unfolding where_body_tokens_def
  proof (induction fs)
    case Nil
    show ?case by (simp add: printed_token_names_known_def)
  next
    case (Cons f fs)
    have f: "where_predicate_valid tab f" and fs: "list_all (where_predicate_valid tab) fs"
      using Cons.prems by simp_all
    show ?case using where_predicate_has_names[OF f] Cons.IH[OF fs]
      by (cases fs; simp add: printed_token_names_known_def list_all_append ty_sym_def)
  qed
  have names: "printed_token_names_known tab (where_clause_tokens fs)"
    using printed key by (cases fs; simp add: where_clause_tokens_def printed_token_names_known_def
        token_name_def source_token_valid_def)
  show ?thesis using fs names rest by blast
qed

lemma where_clause_width:
  assumes valid: "list_all (where_predicate_valid tab) fs"
  shows "where_clause_steps fs \<le> length (where_clause_text fs)"
proof -
  have widths: "list_all (\<lambda>f. where_predicate_steps f \<le> length (where_predicate_text f)) fs"
    using valid by (auto simp: list_all_iff intro: where_predicate_width)
  show ?thesis using comma_list_fuel[OF widths] unfolding where_clause_steps_def where_clause_text_def
    by (cases "fs = []"; simp)
qed

lemma scan_where_clause:
  assumes valid: "list_all (where_predicate_valid tab) fs" and boundary: "type_prefix_separator c" "c \<noteq> CHR ''>''"
  shows "lx_scan (where_clause_steps fs + n) (where_clause_text fs @ c # rest) a st =
    lx_scan n (c # rest) (rev (where_clause_tokens fs) @ a) st"
proof (cases "fs = []")
  case True
  then show ?thesis by (simp del: lx_scan.simps)
next
  case False
  let ?text = "comma_join (map where_predicate_text fs)"
  let ?cost = "comma_list_steps where_predicate_steps fs + n"
  let ?after = "?text @ c # rest"
  let ?acc = "token_name ''where'' # a"
  have parts: "list_all (piece_valid_before c where_predicate_steps where_predicate_text where_predicate_tokens) fs"
    using valid by (auto simp: list_all_iff intro: where_predicate_valid_before[OF _ boundary])
  obtain f more where fs: "fs = f # more" using False by (cases fs; auto)
  have head: "piece_valid_before c where_predicate_steps where_predicate_text where_predicate_tokens f"
    using parts unfolding fs by simp
  obtain d ds where f: "where_predicate_text f = d # ds" and d: "\<not> lx_space d"
    using head unfolding piece_valid_before_def by blast
  obtain suffix where text_start: "?text = d # suffix"
    unfolding fs using f by (cases more; auto simp: comma_join_def)
  have scanned: "lx_scan ?cost ?after ?acc st =
    lx_scan n (c # rest) (rev (where_body_tokens fs) @ ?acc) st"
    unfolding where_body_tokens_def by (rule scan_comma_list_before[OF parts])
  have word: "printed_identifier ''where''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have space: "CHR '' '' = CHR ''('' \<or> CHR '' '' = CHR '' '' \<or> CHR '' '' = CHR '')'' \<or> CHR '' '' = CHR '';'' \<or>
         CHR '' '' = CHR '','' \<or> CHR '' '' = CHR '':''" by simp
  have w: "\<not> lx_space (CHR ''w'')" by (simp add: lx_space_def)
  have leading: "lx_scan (Suc (Suc (Suc ?cost))) ('' where '' @ ?after) a st =
    lx_scan (Suc (Suc ?cost)) (''where '' @ ?after) a st"
    by (simp only: append_Cons append_Nil scan_space[OF w])
  have key: "lx_scan (Suc (Suc ?cost)) (''where '' @ ?after) a st =
    lx_scan (Suc ?cost) (CHR '' '' # ?after) ?acc st"
    using scan_printed_identifier[OF word space, of "Suc ?cost" ?after a st]
    by (simp only: append_Cons append_Nil token_name_def)
  have gap: "lx_scan (Suc ?cost) (CHR '' '' # ?after) ?acc st = lx_scan ?cost ?after ?acc st"
    unfolding text_start by (simp only: append_Cons scan_space[OF d])
  show ?thesis using trans[OF leading trans[OF key trans[OF gap scanned]]]
    unfolding where_clause_steps_def where_clause_text_def where_clause_tokens_def
    by (simp add: False add.assoc numeral_eq_Suc append_assoc del: lx_scan.simps)
qed

end

end
