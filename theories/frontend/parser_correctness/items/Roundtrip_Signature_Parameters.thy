theory Roundtrip_Signature_Parameters
  imports Roundtrip_Or_Patterns
begin

context begin

private lemma signature_pattern_forms:
  assumes read: "read_pattern n tab tokens = Some p"
  shows "source_parameter_head p \<or> (needs_binder_boundary p \<or> is_or_pattern p)"
proof (cases p)
  case (PVar m x)
  show ?thesis using source_pattern_is_source_binding[OF read[unfolded PVar]] by (simp add: PVar)
qed auto

private lemma nested_binder_boundary:
  assumes valid: "match_rendered_pattern_valid tab f"
    and piece: "comma_pattern_piece f"
    and ready: "is_or_pattern (match_pattern_ast f) \<or> binder_pattern_form f"
  shows "binder_front (nested_pattern_text f) \<and>
    binder_separators_clear (nested_pattern_tokens f) \<and>
    opaque_angle_chunk (ty_sym '':'') 0 (nested_pattern_tokens f) \<and>
    scans_at_binder_separator (nested_pattern_steps f) (nested_pattern_text f) (nested_pattern_tokens f)"
proof (cases "is_or_pattern (match_pattern_ast f)")
  case False
  with ready piece show ?thesis
    by (simp add: comma_pattern_piece_def binder_pattern_form_def nested_pattern_tokens_def nested_pattern_text_def nested_pattern_steps_def)
next
  case True
  have child: "scans_as (match_pattern_steps f) (match_pattern_text f) (match_pattern_tokens f)"
    using valid unfolding match_rendered_pattern_valid_def by blast
  show ?thesis using closed_scan_binder[OF scan_round_closed_piece[OF child]]
    by (simp add: True nested_pattern_tokens_def nested_pattern_text_def nested_pattern_steps_def
        parens_def enclosure_def opaque_angle_chunk_def binder_front_def binder_separators_clear_def ty_sym_def)
qed

lemma read_source_signature_pattern:
  assumes read: "read_pattern n tab tokens = Some p"
    and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>b. binder_valid tab b \<and> binder_pattern b = p \<and>
    printed_token_names_known tab (binder_tokens b)"
  using signature_pattern_forms[OF read]
proof
  assume simple: "source_parameter_head p"
  obtain h where h: "parameter_head_valid tab h" "parameter_pattern h = p"
    "printed_token_names_known tab (parameter_head_tokens h)"
    using read_source_parameter_head[OF read source simple] by blast
  show ?thesis using h by (intro exI[of _ "SimpleBinder h"]; simp)
next
  assume supported: "needs_binder_boundary p \<or> is_or_pattern p"
  obtain f where valid: "match_rendered_pattern_valid tab f" and ast: "match_pattern_ast f = p"
    and known: "printed_token_names_known tab (match_pattern_tokens f)"
    and comma: "comma_pattern_piece f"
    and ready: "is_or_pattern (match_pattern_ast f) \<or> binder_pattern_form f"
    using source_match_pattern_witness[OF read source] supported
    unfolding certified_pattern_piece_def by blast
  let ?b = "PatternBinder p (nested_pattern_text f) (nested_pattern_tokens f) (nested_pattern_steps f)"
  have replay: "read_pattern k tab (nested_pattern_tokens f) = Some p"
    if "2 * weight (nested_pattern_tokens f) + 1 \<le> k" for k
    using nested_pattern_read[OF valid comma that] unfolding ast .
  have piece: "nested_pattern_tokens f \<noteq> [] \<and> ty_sym ''|'' \<notin> set (nested_pattern_tokens f)"
    using comma unfolding nested_pattern_tokens_def comma_pattern_piece_def
    by (cases "is_or_pattern (match_pattern_ast f)"; simp add: ty_sym_def)
  have ok: "binder_valid tab ?b"
    using nested_binder_boundary[OF valid comma ready] nested_pattern_print[OF valid, unfolded ast]
      nested_pattern_steps_bound[OF valid] nested_pattern_start[OF valid] nested_pattern_comma[OF comma]
      replay piece nested_pattern_scan[OF valid] unfolding binder_valid.simps scans_at_binder_separator_def by blast
  show ?thesis using ok nested_pattern_known[OF known] by (intro exI[of _ ?b]; simp)
qed

lemma read_source_parameter_form:
  assumes read: "read_param n tab ts = Some target"
    and source: "list_all (source_token_valid tab) ts"
  shows "\<exists>f. parameter_valid tab f \<and> parameter_ast f = target \<and>
    printed_token_names_known tab (parameter_tokens f)"
proof -
  obtain p ty where target: "target = (p,ty)" by (cases target; auto)
  obtain lhs rhs where parts: "ty_parts (ty_sym '':'') ts = [lhs,rhs]"
    and pattern: "read_pattern n tab lhs = Some p" and type: "whole (read_type n tab) rhs = Some ty"
    using read unfolding read_param_def target
    by (cases "ty_parts (ty_sym '':'') ts"; auto simp: Option.bind_eq_Some_conv split: list.splits)
  have each: "list_all (list_all (source_token_valid tab)) (ty_parts (ty_sym '':'') ts)"
    unfolding ty_parts_def by (rule ty_split_keeps_tokens[OF source]; simp)
  have inputs: "list_all (source_token_valid tab) lhs" "list_all (source_token_valid tab) rhs"
    using each unfolding parts by simp_all
  obtain h where h: "binder_valid tab h" "binder_pattern h = p"
    "printed_token_names_known tab (binder_tokens h)"
    using read_source_signature_pattern[OF pattern inputs(1)] by blast
  have parse: "read_type n tab rhs = Some (ty,[])"
    using type unfolding whole_def by (auto split: option.splits prod.splits list.splits)
  obtain f where f: "compound_type_valid tab f" "compound_type_ast f = ty"
    using read_source_compound_type[OF parse inputs(2)] by blast
  show ?thesis
    using h f compound_type_names_known[OF f(1)] unfolding target
    by (intro exI[of _ "(h,f)"]; simp add: parameter_valid_def parameter_ast_def parameter_tokens_def
         printed_token_names_known_def list_all_append ty_sym_def)
qed

lemma read_source_parameter_list:
  assumes read: "ty_map_options (read_param n tab) (ty_csv body) = Some args"
    and source: "list_all (source_token_valid tab) body"
  shows "\<exists>ps. list_all (\<lambda>p. parameter_valid tab p \<and> printed_token_names_known tab (parameter_tokens p)) ps \<and>
    map parameter_ast ps = args"
proof (rule reader_list_images[OF read ty_csv_keeps_tokens[OF source]])
  fix ts target
  assume source: "list_all (source_token_valid tab) ts"
    and read: "read_param n tab ts = Some target"
  show "\<exists>f. (parameter_valid tab f \<and> printed_token_names_known tab (parameter_tokens f)) \<and> parameter_ast f = target"
    using read_source_parameter_form[OF read source] by blast
qed

end

end
