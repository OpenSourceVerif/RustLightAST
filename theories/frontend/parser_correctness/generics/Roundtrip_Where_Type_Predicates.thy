theory Roundtrip_Where_Type_Predicates
  imports Roundtrip_Bare_Generic_Lexer
begin

context begin

definition where_type_predicate_valid where
  "where_type_predicate_valid tab f =
    (type_path_tree_valid tab (fst f) \<and> type_path_tree_ast tab (fst f) = fst (snd f) \<and> snd (snd f) \<noteq> [] \<and> list_all (written_bound_valid tab) (snd (snd f)))"

definition where_type_predicate_ast where
  "where_type_predicate_ast f =
    WType (fst (snd f)) (map written_bound_ast (snd (snd f)))"

definition where_type_predicate_tokens where
  "where_type_predicate_tokens f =
    complete_type_prefix_tokens (type_path_tree_prefix (fst f)) @ ty_sym '':'' # written_bound_list_tokens (snd (snd f))"

definition where_type_predicate_text where
  "where_type_predicate_text f =
    complete_type_prefix_text (type_path_tree_prefix (fst f)) @ '': '' @ written_bound_list_text (snd (snd f))"

definition where_type_predicate_steps where
  "where_type_predicate_steps f =
    complete_type_prefix_steps (type_path_tree_prefix (fst f)) + 2 + written_bound_list_steps (snd (snd f))"

lemma where_type_predicate_has_names:
  assumes valid: "where_type_predicate_valid tab f"
  shows "printed_token_names_known tab (where_type_predicate_tokens f)"
proof -
  have type: "type_path_tree_valid tab (fst f)" and bs: "list_all (written_bound_valid tab) (snd (snd f))"
    using valid unfolding where_type_predicate_valid_def by simp_all
  show ?thesis unfolding where_type_predicate_tokens_def
    using complete_type_prefix_known[OF type_path_tree_names[OF type]] written_bound_list_names[OF bs]
    by (simp add: printed_token_names_known_def list_all_append ty_sym_def)
qed

private lemma type_singleton_not_lifetime:
  assumes read: "whole (read_type n tab) [v] = Some t"
  shows "read_lifetime tab v = None"
proof (cases n)
  case 0
  then show ?thesis using read by (simp add: whole_def)
next
  case (Suc k)
  show ?thesis
  proof (cases v)
    case (Atom l word)
    have not_apo: "hd word \<noteq> CHR 0x27" if "l = NameTok"
      using read that unfolding Suc Atom
      by (auto simp: whole_def Let_def ty_ident_def split: if_splits option.splits prod.splits)
    show ?thesis using read not_apo unfolding Suc Atom
      by (cases l; auto simp: whole_def Let_def split: if_splits option.splits)
  qed simp
qed

lemma read_written_where_type_predicate:
  assumes form: "where_type_predicate_valid tab f"
    and fuel: "2 * weight (where_type_predicate_tokens f) \<le> n"
  shows "read_where_pred n tab (where_type_predicate_tokens f) = Some (where_type_predicate_ast f)"
proof -
  let ?f = "fst f"
  let ?bs = "snd (snd f)"
  let ?ty = "complete_type_prefix_tokens (type_path_tree_prefix ?f)"
  let ?bounds = "written_bound_list_tokens ?bs"
  have type: "type_path_tree_valid tab ?f" and bs: "list_all (written_bound_valid tab) ?bs" "?bs \<noteq> []"
    using form unfolding where_type_predicate_valid_def by simp_all
  have depth: "type_path_tree_depth ?f \<le> n" and budget: "2 * weight ?bounds \<le> n"
    using complete_type_path_tree_weight[OF type] fuel
    by (simp only: where_type_predicate_tokens_def weight_append weight_nil_cons; arith)+
  have lhs: "opaque_angle_chunk (ty_sym '':'') 0 ?ty"
    by (rule zero_angle_span_opaque[OF complete_type_path_tree_span]; simp)
  have rhs: "opaque_angle_chunk (ty_sym '':'') 0 ?bounds"
    by (rule zero_angle_span_opaque[OF written_bound_list_span]; simp)
  have split: "ty_parts (ty_sym '':'') (?ty @ ty_sym '':'' # ?bounds) = [?ty,?bounds]"
    using split_angle_joined_parts[of "ty_sym '':''" "[?ty,?bounds]"] lhs rhs by (simp add: ty_sym_def)
  have read: "whole (read_type n tab) ?ty = Some (type_path_tree_ast tab ?f)"
    by (rule read_complete_type_path_tree[OF type depth])
  have bounds: "read_bounds n tab ?bounds = Some (map written_bound_ast ?bs)"
    by (rule read_written_bound_list[OF bs budget])
  let ?result = "Some (WType (type_path_tree_ast tab ?f) (map written_bound_ast ?bs))"
  let ?tail = "whole (read_type n tab) ?ty \<bind> (\<lambda>t. map_option (WType t) (read_bounds n tab ?bounds))"
  let ?parse = "case ?ty of [v] \<Rightarrow> (case read_lifetime tab v of
        Some l \<Rightarrow> map_option (WLifetime l)
          (ty_map_options (\<lambda>part. case part of [x] \<Rightarrow> read_lifetime tab x | _ \<Rightarrow> None)
             (ty_parts (ty_sym ''+'') ?bounds))
      | None \<Rightarrow> ?tail)
     | _ \<Rightarrow> ?tail"
  have read: "?parse = ?result"
  proof (cases "\<exists>v. ?ty = [v]")
    case True
    then obtain v where v: "?ty = [v]" by blast
    have l: "read_lifetime tab v = None" by (rule type_singleton_not_lifetime[OF read[unfolded v]])
    show ?thesis using read bounds by (simp only: v list.case l option.case Option.bind.simps option.map)
  next
    case False
    show ?thesis using read bounds False
      by (cases ?ty; auto split: list.splits simp: Option.bind_eq_Some_conv)
  qed
  have eq: "type_path_tree_ast tab (fst f) = fst (snd f)" using form by (simp add: where_type_predicate_valid_def)
  show ?thesis unfolding where_type_predicate_ast_def where_type_predicate_tokens_def read_where_pred_def split eq[symmetric]
    by (simp only: list.case read)
qed

lemma print_where_type_predicate:
  assumes valid: "where_type_predicate_valid tab f"
  shows "predicate_text tab (where_type_predicate_ast f) = where_type_predicate_text f"
proof -
  have ty: "type_path_tree_valid tab (fst f)" and eq: "type_path_tree_ast tab (fst f) = fst (snd f)"
    and bounds: "list_all (written_bound_valid tab) (snd (snd f))"
    using valid by (simp_all add: where_type_predicate_valid_def)
  show ?thesis using print_type_path_tree[OF ty, unfolded eq] print_written_bound_list[OF bounds]
    unfolding where_type_predicate_ast_def where_type_predicate_text_def by simp
qed

private lemma read_bounds_nonempty:
  "read_bounds n tab ts = Some bs \<Longrightarrow> bs \<noteq> []"
proof -
  assume read: "read_bounds n tab ts = Some bs"
  have "ty_split_aux sep level acc ts \<noteq> []" for sep level acc
    by (induction ts arbitrary: level acc; simp add: Let_def split: if_splits prod.splits)
  then have parts: "ty_parts (ty_sym ''+'') ts \<noteq> []" by (simp add: ty_parts_def)
  show ?thesis using parts read unfolding read_bounds_def by (cases "ty_parts (ty_sym ''+'') ts"; auto split: option.splits simp: map_option_eq_Some)
qed

lemma source_where_type_predicate_form:
  assumes read: "read_where_pred n tab ts = Some p" and p: "p = WType t bs"
    and source: "list_all (source_token_valid tab) ts"
  shows "\<exists>f. where_type_predicate_valid tab f \<and> where_type_predicate_ast f = p"
proof -
  obtain left right where parts: "ty_parts (ty_sym '':'') ts = [left,right]"
    using read unfolding read_where_pred_def
    by (cases "ty_parts (ty_sym '':'') ts"; auto split: list.splits)
  have parsed: "whole (read_type n tab) left = Some t" "read_bounds n tab right = Some bs"
    using read unfolding read_where_pred_def parts p
    by (cases left; auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: list.splits option.splits)+
  have left_right: "list_all (source_token_valid tab) left" "list_all (source_token_valid tab) right"
    using ty_split_keeps_tokens[OF source, of "[]" "ty_sym '':''" 0]
    by (simp_all add: parts[unfolded ty_parts_def])
  have parsed_type: "read_type n tab left = Some (t,[])"
    using parsed(1) unfolding whole_def by (cases "read_type n tab left"; auto split: prod.splits list.splits)
  obtain ty where ty: "type_path_tree_valid tab ty" "type_path_tree_ast tab ty = t"
    using read_source_generic_path_tree[OF parsed_type left_right(1)] by blast
  obtain bounds where bounds: "list_all (written_bound_valid tab) bounds" "map written_bound_ast bounds = bs"
    using read_source_written_bound_list[OF parsed(2) left_right(2)] by blast
  have nonempty: "bounds \<noteq> []" using read_bounds_nonempty[OF parsed(2)] bounds(2) by auto
  show ?thesis using ty bounds nonempty unfolding p
    by (intro exI[of _ "(ty,t,bounds)"]; simp add: where_type_predicate_valid_def where_type_predicate_ast_def)
qed

lemma scan_where_type_predicate:
  assumes valid: "where_type_predicate_valid tab f" and sep: "type_prefix_separator c" "c \<noteq> CHR ''>''"
  shows "lx_scan (where_type_predicate_steps f + n) (where_type_predicate_text f @ c # rest) a st =
      lx_scan n (c # rest) (rev (where_type_predicate_tokens f) @ a) st"
proof -
  let ?ty = "type_path_tree_prefix (fst f)"
  let ?bs = "snd (snd f)"
  let ?txt = "written_bound_list_text ?bs"
  let ?ts = "written_bound_list_tokens ?bs"
  let ?n = "written_bound_list_steps ?bs + n"
  let ?acc = "rev (complete_type_prefix_tokens ?ty) @ a"
  have ty: "type_path_tree_valid tab (fst f)" and bs: "list_all (written_bound_valid tab) ?bs" "?bs \<noteq> []"
    using valid unfolding where_type_predicate_valid_def by simp_all
  have lhs: "type_prefix_lexes ?ty" using type_path_tree_lexes[OF ty] by simp
  have colon: "type_prefix_separator (CHR '':'')" "CHR '':'' \<noteq> CHR ''>''"
    by (simp_all add: type_prefix_separator_def)
  have head: "lx_scan (complete_type_prefix_steps ?ty + Suc (Suc ?n))
    (complete_type_prefix_text ?ty @ '': '' @ ?txt @ c # rest) a st =
    lx_scan (Suc (Suc ?n)) ('': '' @ ?txt @ c # rest) ?acc st"
    using scan_complete_type_prefix[OF lhs colon, of "Suc (Suc ?n)" "CHR '' '' # ?txt @ c # rest" a st]
    by (simp only: append_Cons append_Nil append_assoc)
  obtain d ds where t: "?txt = d # ds" and d: "\<not> lx_space d" by (rule written_bound_list_start[OF bs])
  have gap: "lx_scan (Suc (Suc ?n)) ('': '' @ ?txt @ c # rest) ?acc st =
      lx_scan ?n (?txt @ c # rest) (ty_sym '':'' # ?acc) st"
    unfolding t using scan_generic_parameter_colon[OF d, of ?n "ds @ c # rest" ?acc st]
    by (simp only: append_Cons append_Nil)
  have tail: "lx_scan ?n (?txt @ c # rest) (ty_sym '':'' # ?acc) st =
      lx_scan n (c # rest) (rev ?ts @ ty_sym '':'' # ?acc) st"
    by (rule scan_written_bound_list[OF bs(1) sep])
  show ?thesis using trans[OF head trans[OF gap tail]]
    unfolding where_type_predicate_steps_def where_type_predicate_text_def where_type_predicate_tokens_def
    by (simp add: add.assoc append_assoc del: lx_scan.simps)
qed

lemma where_type_predicate_width:
  assumes valid: "where_type_predicate_valid tab f"
  shows "where_type_predicate_steps f \<le> length (where_type_predicate_text f)"
proof -
  have ty: "type_path_tree_valid tab (fst f)" and bs: "list_all (written_bound_valid tab) (snd (snd f))"
    using valid unfolding where_type_predicate_valid_def by simp_all
  show ?thesis using complete_type_path_tree_width[OF ty] written_bound_list_width[OF bs]
    unfolding where_type_predicate_steps_def where_type_predicate_text_def by simp
qed

lemma where_type_predicate_valid_before:
  assumes valid: "where_type_predicate_valid tab f" and ending: "type_prefix_separator c" "c \<noteq> CHR ''>''"
  shows "piece_valid_before c where_type_predicate_steps where_type_predicate_text where_type_predicate_tokens f"
proof -
  have lex: "lexes_piece_before c (where_type_predicate_steps f) (where_type_predicate_text f) (where_type_predicate_tokens f)"
    unfolding lexes_piece_before_def
    by (intro allI impI; rule scan_where_type_predicate[OF valid]; use ending in \<open>auto simp: type_prefix_separator_def\<close>)
  have ty: "type_path_tree_valid tab (fst f)" using valid unfolding where_type_predicate_valid_def by simp
  obtain d ds where front: "complete_type_prefix_text (type_path_tree_prefix (fst f)) = d # ds" "\<not> lx_space d"
    using type_path_tree_character_start[OF ty] by blast
  show ?thesis using lex front unfolding piece_valid_before_def where_type_predicate_text_def by auto
qed


end

end
