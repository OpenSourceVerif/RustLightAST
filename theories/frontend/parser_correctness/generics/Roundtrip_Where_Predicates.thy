theory Roundtrip_Where_Predicates
  imports Roundtrip_Where_Lifetime_Predicates
begin

datatype where_predicate_form =
    WrittenTypePredicate "type_path_tree \<times> ty \<times> written_bound_form list"
  | WrittenLifetimePredicate "(string \<times> lt)" "(string \<times> lt) list"

context begin

fun where_predicate_valid where
  "where_predicate_valid tab (WrittenTypePredicate f) = where_type_predicate_valid tab f"
| "where_predicate_valid tab (WrittenLifetimePredicate x xs) = lifetime_where_valid tab x xs"

fun where_predicate_tokens where
  "where_predicate_tokens (WrittenTypePredicate f) = where_type_predicate_tokens f"
| "where_predicate_tokens (WrittenLifetimePredicate x xs) = lifetime_where_tokens x xs"

fun where_predicate_text where
  "where_predicate_text (WrittenTypePredicate f) = where_type_predicate_text f"
| "where_predicate_text (WrittenLifetimePredicate x xs) = lifetime_where_text x xs"

fun where_predicate_steps where
  "where_predicate_steps (WrittenTypePredicate f) = where_type_predicate_steps f"
| "where_predicate_steps (WrittenLifetimePredicate x xs) = lifetime_where_steps xs"

fun where_predicate_ast where
  "where_predicate_ast (WrittenTypePredicate f) = where_type_predicate_ast f"
| "where_predicate_ast (WrittenLifetimePredicate x xs) = WLifetime (snd x) (map snd xs)"

lemma where_predicate_has_names:
  assumes "where_predicate_valid tab f"
  shows "printed_token_names_known tab (where_predicate_tokens f)"
  using assms by (cases f; simp add: where_type_predicate_has_names lifetime_where_names)

lemma where_predicate_nonempty: "where_predicate_tokens f \<noteq> []"
  by (cases f; simp add: where_type_predicate_tokens_def lifetime_where_tokens_def)

lemma read_written_where_predicate:
  assumes valid: "where_predicate_valid tab f" and fuel: "2 * weight (where_predicate_tokens f) \<le> n"
  shows "read_where_pred n tab (where_predicate_tokens f) = Some (where_predicate_ast f)"
proof (cases f)
  case (WrittenTypePredicate x)
  have x: "where_type_predicate_valid tab x" using valid unfolding WrittenTypePredicate by simp
  have "2 * weight (where_type_predicate_tokens x) \<le> n"
    using fuel unfolding WrittenTypePredicate by simp
  with read_written_where_type_predicate[OF x] show ?thesis unfolding WrittenTypePredicate by simp
next
  case (WrittenLifetimePredicate x xs)
  with valid show ?thesis using read_lifetime_where_predicate by auto
qed

lemma print_where_predicate:
  assumes "where_predicate_valid tab f"
  shows "predicate_text tab (where_predicate_ast f) = where_predicate_text f"
  using assms by (cases f; simp add: print_where_type_predicate print_lifetime_where_predicate del: predicate_text.simps)

lemma source_where_predicate_form:
  assumes "read_where_pred n tab ts = Some p" "list_all (source_token_valid tab) ts"
  shows "\<exists>f. where_predicate_valid tab f \<and> where_predicate_ast f = p"
  using assms
proof (cases p)
  case (WType t bs)
  obtain x where "where_type_predicate_valid tab x" "where_type_predicate_ast x = p"
    using source_where_type_predicate_form[OF assms(1) WType assms(2)] by blast
  then show ?thesis by (intro exI[of _ "WrittenTypePredicate x"]; simp)
next
  case (WLifetime a as)
  obtain x xs where "lifetime_where_valid tab x xs" "snd x = a" "map snd xs = as"
    using source_lifetime_where_form[OF assms(1)[unfolded WLifetime] assms(2)] by blast
  then show ?thesis unfolding WLifetime by (intro exI[of _ "WrittenLifetimePredicate x xs"]; simp)
qed

lemma where_predicate_width:
  assumes "where_predicate_valid tab f"
  shows "where_predicate_steps f \<le> length (where_predicate_text f)"
  using assms by (cases f; simp add: where_type_predicate_width lifetime_where_width)

lemma where_predicate_valid_before:
  assumes valid: "where_predicate_valid tab f" and ending: "type_prefix_separator c" "c \<noteq> CHR ''>''"
  shows "piece_valid_before c where_predicate_steps where_predicate_text where_predicate_tokens f"
proof (cases f)
  case (WrittenTypePredicate x)
  then have x: "where_type_predicate_valid tab x" using valid by simp
  show ?thesis using where_type_predicate_valid_before[OF x ending]
    unfolding piece_valid_before_def WrittenTypePredicate by simp
next
  case (WrittenLifetimePredicate x xs)
  then have x: "lifetime_where_valid tab x xs" using valid by simp
  have scan: "lexes_piece_before c (lifetime_where_steps xs) (lifetime_where_text x xs) (lifetime_where_tokens x xs)"
    unfolding lexes_piece_before_def
    by (intro allI impI; rule scan_lifetime_where_predicate[OF x]; use ending in \<open>auto simp: type_prefix_separator_def\<close>)
  show ?thesis unfolding piece_valid_before_def WrittenLifetimePredicate where_predicate_steps.simps
      where_predicate_text.simps where_predicate_tokens.simps
    using scan by (auto simp: lifetime_where_text_def lx_space_def)
qed

end

end
