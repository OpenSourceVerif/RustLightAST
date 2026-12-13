theory Roundtrip_Where_Lifetime_Predicates
  imports Roundtrip_Where_Type_Predicates
begin

context begin

definition lifetime_where_bounds where
  "lifetime_where_bounds xs = map (\<lambda>(s,a). WrittenLifetimeBound s a) xs"

definition lifetime_where_token where
  "lifetime_where_token x = Atom NameTok (CHR 0x27 # fst x)"

definition lifetime_where_tokens where
  "lifetime_where_tokens x xs =
    lifetime_where_token x # ty_sym '':'' # written_bound_list_tokens (lifetime_where_bounds xs)"

definition lifetime_where_text where
  "lifetime_where_text x xs =
    CHR 0x27 # fst x @ '': '' @ written_bound_list_text (lifetime_where_bounds xs)"

definition lifetime_where_steps where
  "lifetime_where_steps xs = 3 + written_bound_list_steps (lifetime_where_bounds xs)"

definition lifetime_where_valid where
  "lifetime_where_valid tab x xs =
    (reference_lifetime_valid tab (Some x) \<and> xs \<noteq> [] \<and>
      list_all (\<lambda>l. reference_lifetime_valid tab (Some l)) xs)"

private lemma lifetime_where_bound_forms:
  assumes "list_all (\<lambda>l. reference_lifetime_valid tab (Some l)) xs"
  shows "list_all (written_bound_valid tab) (lifetime_where_bounds xs)"
  using assms by (induction xs; auto simp: lifetime_where_bounds_def split: prod.splits)

private lemma lifetime_where_head:
  assumes "reference_lifetime_valid tab (Some x)"
  shows "read_lifetime tab (lifetime_where_token x) = Some (snd x)"
  using assms by (cases x; simp add: reference_lifetime_valid_def lifetime_where_token_def)

private lemma lifetime_where_bound_tokens:
  "map written_bound_tokens (lifetime_where_bounds xs) = map (\<lambda>x. [lifetime_where_token x]) xs"
  unfolding lifetime_where_bounds_def map_map by (intro map_cong[OF refl]) (auto simp: lifetime_where_token_def split: prod.splits)

private lemma lifetime_where_splittable:
  "flat_chunk (ty_sym sep) (lifetime_where_tokens x xs)" if "sep \<noteq> ''+''" "sep \<noteq> '':''"
proof -
  have "flat_chunk (ty_sym sep) (written_bound_list_tokens (lifetime_where_bounds xs))"
    using that unfolding written_bound_list_tokens_def lifetime_where_bound_tokens
    by (induction xs; auto simp: flat_chunk_def lifetime_where_token_def ty_sym_def list_all_append)
  then show ?thesis using that(2) unfolding lifetime_where_tokens_def
    by (auto simp: flat_chunk_def lifetime_where_token_def ty_sym_def)
qed

lemma lifetime_where_opaque:
  "opaque_angle_chunk (ty_sym '','') 0 (lifetime_where_tokens x xs)"
  by (rule flat_chunk_angle_opaque[OF lifetime_where_splittable]; simp)

lemma lifetime_where_header:
  "list_all (Not \<circ> header_end) (lifetime_where_tokens x xs)"
proof -
  have "list_all (Not \<circ> header_end) (written_bound_list_tokens (lifetime_where_bounds xs))"
    unfolding written_bound_list_tokens_def lifetime_where_bound_tokens
    by (induction xs; simp add: lifetime_where_token_def list_all_append ty_sym_def)
  then show ?thesis by (simp add: lifetime_where_tokens_def lifetime_where_token_def ty_sym_def)
qed

private lemma parse_lifetime_where_bounds:
  assumes good: "list_all (\<lambda>x. reference_lifetime_valid tab (Some x)) xs" and nonempty: "xs \<noteq> []"
  shows "ty_map_options (\<lambda>part. case part of [t] \<Rightarrow> read_lifetime tab t | _ \<Rightarrow> None)
      (ty_parts (ty_sym ''+'') (written_bound_list_tokens (lifetime_where_bounds xs))) = Some (map snd xs)"
proof -
  let ?pick = "\<lambda>part. case part of [t] \<Rightarrow> read_lifetime tab t | _ \<Rightarrow> None"
  let ?pieces = "map (\<lambda>x. [lifetime_where_token x]) xs"
  have flat: "list_all (opaque_angle_chunk (ty_sym ''+'') 0) ?pieces"
    by (auto simp: list_all_iff flat_chunk_def lifetime_where_token_def ty_sym_def intro!: flat_chunk_angle_opaque)
  have parts: "ty_parts (ty_sym ''+'') (written_bound_list_tokens (lifetime_where_bounds xs)) = ?pieces"
    unfolding written_bound_list_tokens_def lifetime_where_bound_tokens
    by (rule split_angle_joined_parts[OF flat]; use nonempty in \<open>simp_all add: ty_sym_def\<close>)
  have each: "list_all (\<lambda>x. ?pick [lifetime_where_token x] = Some (snd x)) xs"
    unfolding list_all_iff
  proof (intro ballI)
    fix x assume "x \<in> set xs"
    then have name: "reference_lifetime_valid tab (Some x)" using good by (simp add: list_all_iff)
    show "?pick [lifetime_where_token x] = Some (snd x)"
      by (simp only: list.case lifetime_where_head[OF name])
  qed
  show ?thesis unfolding parts
    by (rule read_complete_list[where reader="?pick" and encode="\<lambda>x. [lifetime_where_token x]" and expected=snd, OF each])
qed

lemma read_lifetime_where_predicate:
  assumes valid: "lifetime_where_valid tab x xs"
  shows "read_where_pred n tab (lifetime_where_tokens x xs) = Some (WLifetime (snd x) (map snd xs))"
proof -
  let ?lhs = "[lifetime_where_token x]"
  let ?rhs = "written_bound_list_tokens (lifetime_where_bounds xs)"
  have lhs: "opaque_angle_chunk (ty_sym '':'') 0 ?lhs"
    by (rule flat_chunk_angle_opaque; simp add: lifetime_where_token_def flat_chunk_def ty_sym_def)
  have rhs: "opaque_angle_chunk (ty_sym '':'') 0 ?rhs"
    by (rule zero_angle_span_opaque[OF written_bound_list_span]; simp)
  have flat: "list_all (opaque_angle_chunk (ty_sym '':'') 0) [?lhs,?rhs]"
    using lhs rhs by simp
  have parts: "ty_parts (ty_sym '':'') (lifetime_where_tokens x xs) = [?lhs,?rhs]"
    using split_angle_joined_parts[OF flat, unfolded join_tokens.simps] by (simp add: lifetime_where_tokens_def ty_sym_def)
  have good: "reference_lifetime_valid tab (Some x)" "list_all (\<lambda>l. reference_lifetime_valid tab (Some l)) xs" "xs \<noteq> []"
    using valid unfolding lifetime_where_valid_def by simp_all
  show ?thesis unfolding read_where_pred_def parts
    by (simp only: list.case lifetime_where_head[OF good(1)] option.case option.map parse_lifetime_where_bounds[OF good(2,3)])
qed

private lemma written_lifetime_name:
  assumes "reference_lifetime_valid tab (Some x)"
  shows "printed_identifier (fst x)" "printed_token_names_known tab [lifetime_where_token x]"
  using assms by (cases x; simp_all add: lifetime_where_token_def reference_lifetime_valid_def printed_token_names_known_def)+

lemma lifetime_where_names:
  assumes valid: "lifetime_where_valid tab x xs"
  shows "printed_token_names_known tab (lifetime_where_tokens x xs)"
proof -
  have good: "reference_lifetime_valid tab (Some x)" "list_all (\<lambda>l. reference_lifetime_valid tab (Some l)) xs"
    using valid by (simp_all add: lifetime_where_valid_def)
  show ?thesis using written_lifetime_name(2)[OF good(1)] written_bound_list_names[OF lifetime_where_bound_forms[OF good(2)]]
    by (simp add: lifetime_where_tokens_def printed_token_names_known_def ty_sym_def)
qed

lemma print_lifetime_where_predicate:
  assumes valid: "lifetime_where_valid tab x xs"
  shows "predicate_text tab (WLifetime (snd x) (map snd xs)) = lifetime_where_text x xs"
proof -
  have good: "reference_lifetime_valid tab (Some x)" "list_all (\<lambda>l. reference_lifetime_valid tab (Some l)) xs"
    using valid by (simp_all add: lifetime_where_valid_def)
  obtain s a where x: "x = (s,a)" by (cases x)
  have bound: "written_bound_valid tab (WrittenLifetimeBound s a)" using good(1) unfolding x by simp
  have first: "lifetime_text tab (snd x) = CHR 0x27 # fst x"
    using print_written_bound[OF bound] unfolding x by simp
  have printed_bounds: "bounds_text tab (map written_bound_ast (lifetime_where_bounds xs)) =
      written_bound_list_text (lifetime_where_bounds xs)"
    by (rule print_written_bound_list[OF lifetime_where_bound_forms[OF good(2)]])
  have equal: "map written_bound_ast (lifetime_where_bounds xs) = map BLifetime (map snd xs)"
    unfolding lifetime_where_bounds_def map_map by (intro map_cong[OF refl]; auto split: prod.splits)
  show ?thesis using printed_bounds unfolding equal lifetime_where_text_def by (simp add: first bounds_text_def map_map comp_def)
qed

lemma lifetime_where_width:
  assumes "lifetime_where_valid tab x xs"
  shows "lifetime_where_steps xs \<le> length (lifetime_where_text x xs)"
proof -
  have valid: "list_all (\<lambda>l. reference_lifetime_valid tab (Some l)) xs"
    using assms by (simp add: lifetime_where_valid_def)
  show ?thesis using written_bound_list_width[OF lifetime_where_bound_forms[OF valid]]
    by (simp add: lifetime_where_steps_def lifetime_where_text_def; arith)
qed

lemma scan_lifetime_where_predicate:
  assumes valid: "lifetime_where_valid tab x xs" and sep: "type_prefix_separator c" "c \<noteq> CHR ''>''"
  shows "lx_scan (lifetime_where_steps xs + n) (lifetime_where_text x xs @ c # rest) a st =
      lx_scan n (c # rest) (rev (lifetime_where_tokens x xs) @ a) st"
proof -
  let ?bs = "lifetime_where_bounds xs"
  let ?text = "written_bound_list_text ?bs"
  let ?ts = "written_bound_list_tokens ?bs"
  let ?n = "written_bound_list_steps ?bs + n"
  let ?acc = "lifetime_where_token x # a"
  have x: "reference_lifetime_valid tab (Some x)" and bound: "list_all (\<lambda>l. reference_lifetime_valid tab (Some l)) xs"
    and nonempty: "?bs \<noteq> []" using valid by (simp_all add: lifetime_where_valid_def lifetime_where_bounds_def)
  have bs: "list_all (written_bound_valid tab) ?bs" by (rule lifetime_where_bound_forms[OF bound])
  have colon: "\<not> lx_name_char (CHR '':'')" "CHR '':'' \<noteq> CHR 0x27" "CHR '':'' \<noteq> CHR ''#''"
    by (simp_all add: lx_name_char_def lx_name_start_def lx_digit_def)
  have head: "lx_scan (Suc (Suc (Suc ?n))) (CHR 0x27 # fst x @ '': '' @ ?text @ c # rest) a st =
      lx_scan (Suc (Suc ?n)) ('': '' @ ?text @ c # rest) ?acc st"
    using scan_lifetime_at_boundary[OF written_lifetime_name(1)[OF x] colon, of "Suc (Suc ?n)" "CHR '' '' # ?text @ c # rest" a st]
    by (simp only: append_Cons append_Nil lifetime_where_token_def)
  obtain d ds where rhs_text: "?text = d # ds" and d: "\<not> lx_space d" by (rule written_bound_list_start[OF bs nonempty])
  have gap: "lx_scan (Suc (Suc ?n)) ('': '' @ ?text @ c # rest) ?acc st =
      lx_scan ?n (?text @ c # rest) (ty_sym '':'' # ?acc) st"
    unfolding rhs_text using scan_generic_parameter_colon[OF d, of ?n "ds @ c # rest" ?acc st]
    by (simp only: append_Cons append_Nil)
  have tail: "lx_scan ?n (?text @ c # rest) (ty_sym '':'' # ?acc) st =
      lx_scan n (c # rest) (rev ?ts @ ty_sym '':'' # ?acc) st"
    by (rule scan_written_bound_list[OF bs sep])
  have fuel: "3 + written_bound_list_steps ?bs + n = Suc (Suc (Suc ?n))" by simp
  show ?thesis using trans[OF head trans[OF gap tail]]
    unfolding lifetime_where_text_def lifetime_where_tokens_def lifetime_where_steps_def
    by (simp only: fuel append_Cons append_Nil rev.simps append_assoc)
qed

lemma source_lifetime_where_form:
  assumes read: "read_where_pred n tab ts = Some (WLifetime a as)" and source: "list_all (source_token_valid tab) ts"
  shows "\<exists>x xs. lifetime_where_valid tab x xs \<and> snd x = a \<and> map snd xs = as"
proof -
  let ?pick = "\<lambda>part. case part of [t] \<Rightarrow> read_lifetime tab t | _ \<Rightarrow> None"
  obtain left right where parts: "ty_parts (ty_sym '':'') ts = [left,right]"
    using read unfolding read_where_pred_def by (cases "ty_parts (ty_sym '':'') ts"; auto split: list.splits)
  obtain v where left: "left = [v]"
    using read unfolding read_where_pred_def parts
    by (cases left; auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: list.splits option.splits)
  have parsed: "read_lifetime tab v = Some a" "ty_map_options ?pick (ty_parts (ty_sym ''+'') right) = Some as"
    using read unfolding read_where_pred_def parts left
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: option.splits)
  have source: "source_token_valid tab v" "list_all (source_token_valid tab) right"
    using ty_split_keeps_tokens[OF source, of "[]" "ty_sym '':''" 0]
    by (simp_all add: parts[unfolded ty_parts_def] left)
  obtain s where begin_valid: "reference_lifetime_valid tab (Some (s,a))"
    by (rule read_source_lifetime[OF source(1) parsed(1)])
  have split: "list_all (list_all (source_token_valid tab)) (ty_parts (ty_sym ''+'') right)"
    unfolding ty_parts_def by (rule ty_split_keeps_tokens[OF source(2)]; simp)
  have complete: "\<exists>xs. list_all (\<lambda>x. reference_lifetime_valid tab (Some x)) xs \<and> map snd xs = as"
  proof (rule reader_list_images[OF parsed(2) split])
    fix w a assume w: "list_all (source_token_valid tab) w" and parsed: "?pick w = Some a"
    obtain token where tokens: "w = [token]" "read_lifetime tab token = Some a"
      using parsed by (cases w; auto split: list.splits)
    have "source_token_valid tab token" using w unfolding tokens(1) by simp
    from read_source_lifetime[OF this tokens(2)] obtain word where "reference_lifetime_valid tab (Some (word,a))" by blast
    then show "\<exists>x. reference_lifetime_valid tab (Some x) \<and> snd x = a"
      by (intro exI[of _ "(word,a)"]; simp)
  qed
  obtain xs where xs: "list_all (\<lambda>x. reference_lifetime_valid tab (Some x)) xs" "map snd xs = as" using complete by blast
  have "ty_split_aux sep level acc tokens \<noteq> []" for sep level acc tokens
    by (induction tokens arbitrary: level acc; simp add: Let_def split: if_splits prod.splits)
  then have parts: "ty_parts (ty_sym ''+'') right \<noteq> []" by (simp add: ty_parts_def)
  have ne: "as \<noteq> []" using parsed(2) parts by (cases "ty_parts (ty_sym ''+'') right"; auto split: option.splits)
  have nonempty: "xs \<noteq> []" using xs(2) ne by (cases xs; simp_all)
  show ?thesis using begin_valid xs nonempty
    by (intro exI[of _ "(s,a)"] exI[of _ xs]; simp add: lifetime_where_valid_def)
qed

end

end
