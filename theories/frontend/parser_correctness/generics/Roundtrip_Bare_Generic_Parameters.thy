theory Roundtrip_Bare_Generic_Parameters
  imports Roundtrip_Bound_Forms
begin

context begin

datatype bare_generic_form = WrittenTypeParameter string sym_id "written_bound_form list" | WrittenLifetimeParameter string lt

fun bare_generic_valid where
  "bare_generic_valid tab (WrittenTypeParameter s i bs) = (printed_identifier s \<and> decl_name s \<and> symbol tab s = Some i \<and> list_all (written_bound_valid tab) bs)"
| "bare_generic_valid tab (WrittenLifetimeParameter s a) = reference_lifetime_valid tab (Some (s,a))"

fun bare_generic_ast where
  "bare_generic_ast (WrittenTypeParameter s i bs) = GPType i (map written_bound_ast bs)"
| "bare_generic_ast (WrittenLifetimeParameter s a) = GPLifetime a"

fun generic_parameter_text where
  "generic_parameter_text (WrittenTypeParameter s i bs) =
    s @ (if bs = [] then [] else '': '' @ written_bound_list_text bs)"
| "generic_parameter_text (WrittenLifetimeParameter s a) = CHR 0x27 # s"

fun bare_generic_tokens where
  "bare_generic_tokens (WrittenTypeParameter s i bs) =
      Atom NameTok s # (if bs = [] then [] else ty_sym '':'' # written_bound_list_tokens bs)"
| "bare_generic_tokens (WrittenLifetimeParameter s a) = [Atom NameTok (CHR 0x27 # s)]"

fun bare_generic_prefix where
  "bare_generic_prefix (WrittenTypeParameter s i bs) =
    (let tail = bounds_prefix bs in
     \<lparr>type_prefix_text = s @ (if bs = [] then [] else '': '' @ type_prefix_text tail),
      type_prefix_tokens = Atom NameTok s # (if bs = [] then [] else ty_sym '':'' # type_prefix_tokens tail),
      type_prefix_steps = (if bs = [] then 1 else 3 + type_prefix_steps tail),
      type_closing_count = type_closing_count tail\<rparr>)"
| "bare_generic_prefix (WrittenLifetimeParameter s a) = bound_prefix (WrittenLifetimeBound s a)"

lemma complete_generic_parameter:
  "complete_type_prefix_text (bare_generic_prefix g) = generic_parameter_text g"
  "complete_type_prefix_tokens (bare_generic_prefix g) = bare_generic_tokens g"
  by (cases g; simp add: Let_def complete_type_prefix_text_def complete_type_prefix_tokens_def
      bounds_prefix_layout[unfolded complete_type_prefix_text_def complete_type_prefix_tokens_def]
      append_assoc split: if_splits)+

private lemma generic_parameter_span:
  assumes sep: "sep = '','' \<or> sep = '';''"
  shows "angle_span (ty_sym sep) 0 (bare_generic_tokens g) = Some 0"
proof (cases g)
  case (WrittenTypeParameter s i bs)
  have rhs: "angle_span (ty_sym sep) 0 (written_bound_list_tokens bs) = Some 0"
    by (rule written_bound_list_span; use sep in auto)
  show ?thesis using sep by (auto simp: WrittenTypeParameter ty_sym_def rhs[unfolded ty_sym_def] split: if_splits)
next
  case WrittenLifetimeParameter
  then show ?thesis by (simp add: ty_sym_def)
qed

lemma joined_generic_tokens:
  "complete_type_prefix_tokens (join_type_prefixes (map bare_generic_prefix gs)) =
     join_tokens (ty_sym '','') (map bare_generic_tokens gs)"
  by (induction gs; simp_all add: complete_type_prefix_tokens_def Let_def append_assoc
      complete_generic_parameter(2)[unfolded complete_type_prefix_tokens_def] split: if_splits)

definition bare_generic_header_tokens where
  "bare_generic_header_tokens gs =
    (let body = join_type_prefixes (map bare_generic_prefix gs) in
      if gs = [] then [] else ty_sym ''<'' # type_prefix_tokens body @
        closing_angle_tokens (Suc (type_closing_count body)))"

definition bare_generic_header_text where
  "bare_generic_header_text gs = angles (map generic_parameter_text gs)"

private lemma read_bare_generic:
  assumes g: "bare_generic_valid tab g"
    and fuel: "2 * weight (bare_generic_tokens g) \<le> n"
  shows "read_gparam n tab (bare_generic_tokens g) = Some (bare_generic_ast g)"
proof (cases g)
  case (WrittenTypeParameter s i bs)
  have s: "decl_name s" "symbol tab s = Some i" using g unfolding WrittenTypeParameter by simp_all
  show ?thesis
  proof (cases "bs = []")
    case True
    have no_lifetime: "hd s \<noteq> CHR 0x27" using s(1) by (auto simp: decl_name_def ty_ident_def)
    show ?thesis using no_lifetime s unfolding WrittenTypeParameter True
      by (simp add: read_gparam_def whole_def split: if_splits)
  next
    case False
    have bounds: "list_all (written_bound_valid tab) bs" using g unfolding WrittenTypeParameter by simp
    have budget: "2 * weight (written_bound_list_tokens bs) \<le> n"
      using fuel False unfolding WrittenTypeParameter by (simp add: weight_nil_cons; arith)
    show ?thesis using s False unfolding WrittenTypeParameter
      by (simp add: read_gparam_def after_token_def ty_sym_def read_written_bound_list[OF bounds False budget])
  qed
next
  case WrittenLifetimeParameter
  then show ?thesis using g by (simp add: read_gparam_def reference_lifetime_valid_def)
qed

private lemma closing_span_depth:
  assumes "angle_span (ty_sym '';'') d (closing_angle_tokens n) = Some 0"
  shows "d = n"
  using assms
  by (induction n arbitrary: d rule: closing_angle_tokens.induct;
      auto simp: ty_sym_def Let_def split: if_splits; metis le_add_diff_inverse not_less numeral_2_eq_2 add_Suc add_0)

private lemma take_closing_angles:
  "ty_take_angles n a (closing_angle_tokens (Suc n) @ rest) =
     Some (rev a @ closing_angle_tokens n,rest)"
  by (induction n arbitrary: a rule: closing_angle_tokens.induct; simp add: Let_def ty_sym_def)

private lemma closing_weight:
  "weight (closing_angle_tokens n) \<le> weight (closing_angle_tokens (Suc n))"
  by (induction n rule: closing_angle_tokens.induct; simp add: ty_sym_def weight_nil_cons)

private lemma read_bare_generic_angles:
  assumes body: "angle_span (ty_sym '';'') 0 (complete_type_prefix_tokens f) = Some 0"
  shows "ty_take_angles 0 [] (type_prefix_tokens f @ closing_angle_tokens (Suc (type_closing_count f)) @ rest) =
    Some (complete_type_prefix_tokens f,rest)"
proof -
  let ?count = "type_closing_count f"
  let ?tokens = "type_prefix_tokens f"
  have trace: "angle_span (ty_sym '';'') 0 ?tokens = Some ?count"
    using body unfolding complete_type_prefix_tokens_def angle_span_append
    by (cases "angle_span (ty_sym '';'') 0 ?tokens"; auto dest: closing_span_depth)
  let ?rest = "closing_angle_tokens (Suc ?count) @ rest"
  show ?thesis using ty_take_angles_span[OF trace, where a="[]" and rest="?rest"]
    by (simp only: take_closing_angles append_Nil2 rev_rev_ident complete_type_prefix_tokens_def)
qed

lemma read_bare_generic_header:
  assumes gs: "list_all (bare_generic_valid tab) gs"
    and fuel: "2 * weight (bare_generic_header_tokens gs) \<le> n"
    and boundary: "\<not> ty_starts (ty_sym ''<'') rest"
  shows "read_generics n tab (bare_generic_header_tokens gs @ rest) =
    Some (map bare_generic_ast gs,rest)"
proof (cases gs)
  case Nil
  then show ?thesis using boundary by (simp add: bare_generic_header_tokens_def read_generics_def)
next
  case (Cons g more)
  let ?inside = "join_tokens (ty_sym '','') (map bare_generic_tokens gs)"
  have comma_span: "angle_span (ty_sym '','') 0 (bare_generic_tokens a) = Some 0" for a
    by (rule generic_parameter_span; simp)
  have semi_span: "angle_span (ty_sym '';'') 0 (bare_generic_tokens a) = Some 0" for a
    by (rule generic_parameter_span; simp)
  let ?body = "join_type_prefixes (map bare_generic_prefix gs)"
  let ?prefix = "type_prefix_tokens ?body"
  let ?count = "type_closing_count ?body"
  have ne: "gs \<noteq> []" by (simp add: Cons)
  have layout: "bare_generic_header_tokens gs = ty_sym ''<'' # ?prefix @ closing_angle_tokens (Suc ?count)"
    unfolding bare_generic_header_tokens_def by (simp only: Let_def ne if_False)
  have joined: "angle_span (ty_sym '';'') 0 (complete_type_prefix_tokens ?body) = Some 0"
  proof -
    have comma: "angle_span (ty_sym '';'') 0 (ty_sym '','' # xs) = angle_span (ty_sym '';'') 0 xs" for xs
      by (simp add: ty_sym_def)
    show ?thesis unfolding joined_generic_tokens
      by (induction gs; simp only: list.map join_tokens.simps angle_span_append semi_span comma
          Option.bind.simps angle_span.simps(1) split: if_splits; auto simp: ty_sym_def)
  qed
  have flat: "list_all (\<lambda>t. t \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 t)
      (map bare_generic_tokens gs)"
  proof -
    have nonempty: "bare_generic_tokens a \<noteq> []" for a by (cases a; simp)
    show ?thesis using zero_angle_span_opaque[OF comma_span] nonempty by (auto simp: list_all_iff)
  qed
  have parsed: "list_all (\<lambda>g. read_gparam n tab (bare_generic_tokens g) = Some (bare_generic_ast g)) gs"
    unfolding list_all_iff
  proof (intro ballI)
    fix a assume a: "a \<in> set gs"
    have member: "bare_generic_tokens a \<in> set (map bare_generic_tokens gs)" using a by simp
    have form: "bare_generic_valid tab a" using gs a by (simp add: list_all_iff)
    have inside: "2 * weight ?inside \<le> n"
    proof -
      have "weight ?inside \<le> weight (bare_generic_header_tokens gs)"
        using closing_weight[of ?count] unfolding layout joined_generic_tokens[symmetric] complete_type_prefix_tokens_def
        by (simp only: weight_append weight_nil_cons; arith)
      then show ?thesis using fuel by arith
    qed
    have budget: "2 * weight (bare_generic_tokens a) \<le> n"
      using weight_join_contains[OF member, of "ty_sym '',''"] inside by arith
    show "read_gparam n tab (bare_generic_tokens a) = Some (bare_generic_ast a)"
      by (rule read_bare_generic[OF form budget])
  qed
  have args: "ty_map_options (read_gparam n tab) (ty_csv ?inside) = Some (map bare_generic_ast gs)"
    unfolding csv_of_angle_chunks[OF flat]
    by (rule read_complete_list[where reader="read_gparam n tab" and encode=bare_generic_tokens and expected=bare_generic_ast, OF parsed])
  have split: "ty_open_angles (bare_generic_header_tokens gs @ rest) = Some (?inside,rest)"
    using read_bare_generic_angles[OF joined, of rest] unfolding joined_generic_tokens layout
    by (simp add: ty_sym_def del: ty_take_angles.simps)
  have open_angle: "ty_starts (ty_sym ''<'') (bare_generic_header_tokens gs @ rest)"
    unfolding layout by (simp add: ty_sym_def)
  show ?thesis unfolding read_generics_def
    by (simp only: open_angle if_True split Option.bind.simps prod.case args)
qed

private lemma print_bare_generic:
  assumes valid: "bare_generic_valid tab g"
  shows "gparam_text tab (bare_generic_ast g) = generic_parameter_text g"
proof (cases g)
  case (WrittenTypeParameter s i bs)
  have name: "symbol tab s = Some i" and bs: "list_all (written_bound_valid tab) bs"
    using valid unfolding WrittenTypeParameter by simp_all
  show ?thesis unfolding WrittenTypeParameter
    by (simp add: printed_name[OF name] print_written_bound_list[OF bs])
next
  case (WrittenLifetimeParameter s a)
  have "read_lifetime tab (Atom NameTok (CHR 0x27 # s)) = Some a"
    using valid unfolding WrittenLifetimeParameter by (simp add: reference_lifetime_valid_def)
  then show ?thesis unfolding WrittenLifetimeParameter by (auto simp: printed_name split: if_splits option.splits)
qed

lemma print_bare_generic_header:
  assumes "list_all (bare_generic_valid tab) gs"
  shows "angles (map (gparam_text tab) (map bare_generic_ast gs)) = bare_generic_header_text gs"
proof -
  have same: "map (gparam_text tab) (map bare_generic_ast gs) = map generic_parameter_text gs"
    unfolding map_map
  proof (rule map_cong[OF refl])
    fix a
    assume "a \<in> set gs"
    with assms have "bare_generic_valid tab a" by (simp add: list_all_iff)
    from print_bare_generic[OF this] show "(gparam_text tab \<circ> bare_generic_ast) a = generic_parameter_text a"
      by simp
  qed
  show ?thesis unfolding bare_generic_header_text_def same ..
qed

private lemma read_generic_long_form:
  assumes long: "\<And>t. ts \<noteq> [t]" and read: "read_gparam n tab ts = Some g"
  obtains i middle end_tokens bs where
    "take_name tab ts = Some (i,middle)" "after_token (ty_sym '':'') middle = Some end_tokens"
    "read_bounds n tab end_tokens = Some bs" "g = GPType i bs"
proof -
  have read: "(take_name tab ts \<bind> (\<lambda>(i,middle). after_token (ty_sym '':'') middle \<bind>
    (\<lambda>end_tokens. map_option (GPType i) (read_bounds n tab end_tokens)))) = Some g"
  proof (cases ts)
    case Nil
    then show ?thesis using read by (simp only: read_gparam_def list.case)
  next
    case (Cons x rest)
    have "rest \<noteq> []" using Cons long[of x] by auto
    then obtain y tail where rest: "rest = y # tail" by (cases rest; auto)
    show ?thesis using read unfolding Cons rest by (simp only: read_gparam_def list.case)
  qed
  obtain i middle end_tokens bs where
    "take_name tab ts = Some (i,middle)" "after_token (ty_sym '':'') middle = Some end_tokens"
    "read_bounds n tab end_tokens = Some bs" "g = GPType i bs"
    using read by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits)
  then show thesis by (rule that)
qed

private lemma source_generic_parameter_form:
  assumes read: "read_gparam n tab ts = Some g"
    and source: "list_all (source_token_valid tab) ts"
  shows "\<exists>form. bare_generic_valid tab form \<and> bare_generic_ast form = g"
proof (cases "\<exists>t. ts = [t]")
  case True
  then obtain t where ts: "ts = [t]" by blast
  show ?thesis
  proof (cases "read_lifetime tab t")
    case None
    have local_read: "map_option (\<lambda>n. GPType n []) (whole (take_name tab) ts) = Some g"
      using read by (simp only: ts read_gparam_def list.case None option.case)
    obtain i where g: "g = GPType i []" and name: "take_name tab ts = Some (i,[])"
      using local_read unfolding whole_def
      by (auto simp: map_option_eq_Some split: option.splits prod.splits list.splits)
    obtain s where name: "ts = Atom NameTok s # []" "printed_identifier s"
      "symbol tab s = Some i" "decl_name s"
      by (rule read_source_declared_name[OF name source_tokens_are_lexed[OF source]])
    show ?thesis unfolding g using name by (intro exI[of _ "WrittenTypeParameter s i []"]; simp)
  next
    case (Some a)
    have g: "g = GPLifetime a" using read by (simp only: ts read_gparam_def list.case Some option.case option.inject)
    have tok: "source_token_valid tab t" using source unfolding ts by simp
    obtain s where valid: "reference_lifetime_valid tab (Some (s,a))"
      by (rule read_source_lifetime[OF tok Some])
    show ?thesis unfolding g using valid
      by (intro exI[of _ "WrittenLifetimeParameter s a"]; simp)
  qed
next
  case False
  have long: "\<And>t. ts \<noteq> [t]" using False by blast
  obtain i middle end_tokens bs where name: "take_name tab ts = Some (i,middle)"
    and colon: "after_token (ty_sym '':'') middle = Some end_tokens"
    and read: "read_bounds n tab end_tokens = Some bs" and g: "g = GPType i bs"
    by (rule read_generic_long_form[OF long read])
  obtain s where name: "ts = Atom NameTok s # middle" "printed_identifier s"
     "symbol tab s = Some i" "decl_name s"
    by (rule read_source_declared_name[OF name source_tokens_are_lexed[OF source]])
  have tail: "list_all (source_token_valid tab) middle" using source unfolding name(1) by simp
  have tokens: "list_all (source_token_valid tab) end_tokens" by (rule after_token_preserves_source[OF tail colon])
  obtain fs where fs: "list_all (written_bound_valid tab) fs" "map written_bound_ast fs = bs"
    using read_source_written_bound_list[OF read tokens] by blast
  show ?thesis unfolding g using name fs by (intro exI[of _ "WrittenTypeParameter s i fs"]; simp)
qed

lemma read_source_generic_parameter_header:
  assumes read: "read_generics n tab ts = Some (gs,rest)"
    and source: "list_all (source_token_valid tab) ts"
  shows "\<exists>forms. list_all (bare_generic_valid tab) forms \<and> map bare_generic_ast forms = gs \<and>
    list_all (source_token_valid tab) rest"
proof (cases "ty_starts (ty_sym ''<'') ts")
  case False
  with read source show ?thesis by (intro exI[of _ "[]"]; simp add: read_generics_def)
next
  case True
  obtain inside where angle: "ty_open_angles ts = Some (inside,rest)"
    and parsed: "ty_map_options (read_gparam n tab) (ty_csv inside) = Some gs"
    using True read unfolding read_generics_def
    by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have inside: "list_all (source_token_valid tab) inside" and rest: "list_all (source_token_valid tab) rest"
    using ty_angle_result_has_source_tokens[OF source angle] by simp_all
  have forms: "\<exists>forms. list_all (bare_generic_valid tab) forms \<and> map bare_generic_ast forms = gs"
    by (rule reader_list_images[OF parsed ty_csv_keeps_tokens[OF inside]];
        rule source_generic_parameter_form; assumption)
  show ?thesis using forms rest by blast
qed

end

end
