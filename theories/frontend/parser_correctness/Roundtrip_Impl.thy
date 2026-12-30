theory Roundtrip_Impl
  imports Roundtrip_Items
begin

context begin

definition impl_target_tokens where
  "impl_target_tokens trait t = case_option [] (\<lambda>p. compound_type_tokens p @ [token_name ''for'']) trait @ compound_type_tokens t"

definition impl_target_text where
  "impl_target_text trait t = case_option [] (\<lambda>p. compound_type_text p @ '' for '') trait @ compound_type_text t"

definition impl_target_path where
  "impl_target_path = map_option compound_type_ast"

definition impl_target_valid where
  "impl_target_valid tab p t = (all_opt (\<lambda>q. compound_type_valid tab q \<and> (\<exists>path args. compound_type_ast q = TyAdt path args)) p \<and> compound_type_valid tab t)"

lemma print_impl_target:
  assumes "impl_target_valid tab p t"
  shows "case_option [] (\<lambda>ps. type_text tab ps @ '' for '') (impl_target_path p) @ type_text tab (compound_type_ast t) =
         impl_target_text p t"
proof -
  have t: "compound_type_valid tab t" using assms unfolding impl_target_valid_def by simp
  show ?thesis
  proof (cases p)
    case None
    then show ?thesis by (simp add: impl_target_path_def impl_target_text_def print_compound_type[OF t])
  next
    case (Some path)
    have path: "compound_type_valid tab path" using assms unfolding impl_target_valid_def Some all_opt_def by simp
    show ?thesis unfolding Some impl_target_path_def impl_target_text_def
      by (simp only: option.case option.map print_compound_type[OF path] print_compound_type[OF t])
  qed
qed

private lemma read_trait_before_for:
  assumes valid: "compound_type_valid tab p" and adt: "compound_type_ast p = TyAdt name args"
      and budget: "2 * weight (compound_type_tokens p) \<le> Suc n"
  shows "read_type (Suc n) tab (compound_type_tokens p @ token_name ''for'' # rest) =
      Some (compound_type_ast p,token_name ''for'' # rest)"
  using adt
proof (cases p)
  case (SimpleType v)
  show ?thesis
  proof (cases v)
    case (ScalarTypeForm t)
    have "scalar_type t" using valid unfolding SimpleType ScalarTypeForm by simp
    with adt show ?thesis unfolding SimpleType ScalarTypeForm by auto
  next
    case (PathTypeForm w)
    have path: "plain_type_valid tab w" using valid unfolding SimpleType PathTypeForm by simp
    show ?thesis unfolding SimpleType PathTypeForm compound_type_tokens.simps compound_type_ast.simps
       printed_type_form_tokens.simps printed_type_form_ast.simps
      by (rule read_plain_named_type[OF path]; simp add: token_name_def)
  qed
next
  case (GenericType f t)
  have good: "type_path_tree_valid tab f" and ast: "type_path_tree_ast tab f = t"
    using valid unfolding GenericType by simp_all
  have bound: "type_path_tree_depth f \<le> Suc n"
    using path_tree_type_cost[OF good] budget reference_type_cost_bound[of "compound_type_tokens p"]
    unfolding GenericType compound_type_tokens.simps weight_def by arith
  show ?thesis unfolding GenericType compound_type_tokens.simps compound_type_ast.simps ast[symmetric]
    by (rule read_type_path_tree_at_boundary[OF good bound]; simp add: token_name_def)
qed auto

lemma read_canonical_impl_target:
  assumes form: "impl_target_valid tab p t"
    and budget: "2 * weight (impl_target_tokens p t) \<le> Suc n"
  shows "read_impl_head (Suc n) tab (impl_target_tokens p t @ where_clause_tokens ws @ Group Curly body # rest) =
    Some ((impl_target_path p,compound_type_ast t),where_clause_tokens ws @ Group Curly body # rest)"
proof -
  let ?body = "where_clause_tokens ws @ Group Curly body # rest"
  let ?ty = "compound_type_tokens t"
  have t: "compound_type_valid tab t" using form unfolding impl_target_valid_def by simp
  have cost: "2 * weight (compound_type_tokens t) \<le> Suc n"
    using budget unfolding impl_target_tokens_def by (simp; arith)
  have bottom: "read_type (Suc n) tab (?ty @ ?body) = Some (compound_type_ast t,?body)"
  proof (cases ws)
    case Nil
    then show ?thesis using read_compound_type_at_boundary[OF t cost, of "Group Curly body # rest"] by auto
  next
    case (Cons pred more)
    with read_compound_type_before_where[OF t cost, of "where_body_tokens ws @ Group Curly body # rest"]
    show ?thesis by (simp add: where_clause_tokens_def del: read_type.simps)
  qed
  have not_for: "\<not> ty_starts (token_name ''for'') ?body"
    by (cases ws; simp add: token_name_def where_clause_tokens_def)
  show ?thesis
  proof (cases p)
    case None
    show ?thesis unfolding None impl_target_tokens_def impl_target_path_def
      by (simp add: read_impl_head_def bottom not_for del: read_type.simps)
  next
    case (Some path)
    let ?next = "token_name ''for'' # ?ty @ ?body"
    obtain name args where trait: "compound_type_valid tab path" "compound_type_ast path = TyAdt name args"
      using form unfolding Some impl_target_valid_def all_opt_def by simp blast
    have path_cost: "2 * weight (compound_type_tokens path) \<le> Suc n"
      using budget unfolding Some impl_target_tokens_def by (simp; arith)
    have head: "read_type (Suc n) tab (compound_type_tokens path @ ?next) =
        Some (compound_type_ast path, ?next)" by (rule read_trait_before_for[OF trait path_cost])
    show ?thesis unfolding Some impl_target_tokens_def impl_target_path_def
      by (simp only: option.case option.map append_assoc append_Cons append_Nil read_impl_head_def
         head Option.bind.simps prod.case; simp add: bottom trait(2) token_name_def del: read_type.simps)
  qed
qed

lemma read_source_impl_target:
  assumes read: "read_impl_head k tab tokens = Some ((tr,t),rest)"
    and source: "list_all (source_token_valid tab) tokens"
  obtains p f where "impl_target_valid tab p f" "impl_target_path p = tr" "compound_type_ast f = t"
    "printed_token_names_known tab (impl_target_tokens p f)" "list_all (source_token_valid tab) rest"
proof -
  obtain v tail where first: "read_type k tab tokens = Some (v,tail)"
    using read unfolding read_impl_head_def by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  note impl = read[unfolded read_impl_head_def first Option.bind.simps prod.case]
  show thesis
  proof (cases "ty_starts (token_name ''for'') tail")
    case False
    have shape: "tr = None" "t = v" "rest = tail" using impl False by simp_all
    obtain f where f: "compound_type_valid tab f" "compound_type_ast f = t" "list_all (source_token_valid tab) rest"
      using read_source_compound_type[OF first[folded shape(2,3)] source] by blast
    have valid: "impl_target_valid tab None f" using f(1) by (simp add: impl_target_valid_def all_opt_def)
    have names: "printed_token_names_known tab (impl_target_tokens None f)"
      using compound_type_names_known[OF f(1)] by (simp add: impl_target_tokens_def)
    show thesis by (rule that[OF valid _ f(2) names f(3)]; simp add: shape(1) impl_target_path_def)
  next
    case True
    have matches: "ty_same_atom (token_name ''for'') x \<Longrightarrow> x = token_name ''for''" for x
      by (cases x; auto simp: token_name_def)
    obtain after where tail: "tail = token_name ''for'' # after"
      using True by (cases tail; auto dest: matches)
    obtain ids args where v: "v = TyAdt ids args" and tr: "tr = Some v"
      and target_read: "read_type k tab after = Some (t,rest)"
      using impl True unfolding tail by (cases v; auto simp: map_option_eq_Some split: prod.splits)
    obtain p where p: "compound_type_valid tab p" "compound_type_ast p = v"
      "list_all (source_token_valid tab) tail"
      using read_source_compound_type[OF first source] by blast
    have src: "list_all (source_token_valid tab) after" using p(3) unfolding tail by simp
    have prefix: "tail = [token_name ''for''] @ after" unfolding tail by simp
    have keyword: "printed_token_names_known tab [token_name ''for'']"
      by (rule source_prefix_names_known[OF p(3) prefix])
    obtain f where f: "compound_type_valid tab f" "compound_type_ast f = t" "list_all (source_token_valid tab) rest"
      using read_source_compound_type[OF target_read src] by blast
    have valid: "impl_target_valid tab (Some p) f" using p(1,2) v f(1)
      by (simp add: impl_target_valid_def all_opt_def)
    have path: "impl_target_path (Some p) = tr" by (simp add: p(2) tr impl_target_path_def)
    have words: "printed_token_names_known tab (compound_type_tokens p)"
      by (rule compound_type_names_known[OF p(1)])
    have names: "printed_token_names_known tab (impl_target_tokens (Some p) f)"
      using words keyword compound_type_names_known[OF f(1)]
      by (simp add: impl_target_tokens_def printed_token_names_known_def list_all_append)
    show thesis by (rule that[OF valid path f(2) names f(3)])
  qed
qed

definition impl_member_form_valid where
  "impl_member_form_valid tab f = (item_form_valid tab f \<and> is_impl_member (item_form_ast f))"

private lemma impl_token_length_weight: "length ts \<le> weight ts"
  by (induction ts; simp; case_tac a; simp)

lemma read_impl_member_form:
  assumes valid: "impl_member_form_valid tab f"
    and fuel: "2 * weight (item_form_tokens f) \<le> n"
  shows "read_item (Suc n) tab (item_form_tokens f @ rest) = Some (item_form_ast f,rest)"
proof -
  have pos: "0 < length (item_form_tokens f)" using item_form_nonempty_tokens[of f] by simp
  have bound: "length (item_form_tokens f) \<le> weight (item_form_tokens f)"
    by (rule impl_token_length_weight)
  obtain k where n: "n = Suc k" using pos bound fuel by (cases n; auto; arith)
  have attrs: "length (form_attrs f) \<le> n" using item_form_attribute_count[of f] bound fuel by arith
  have v: "item_form_valid tab f" using valid by (simp add: impl_member_form_valid_def)
  show ?thesis unfolding n by (rule read_item_form[OF v attrs[unfolded n] fuel[unfolded n]])
qed

definition impl_methods_tokens where
  "impl_methods_tokens fs = concat (map item_form_tokens fs)"

definition impl_methods_text where
  "impl_methods_text fs = text_join newline (map item_form_text fs)"

definition impl_methods_steps where
  "impl_methods_steps fs = joined_item_steps item_form_steps fs"

lemma impl_methods_mass:
  "length fs \<le> weight (impl_methods_tokens fs)"
proof (induction fs)
  case Nil
  then show ?case by (simp add: impl_methods_tokens_def)
next
  case (Cons f fs)
  have pos: "0 < length (item_form_tokens f)" using item_form_nonempty_tokens[of f] by simp
  have "0 < weight (item_form_tokens f)"
    using pos impl_token_length_weight[of "item_form_tokens f"] by arith
  with Cons.IH show ?case unfolding impl_methods_tokens_def by simp
qed

lemma read_impl_member_list:
  assumes forms: "list_all (impl_member_form_valid tab) fs"
    and fuel: "2 * weight (impl_methods_tokens fs) \<le> n"
  shows "read_many (Suc n) (read_item (Suc n) tab) (impl_methods_tokens fs) = Some (map item_form_ast fs)"
proof -
  have enough: "length fs \<le> Suc n" using impl_methods_mass[of fs] fuel by arith
  have mass: "weight (item_form_tokens f) \<le> weight (impl_methods_tokens fs)" if "f \<in> set fs" for f
    using that unfolding impl_methods_tokens_def by (induction fs; auto)
  show ?thesis unfolding impl_methods_tokens_def
  proof (rule read_many_from_individual_items[OF enough])
    fix f rest assume f: "f \<in> set fs"
    have valid: "impl_member_form_valid tab f" using forms f by (simp add: list_all_iff)
    have n: "2 * weight (item_form_tokens f) \<le> n" using fuel mass[OF f] by arith
    show "read_item (Suc n) tab (item_form_tokens f @ rest) = Some (item_form_ast f,rest)"
      by (rule read_impl_member_form[OF valid n])
  qed (rule item_form_nonempty_tokens)
qed

lemma impl_methods_text_starts:
  assumes valid: "list_all (impl_member_form_valid tab) fs" and nonempty: "fs \<noteq> []"
  shows "\<exists>c cs. impl_methods_text fs = c # cs \<and> \<not> lx_space c"
proof -
  obtain f rest where fs: "fs = f # rest" using nonempty by (cases fs; auto)
  have valid: "item_form_valid tab f" using valid unfolding fs impl_member_form_valid_def by simp
  obtain c cs where start: "item_form_text f = c # cs" "\<not> lx_space c" using item_form_start[of f] by blast
  show ?thesis unfolding fs impl_methods_text_def using start by (cases rest; auto)
qed

definition impl_body_steps where
  "impl_body_steps fs = (if fs = [] then 2 else impl_methods_steps fs + 4)"

lemma scan_impl_body:
  assumes valid: "list_all (impl_member_form_valid tab) fs"
  shows "lx_scan (impl_body_steps fs + n) (braces (impl_methods_text fs) @ rest) a st =
    lx_scan n rest (Group Curly (impl_methods_tokens fs) # a) st"
proof -
  have empty: "impl_methods_text fs = [] \<longleftrightarrow> fs = []"
    using impl_methods_text_starts[OF valid] by (cases "fs = []"; auto simp: impl_methods_text_def)
  have tokens: "impl_methods_text fs = [] \<Longrightarrow> impl_methods_tokens fs = []"
    unfolding empty impl_methods_tokens_def by simp
  have start: "impl_methods_text fs \<noteq> [] \<Longrightarrow> \<exists>c cs. impl_methods_text fs = c # cs \<and> \<not> lx_space c"
    using impl_methods_text_starts[OF valid] unfolding empty by blast
  have scan: "lx_scan (impl_methods_steps fs + q) (impl_methods_text fs @ CHR '' '' # s) b stack =
     lx_scan q (CHR '' '' # s) (rev (impl_methods_tokens fs) @ b) stack" for q s b stack
    unfolding impl_methods_steps_def impl_methods_text_def impl_methods_tokens_def
  proof (rule scan_joined_items)
    fix x assume "x \<in> set fs"
    show "\<exists>c cs. item_form_text x = c # cs \<and> \<not> lx_space c"
      using item_form_start[of x] by blast
  next
    fix x n rest a st assume "x \<in> set fs"
    then have x: "item_form_valid tab x" using valid by (simp add: list_all_iff impl_member_form_valid_def)
    show "lx_scan (item_form_steps x + n) (item_form_text x @ rest) a st =
        lx_scan n rest (rev (item_form_tokens x) @ a) st"
      by (rule scan_item_form[OF x])
  qed (simp_all add: newline_def lx_space_def)
  show ?thesis unfolding impl_body_steps_def empty[symmetric] by (rule scan_braced_items[OF tokens start scan])
qed

lemma impl_body_steps_bound:
  assumes valid: "list_all (impl_member_form_valid tab) fs"
  shows "impl_body_steps fs \<le> length (braces (impl_methods_text fs))"
proof -
  have empty: "impl_methods_text fs = [] \<longleftrightarrow> fs = []"
    using impl_methods_text_starts[OF valid] by (cases "fs = []"; auto simp: impl_methods_text_def)
  have cost: "impl_methods_steps fs \<le> length (impl_methods_text fs)"
    unfolding impl_methods_steps_def impl_methods_text_def
  proof (rule joined_item_fuel)
    fix x assume "x \<in> set fs"
    then show "item_form_steps x \<le> length (item_form_text x)"
      using valid by (auto simp: list_all_iff impl_member_form_valid_def intro: item_form_fuel)
  qed (simp add: newline_def)
  show ?thesis
  proof (cases "fs = []")
    case True
    then show ?thesis by (simp add: impl_body_steps_def braces_def impl_methods_text_def)
  next
    case False
    have content: "impl_methods_text fs \<noteq> []" using False empty by simp
    show ?thesis using cost by (simp add: impl_body_steps_def False content braces_def)
  qed
qed

definition printed_impl_tokens where
  "printed_impl_tokens attrs gs p t ws fs = function_prefix_tokens attrs Priv @
     token_name ''impl'' # bare_generic_header_tokens gs @ impl_target_tokens p t @ where_clause_tokens ws @ [Group Curly (impl_methods_tokens fs)]"

definition printed_impl_text where
  "printed_impl_text attrs gs p t ws fs = function_prefix_text attrs Priv @
     ''impl'' @ bare_generic_header_text gs @ '' '' @ impl_target_text p t @ where_clause_text ws @ '' '' @ braces (impl_methods_text fs)"

definition printed_impl_ast where
  "printed_impl_ast attrs gs p t ws fs =
     IImpl attrs (map bare_generic_ast gs) (impl_target_path p) (compound_type_ast t) (map where_predicate_ast ws) (map item_form_ast fs)"

definition impl_target_steps where
  "impl_target_steps p t = case_option 0 (\<lambda>path. compound_type_steps path + 3) p + compound_type_steps t"

definition printed_impl_steps where
  "printed_impl_steps attrs gs p t ws fs = function_prefix_steps attrs Priv + 3 + bare_generic_header_steps gs + impl_target_steps p t + where_clause_steps ws + impl_body_steps fs"

private lemma plain_impl_type_not_generics:
  assumes "plain_type_valid tab p"
  shows "\<not> ty_starts (ty_sym ''<'') (plain_type_tokens p @ ts)"
proof (cases p)
  case (PlainAbsolute root ns)
  then show ?thesis by (simp add: ty_sym_def)
next
  case (PlainRelative ns)
  have present: "ns \<noteq> []" using assms unfolding PlainRelative plain_type_valid_def by simp
  obtain s i rest where ns: "ns = (s,i) # rest" using present by (cases ns; auto)
  show ?thesis unfolding PlainRelative ns by (cases rest; simp add: ty_sym_def)
qed

private lemma scalar_impl_type_not_generics:
  "\<not> ty_same_atom (ty_sym ''<'') (scalar_type_token ty)"
  by (cases ty; simp add: ty_sym_def)

private lemma impl_target_not_generics:
  assumes "impl_target_valid tab p t"
  shows "\<not> ty_starts (ty_sym ''<'') (impl_target_tokens p t @ rest)"
proof -
  have good: "compound_type_valid tab t" using assms unfolding impl_target_valid_def by simp
  have types: "\<not> ty_starts (ty_sym ''<'') (compound_type_tokens t @ rest)"
    if good: "compound_type_valid tab t" for t rest
  proof (cases t)
    case (GenericType f a)
    have f: "type_path_tree_valid tab f" and plain: "unprefixed_type_tree f" using good unfolding GenericType by simp_all
    obtain h xs where "compound_type_tokens t = h # xs"
      "(\<exists>body. h = Group Square body) \<or> (\<exists>xs. h = Group Round xs \<and> xs \<noteq> [token_name ''crate'']) \<or> h = Atom NameTok ''_'' \<or> h = token_name ''dyn'' \<or> h = ty_sym ''!'' \<or> h = ty_sym ''::'' \<or> (\<exists>s. h = Atom NameTok s \<and> ty_ident s)"
      using type_path_tree_token_front[OF f plain] unfolding GenericType compound_type_tokens.simps by blast
    then show ?thesis by (auto simp: ty_sym_def token_name_def)
  next
    case (ReferenceType l m a)
    obtain word xs where head: "prepend_reference (reference_lifetime_tokens l @ reference_mut_tokens m @ compound_type_tokens a) = Atom PunctTok word # xs"
      and word: "word = ''&'' \<or> word = ''&&''"
      by (rule prepend_reference_head)
    show ?thesis unfolding ReferenceType compound_type_tokens.simps reference_type_tokens_def head
      using word by (auto simp: ty_sym_def)
  next
    case (SimpleType a)
    have a: "printed_type_form_valid tab a" using good unfolding SimpleType by simp
    have head: "\<not> ty_starts (ty_sym ''<'') (printed_type_form_tokens a @ rest)"
      using a by (cases a; simp add: scalar_impl_type_not_generics plain_impl_type_not_generics)
    show ?thesis unfolding SimpleType compound_type_tokens.simps by (rule head)
  qed (simp_all add: ty_sym_def token_name_def)
  show ?thesis
  proof (cases p)
    case None
    then show ?thesis using types[OF good] by (simp add: impl_target_tokens_def)
  next
    case (Some path)
    have path: "compound_type_valid tab path" using assms unfolding Some impl_target_valid_def all_opt_def by simp
    show ?thesis unfolding Some impl_target_tokens_def
      by (simp only: option.case append_assoc types[OF path] simp_thms)
  qed
qed

lemma read_printed_impl:
  assumes attrs: "list_all attribute_valid attrs" and attrs_budget: "length attrs \<le> Suc n"
    and target: "impl_target_valid tab p t" and forms: "list_all (impl_member_form_valid tab) fs"
    and generics: "list_all (bare_generic_valid tab) gs"
    and predicates: "list_all (where_predicate_valid tab) ws"
    and wh_fuel: "2 * weight (where_clause_tokens ws) \<le> Suc n"
    and types: "2 * weight (impl_target_tokens p t) \<le> Suc n"
    and methods: "2 * weight (impl_methods_tokens fs) \<le> n"
    and generic_fuel: "2 * weight (bare_generic_header_tokens gs) \<le> Suc n"
  shows "read_item (Suc (Suc n)) tab (printed_impl_tokens attrs gs p t ws fs @ rest) =
    Some (printed_impl_ast attrs gs p t ws fs,rest)"
proof -
  let ?group = "Group Curly (impl_methods_tokens fs)"
  let ?clause = "where_clause_tokens ws @ ?group # rest"
  let ?header = "impl_target_tokens p t @ ?clause"
  let ?written = "bare_generic_header_tokens gs @ ?header"
  let ?input = "Atom NameTok ''impl'' # ?written"
  have attr: "read_attrs (Suc (Suc n)) (printed_impl_tokens attrs gs p t ws fs @ rest) = Some (attrs,?input)"
    using read_attrs_before_keyword[OF attrs attrs_budget, of Priv "''impl''" ?written]
    by (simp only: printed_impl_tokens_def token_name_def append_assoc append_Cons append_Nil visibility_tokens.simps)
  have gen: "read_generics (Suc n) tab ?written = Some (map bare_generic_ast gs,?header)"
    by (rule read_bare_generic_header[OF generics generic_fuel impl_target_not_generics[OF target]])
  have target_read: "read_impl_head (Suc n) tab ?header = Some ((impl_target_path p,compound_type_ast t),?clause)"
    by (rule read_canonical_impl_target[OF target types])
  have clauses: "read_where (Suc n) tab ?clause = Some (map where_predicate_ast ws,?group # rest)"
    by (rule read_where_clause[OF predicates wh_fuel]; simp add: where_clause_boundary_def)
  have members: "list_all is_impl_member (map item_form_ast fs)"
    using forms by (auto simp: list_all_iff impl_member_form_valid_def)
  show ?thesis
    by (subst read_item.simps(2); simp add: members attr gen target_read clauses read_impl_member_list[OF forms methods]
        printed_impl_ast_def read_vis_def take_block_def token_name_def Let_def
        del: read_item.simps read_many.simps read_type.simps)
qed

lemma print_impl_item:
  assumes target: "impl_target_valid tab p t" and forms: "list_all (impl_member_form_valid tab) fs"
    and generics: "list_all (bare_generic_valid tab) gs" and predicates: "list_all (where_predicate_valid tab) ws"
  shows "item_text tab (printed_impl_ast attrs gs p t ws fs) = printed_impl_text attrs gs p t ws fs"
proof -
  have rendered_methods: "map (item_text tab) (map item_form_ast fs) = map item_form_text fs"
    unfolding map_map
  proof (rule map_cong[OF refl])
    fix f assume "f \<in> set fs"
    then have valid: "impl_member_form_valid tab f" using forms by (simp add: list_all_iff)
    have item: "item_form_valid tab f" using valid unfolding impl_member_form_valid_def by simp
    show "(item_text tab \<circ> item_form_ast) f = item_form_text f"
      using print_item_form[OF item] by simp
  qed
  have target_text: "case_option [] (\<lambda>ps. type_text tab ps @ '' for '') (impl_target_path p) @
    type_text tab (compound_type_ast t) @ after = impl_target_text p t @ after" for after
    using arg_cong[OF print_impl_target[OF target], of "\<lambda>s. s @ after"] by (simp only: append_assoc)
  show ?thesis unfolding printed_impl_ast_def printed_impl_text_def impl_methods_text_def
    by (simp only: item_text.simps function_prefix_text_def vis_text.simps append_Nil rendered_methods
        print_bare_generic_header[OF generics] print_where_clause[OF predicates] target_text append_assoc)
qed

lemma printed_impl_starts:
  "\<exists>c cs. printed_impl_text attrs gs p t ws fs = c # cs \<and> \<not> lx_space c \<and> c \<noteq> CHR 0xEF"
proof (cases attrs)
  case Nil
  then show ?thesis by (simp add: printed_impl_text_def function_prefix_text_def lx_space_def)
next
  case (Cons attr rest)
  then show ?thesis by (cases attr; simp add: printed_impl_text_def function_prefix_text_def lx_space_def)
qed

private lemma impl_spaced_word:
  assumes word: "printed_identifier s" and first: "\<not> lx_space c"
  shows "lx_scan (Suc (Suc n)) (s @ CHR '' '' # c # rest) a st =
       lx_scan n (c # rest) (token_name s # a) st"
proof -
  have lex: "lx_scan (Suc (Suc n)) (s @ CHR '' '' # c # rest) a st =
      lx_scan (Suc n) (CHR '' '' # c # rest) (token_name s # a) st"
    unfolding token_name_def by (rule scan_printed_identifier_at_separator[OF word]; simp)
  show ?thesis using lex by (simp only: scan_space[OF first])
qed

private lemma impl_target_start:
  assumes "impl_target_valid tab p t"
  shows "\<exists>c cs. impl_target_text p t = c # cs \<and> \<not> lx_space c"
proof (cases p)
  case None
  have valid: "compound_type_valid tab t" using assms by (simp add: impl_target_valid_def)
  show ?thesis using compound_type_start[OF valid] unfolding impl_target_text_def None by simp
next
  case (Some path)
  have valid: "compound_type_valid tab path" using assms unfolding Some by (simp add: impl_target_valid_def all_opt_def)
  show ?thesis using compound_type_start[OF valid] unfolding impl_target_text_def Some by auto
qed

private lemma scan_impl_target:
  assumes form: "impl_target_valid tab p t"
  shows "lx_scan (impl_target_steps p t + n) (impl_target_text p t @ CHR '' '' # rest) a st =
      lx_scan n (CHR '' '' # rest) (rev (impl_target_tokens p t) @ a) st"
proof -
  have t: "compound_type_valid tab t" using form unfolding impl_target_valid_def by simp
  have ty: "lx_scan (compound_type_steps t + n) (compound_type_text t @ CHR '' '' # rest) b st =
       lx_scan n (CHR '' '' # rest) (rev (compound_type_tokens t) @ b) st" for b
    by (rule scans[OF compound_type_lexes[OF t] space_ending])
  show ?thesis
  proof (cases p)
    case None
    show ?thesis using ty[of a] unfolding None impl_target_steps_def impl_target_text_def impl_target_tokens_def
      by (simp del: lx_scan.simps)
  next
    case (Some path)
    have path: "compound_type_valid tab path" using form unfolding Some impl_target_valid_def all_opt_def by simp
    obtain c cs where t_start: "compound_type_text t = c # cs" "\<not> lx_space c" using compound_type_start[OF t] by blast
    let ?n = "compound_type_steps t + n"
    let ?tail = "compound_type_text t @ CHR '' '' # rest"
    let ?acc = "rev (compound_type_tokens path) @ a"
    have for_word: "printed_identifier ''for''"
      by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
    have nonspace: "\<not> lx_space (CHR ''f'')" by (simp add: lx_space_def)
    have path_read: "lx_scan (compound_type_steps path + Suc (Suc (Suc ?n)))
          (compound_type_text path @ '' for '' @ ?tail) a st =
        lx_scan (Suc (Suc ?n)) (''for '' @ ?tail) ?acc st"
      using scans[OF compound_type_lexes[OF path] space_ending, of "Suc (Suc (Suc ?n))" "''for '' @ ?tail" a st]
      by (simp only: append_Cons append_Nil simp_thms scan_space[OF nonspace])
    have for_read: "lx_scan (Suc (Suc ?n)) (''for '' @ ?tail) ?acc st =
       lx_scan ?n ?tail (token_name ''for'' # ?acc) st"
      using impl_spaced_word[OF for_word t_start(2), of ?n "cs @ CHR '' '' # rest" ?acc st] unfolding t_start(1)
      by (simp only: append_Cons append_Nil append_assoc)
    have cost: "impl_target_steps p t + n = compound_type_steps path + Suc (Suc (Suc ?n))"
      unfolding Some impl_target_steps_def by (simp; arith)
    show ?thesis using trans[OF path_read trans[OF for_read ty]]
      unfolding Some cost[unfolded Some] impl_target_text_def impl_target_tokens_def
      by (simp only: append_Cons append_Nil rev_append rev.simps append_assoc option.case)
  qed
qed

lemma scan_printed_impl:
  assumes attrs: "list_all attribute_valid attrs" and target: "impl_target_valid tab p t"
    and methods: "list_all (impl_member_form_valid tab) fs"
    and generics: "list_all (bare_generic_valid tab) gs" and predicates: "list_all (where_predicate_valid tab) ws"
  shows "lx_scan (printed_impl_steps attrs gs p t ws fs + n) (printed_impl_text attrs gs p t ws fs @ rest) a st =
      lx_scan n rest (rev (printed_impl_tokens attrs gs p t ws fs) @ a) st"
proof -
  let ?target = "impl_target_text p t"
  let ?braces = "braces (impl_methods_text fs)"
  let ?body = "?braces @ rest"
  let ?n = "impl_body_steps fs + n"
  let ?clause = "where_clause_text ws @ CHR '' '' # ?body"
  let ?w = "where_clause_steps ws + Suc ?n"
  let ?t = "impl_target_steps p t + ?w"
  let ?start = "bare_generic_header_text gs @ CHR '' '' # ?target @ ?clause"
  let ?g = "bare_generic_header_steps gs + Suc ?t"
  let ?acc = "token_name ''impl'' # rev (function_prefix_tokens attrs Priv) @ a"
  let ?after_generics = "rev (bare_generic_header_tokens gs) @ ?acc"
  let ?after_type = "rev (impl_target_tokens p t) @ ?after_generics"
  let ?done = "rev (where_clause_tokens ws) @ ?after_type"
  have i: "\<not> lx_space (CHR ''i'')" by (simp add: lx_space_def)
  have impl: "printed_identifier ''impl''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have gap: "type_prefix_separator (CHR '' '')" "CHR '' '' \<noteq> CHR ''>''"
    by (simp_all add: type_prefix_separator_def)
  obtain c cs where start: "?target = c # cs" "\<not> lx_space c" using impl_target_start[OF target] by blast
  obtain b bs where braces: "?braces = b # bs" "\<not> lx_space b"
    by (cases "impl_methods_text fs = []"; auto simp: braces_def lx_space_def)
  obtain h hs where head: "?start = h # hs"
    and h: "type_prefix_separator h"
    by (cases gs; auto simp: bare_generic_header_text_def angles_def enclosure_def type_prefix_separator_def)
  have prefix: "lx_scan (function_prefix_steps attrs Priv + Suc ?g)
       (function_prefix_text attrs Priv @ ''impl'' @ ?start) a st =
       lx_scan (Suc ?g) (''impl'' @ ?start) (rev (function_prefix_tokens attrs Priv) @ a) st"
    using scan_function_prefix[OF attrs i, of Priv "Suc ?g" "''mpl'' @ ?start" a st]
    by (simp only: append_Cons append_Nil)
  have kw: "lx_scan (Suc ?g) (''impl'' @ ?start) (rev (function_prefix_tokens attrs Priv) @ a) st =
       lx_scan ?g ?start ?acc st"
    unfolding head token_name_def by (rule scan_identifier_at_type_separator[OF impl h])
  have gen: "lx_scan ?g ?start ?acc st =
      lx_scan (Suc ?t) (CHR '' '' # ?target @ ?clause) ?after_generics st"
    by (rule scan_bare_generic_header[OF generics gap])
  have space_one: "lx_scan (Suc ?t) (CHR '' '' # ?target @ ?clause) ?after_generics st =
      lx_scan ?t (?target @ ?clause) ?after_generics st"
    unfolding start(1) by (simp only: append_Cons scan_space[OF start(2)])
  obtain suffix where clause_head: "?clause = CHR '' '' # suffix"
    by (cases ws; auto simp: where_clause_text_def)
  have ty: "lx_scan ?t (?target @ ?clause) ?after_generics st = lx_scan ?w ?clause ?after_type st"
    unfolding clause_head by (rule scan_impl_target[OF target])
  have clauses: "lx_scan ?w ?clause ?after_type st = lx_scan (Suc ?n) (CHR '' '' # ?body) ?done st"
    by (rule scan_where_clause[OF predicates gap])
  have space_two: "lx_scan (Suc ?n) (CHR '' '' # ?body) ?done st = lx_scan ?n ?body ?done st"
    unfolding braces(1) by (simp only: append_Cons scan_space[OF braces(2)])
  have suite: "lx_scan ?n ?body ?done st = lx_scan n rest (Group Curly (impl_methods_tokens fs) # ?done) st"
    by (rule scan_impl_body[OF methods])
  have cost: "printed_impl_steps attrs gs p t ws fs + n = function_prefix_steps attrs Priv + Suc ?g"
    unfolding printed_impl_steps_def by arith
  show ?thesis using trans[OF prefix trans[OF kw trans[OF gen trans[OF space_one trans[OF ty trans[OF clauses trans[OF space_two suite]]]]]]]
    unfolding cost printed_impl_text_def printed_impl_tokens_def
    by (simp only: append_assoc rev_append rev.simps append_Cons append_Nil)
qed

lemma printed_impl_fuel:
  assumes attrs: "list_all attribute_valid attrs" and target: "impl_target_valid tab p t"
    and methods: "list_all (impl_member_form_valid tab) fs"
    and generics: "list_all (bare_generic_valid tab) gs" and predicates: "list_all (where_predicate_valid tab) ws"
  shows "printed_impl_steps attrs gs p t ws fs \<le> length (printed_impl_text attrs gs p t ws fs)"
proof -
  have t: "compound_type_valid tab t" using target by (simp add: impl_target_valid_def)
  have ty: "impl_target_steps p t \<le> length (impl_target_text p t)"
  proof (cases p)
    case None
    then show ?thesis using compound_type_text_fuel[OF t] by (simp add: impl_target_steps_def impl_target_text_def)
  next
    case (Some path)
    have path: "compound_type_valid tab path" using target unfolding Some impl_target_valid_def all_opt_def by simp
    show ?thesis using compound_type_text_fuel[OF path] compound_type_text_fuel[OF t]
      unfolding Some impl_target_steps_def impl_target_text_def by (simp; arith)
  qed
  show ?thesis using ty function_prefix_fuel[OF attrs, of Priv] impl_body_steps_bound[OF methods]
    bare_generic_header_width[OF generics] where_clause_width[OF predicates]
    unfolding printed_impl_steps_def printed_impl_text_def by (simp only: length_append list.size; arith)
qed

lemma read_source_impl_members:
  assumes read: "read_many n (read_item k tab) tokens = Some fs"
    and source: "list_all (source_token_valid tab) tokens" and methods: "list_all is_impl_member fs"
    and member: "\<And>k xs x tail. read_item k tab xs = Some (x,tail) \<Longrightarrow>
      list_all (source_token_valid tab) xs \<Longrightarrow> is_impl_member x \<Longrightarrow>
      \<exists>f. item_form_valid tab f \<and> item_form_ast f = x \<and>
       printed_token_names_known tab (item_form_tokens f) \<and> list_all (source_token_valid tab) tail"
  shows "\<exists>forms. list_all (impl_member_form_valid tab) forms \<and> map item_form_ast forms = fs \<and>
      printed_token_names_known tab (impl_methods_tokens forms)"
  using read source methods
proof (induction n arbitrary: tokens fs)
  case 0
  then show ?case by (cases tokens; auto simp: impl_methods_tokens_def printed_token_names_known_def)
next
  case (Suc n)
  show ?case
  proof (cases tokens)
    case Nil
    then show ?thesis using Suc.prems by (auto simp: impl_methods_tokens_def printed_token_names_known_def)
  next
    case (Cons t ts)
    obtain f tail rest where parse: "read_item k tab tokens = Some (f,tail)"
      "read_many n (read_item k tab) tail = Some rest" and fs: "fs = f # rest"
      using Suc.prems(1) unfolding Cons by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits)
    have support: "is_impl_member f" and methods: "list_all is_impl_member rest"
      using Suc.prems(3) unfolding fs by simp_all
    obtain form where form: "item_form_valid tab form" "item_form_ast form = f"
      "printed_token_names_known tab (item_form_tokens form)" "list_all (source_token_valid tab) tail"
      using member[OF parse(1) Suc.prems(2) support] by blast
    have good: "impl_member_form_valid tab form" using form support unfolding impl_member_form_valid_def by simp
    note ast = form(2)
    obtain forms where forms: "list_all (impl_member_form_valid tab) forms" "map item_form_ast forms = rest"
      "printed_token_names_known tab (impl_methods_tokens forms)"
      using Suc.IH[OF parse(2) form(4) methods] by blast
    show ?thesis using good ast form(3) forms unfolding fs
      by (intro exI[of _ "form # forms"]; simp add: impl_methods_tokens_def printed_token_names_known_def list_all_append)
  qed
qed

private lemma read_source_impl_parts:
  assumes "read_item n tab tokens = Some (IImpl expected parameters tr t preds fs,rest)"
  obtains fuel head header generics after clause args where
    "n = Suc fuel" "read_attrs n tokens = Some (expected,head)"
    "read_vis head = Some (Priv,Atom NameTok ''impl'' # header)"
    "read_generics fuel tab header = Some (parameters,generics)"
    "read_impl_head fuel tab generics = Some ((tr,t),after)"
    "read_where fuel tab after = Some (preds,clause)"
    "take_block clause = Some (args,rest)" "read_many fuel (read_item fuel tab) args = Some fs" "list_all is_impl_member fs"
proof -
  obtain fuel where n: "n = Suc fuel" using assms by (cases n; auto)
  note dispatch = assms[unfolded n read_item.simps(2)]
  obtain attrs head where attrs: "read_attrs (Suc fuel) tokens = Some (attrs,head)"
    using dispatch unfolding Option.bind_eq_Some_conv by (metis prod.collapse)
  note after_attrs = dispatch[simplified attrs Option.bind.simps prod.case]
  obtain vis suffix where vis: "read_vis head = Some (vis,suffix)"
    using after_attrs unfolding Option.bind_eq_Some_conv by (metis prod.collapse)
  note after_vis = after_attrs[simplified vis Option.bind.simps prod.case]
  obtain tag header where head: "suffix = Atom NameTok tag # header"
    using after_vis by (cases suffix; auto split: lexeme.splits lex_kind.splits)
  note raw = after_vis[simplified head list.case lexeme.case lex_kind.case Let_def]
  have tag: "tag = ''impl''"
  proof -
    consider (Here) "tag = ''impl''"
      | (Function) "tag = ''fn''" | (Structure) "tag = ''struct''" | (Import) "tag = ''use''"
      | (Module) "tag = ''mod''" | (Alias) "tag = ''type''" | (Trait) "tag = ''trait''"
      | (Enum) "tag = ''enum''" | (Constant) "tag = ''const''"
      | (Other) "tag \<noteq> ''impl''" "tag \<noteq> ''fn''" "tag \<noteq> ''struct''"
         "tag \<noteq> ''use''" "tag \<noteq> ''mod''" "tag \<noteq> ''type''"
         "tag \<noteq> ''trait''" "tag \<noteq> ''enum''" "tag \<noteq> ''const''"
      by blast
    then show ?thesis
    proof cases
      case Module
      from raw[simplified Module] show ?thesis
        by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some attributed_item_def
             split: if_splits prod.splits option.splits list.splits lexeme.splits delim.splits;
             metis lexeme_list_front delim.exhaust)
    qed (use raw in \<open>auto simp: Option.bind_eq_Some_conv map_option_eq_Some attributed_item_def
            split: if_splits prod.splits option.splits\<close>)
  qed
  obtain generics after clause args where pieces:
    "attrs = expected" "vis = Priv"
    "read_generics fuel tab header = Some (parameters,generics)"
    "read_impl_head fuel tab generics = Some ((tr,t),after)"
    "read_where fuel tab after = Some (preds,clause)" "take_block clause = Some (args,rest)"
    "read_many fuel (read_item fuel tab) args = Some fs" "list_all is_impl_member fs"
    using raw unfolding tag
    by (auto simp: Option.bind_eq_Some_conv Let_def split: if_splits prod.splits)
  have vis: "read_vis head = Some (Priv,Atom NameTok ''impl'' # header)"
    using vis unfolding head tag pieces(2) .
  show thesis by (rule that[OF n attrs[folded n, unfolded pieces(1)] vis pieces(3-8)])
qed

lemma read_source_impl_form:
  assumes read: "read_item n tab tokens = Some (IImpl attrs parameters tr t preds fs,rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and member: "\<And>k xs x tail. read_item k tab xs = Some (x,tail) \<Longrightarrow>
      list_all (source_token_valid tab) xs \<Longrightarrow> is_impl_member x \<Longrightarrow>
      \<exists>f. item_form_valid tab f \<and> item_form_ast f = x \<and>
       printed_token_names_known tab (item_form_tokens f) \<and> list_all (source_token_valid tab) tail"
  obtains gs p ty ws forms where "list_all attribute_valid attrs" "list_all (bare_generic_valid tab) gs"
    "impl_target_valid tab p ty" "list_all (where_predicate_valid tab) ws"
    "list_all (impl_member_form_valid tab) forms"
    "printed_impl_ast attrs gs p ty ws forms = IImpl attrs parameters tr t preds fs"
    "printed_token_names_known tab (printed_impl_tokens attrs gs p ty ws forms)"
    "list_all (source_token_valid tab) rest"
proof -
  obtain fuel head header generics after clause args where read:
    "n = Suc fuel" "read_attrs n tokens = Some (attrs,head)"
    "read_vis head = Some (Priv,Atom NameTok ''impl'' # header)"
    "read_generics fuel tab header = Some (parameters,generics)"
    "read_impl_head fuel tab generics = Some ((tr,t),after)"
    "read_where fuel tab after = Some (preds,clause)"
    "take_block clause = Some (args,rest)" "read_many fuel (read_item fuel tab) args = Some fs" "list_all is_impl_member fs"
    by (rule read_source_impl_parts[OF read])
  have attrs: "list_all attribute_valid attrs" by (rule read_source_attrs_valid[OF source read(2)])
  have attr_known: "printed_token_names_known tab (outer_attribute_tokens attrs)"
    by (rule read_source_outer_attribute_names[OF source read(2)])
  obtain pref where prefix: "tokens = pref @ head" using read_attrs_is_prefix[OF read(2)] by blast
  have layout: "head = Atom NameTok ''impl'' # header" using read_visibility_tokens[OF read(3)] by simp
  have word: "source_token_valid tab (Atom NameTok ''impl'')" and header: "list_all (source_token_valid tab) header"
    using source unfolding prefix layout by (simp_all add: list_all_append)
  obtain gs where gs: "list_all (bare_generic_valid tab) gs" "map bare_generic_ast gs = parameters"
    and generics: "list_all (source_token_valid tab) generics"
    using read_source_generic_parameter_header[OF read(4) header] by blast
  obtain p ty where target: "impl_target_valid tab p ty" "impl_target_path p = tr" "compound_type_ast ty = t"
    "printed_token_names_known tab (impl_target_tokens p ty)" "list_all (source_token_valid tab) after"
    by (rule read_source_impl_target[OF read(5) generics])
  obtain ws where ws: "list_all (where_predicate_valid tab) ws" "map where_predicate_ast ws = preds"
    "printed_token_names_known tab (where_clause_tokens ws)" and clauses: "list_all (source_token_valid tab) clause"
    using read_source_where_clause[OF read(6) target(5)] by blast
  have clause: "clause = Group Curly args # rest" using read(7)
    by (cases clause; auto simp: take_block_def split: lexeme.splits delim.splits)
  have args: "source_token_valid tab (Group Curly args)" and tail: "list_all (source_token_valid tab) rest"
    using clauses unfolding clause by simp_all
  have method_forms: "\<exists>forms. list_all (impl_member_form_valid tab) forms \<and>
      map item_form_ast forms = fs \<and> printed_token_names_known tab (impl_methods_tokens forms)"
    by (rule read_source_impl_members[OF read(8) source_valid_curly[OF args] read(9)]; rule member)
  then obtain forms where forms: "list_all (impl_member_form_valid tab) forms" "map item_form_ast forms = fs"
    "printed_token_names_known tab (impl_methods_tokens forms)" by blast
  have ast: "printed_impl_ast attrs gs p ty ws forms = IImpl attrs parameters tr t preds fs"
    unfolding printed_impl_ast_def gs(2) target(2,3) ws(2) forms(2) ..
  have names: "printed_token_names_known tab (printed_impl_tokens attrs gs p ty ws forms)"
    using attr_known word bare_generic_header_names[OF gs(1)] target(4) ws(3) forms(3)
    by (simp add: printed_impl_tokens_def function_prefix_tokens_def token_name_def
       printed_token_names_known_def source_token_valid_def list_all_append)
  show thesis by (rule that[OF attrs gs(1) target(1) ws(1) forms(1) ast names tail])
qed

end

end
