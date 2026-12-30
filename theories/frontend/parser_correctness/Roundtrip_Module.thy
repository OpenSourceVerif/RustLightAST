theory Roundtrip_Module
  imports Roundtrip_Macro_Items Roundtrip_Module_Syntax Roundtrip_Frontend_Images Roundtrip_Impl
begin

context begin

text \<open>Each inline module pairs its own lint settings with its child items.
  External module declarations retain the missing body.\<close>
datatype item_tree =
    LeafItem item_form
  | MacroTree macro_item
  | Implementation "attr list" "bare_generic_form list" "plain_type_path option" compound_type_form "where_predicate_form list" "item_form list"
  | ExternalModule "attr list" vis string sym_id
  | InlineModule "attr list" vis string sym_id "lint_settings list" "item_tree list"

definition linted_items where
  "linted_items specs items = (if specs = [] then items else [IModuleLints specs items])"

definition scope_separator where
  "scope_separator specs = (if specs = [] then newline else newline @ newline)"

definition scope_content where
  "scope_content sep specs texts = text_join sep (map inner_attribute_text specs @ texts)"

definition module_head_valid where
  "module_head_valid tab attrs s i =
     (list_all attribute_valid attrs \<and> list_all is_item_attr attrs \<and> printed_identifier s
       \<and> decl_name s \<and> symbol tab s = Some i)"

fun tree_valid where
  "tree_valid tab (LeafItem f) = item_form_valid tab f"
| "tree_valid tab (MacroTree m) = macro_shape m"
| "tree_valid tab (Implementation attrs gs p t ws fs) = (list_all attribute_valid attrs \<and> impl_target_valid tab p t \<and> list_all (impl_method_form_valid tab) fs
     \<and> list_all (bare_generic_valid tab) gs \<and> list_all (where_predicate_valid tab) ws)"
| "tree_valid tab (ExternalModule attrs v s i) = module_head_valid tab attrs s i"
| "tree_valid tab (InlineModule attrs v s i specs children) =
    (module_head_valid tab attrs s i \<and> list_all lint_settings_valid specs
      \<and> list_all (tree_valid tab) children)"

fun tree_ast where
  "tree_ast (LeafItem f) = item_form_ast f"
| "tree_ast (MacroTree m) = IMacro m"
| "tree_ast (Implementation attrs gs p t ws fs) = printed_impl_ast attrs gs p t ws fs"
| "tree_ast (ExternalModule attrs v s i) = attributed_item attrs (IMod v i None)"
| "tree_ast (InlineModule attrs v s i specs children) =
     attributed_item attrs (IMod v i (Some (linted_items specs (map tree_ast children))))"

fun tree_tokens where
  "tree_tokens (LeafItem f) = item_form_tokens f"
| "tree_tokens (MacroTree m) = macro_tokens m"
| "tree_tokens (Implementation attrs gs p t ws fs) = printed_impl_tokens attrs gs p t ws fs"
| "tree_tokens (ExternalModule attrs v s i) = nested_module_tokens attrs v s None"
| "tree_tokens (InlineModule attrs v s i specs children) =
     nested_module_tokens attrs v s (Some (module_attribute_tokens specs @ concat (map tree_tokens children)))"

fun tree_text where
  "tree_text (LeafItem f) = item_form_text f"
| "tree_text (MacroTree m) = (if macro_shape m then macro_item_text m else ''_'')"
| "tree_text (Implementation attrs gs p t ws fs) = printed_impl_text attrs gs p t ws fs"
| "tree_text (ExternalModule attrs v s i) = function_prefix_text attrs v @ ''mod '' @ s @ '';''"
| "tree_text (InlineModule attrs v s i specs children) =
    function_prefix_text attrs v @ ''mod '' @ s @ '' '' @
      braces (scope_content (scope_separator specs) specs (map tree_text children))"

fun tree_steps :: "item_tree \<Rightarrow> nat" where
  "tree_steps (LeafItem f) = item_form_steps f"
| "tree_steps (MacroTree m) = macro_item_steps m"
| "tree_steps (Implementation attrs gs p t ws fs) = printed_impl_steps attrs gs p t ws fs"
| "tree_steps (ExternalModule attrs v s i) = function_prefix_steps attrs v + 4"
| "tree_steps (InlineModule attrs v s i specs children) =
    function_prefix_steps attrs v + 4 +
    (if specs = [] \<and> children = [] then 2 else
       sum_list (map inner_attribute_steps specs) + sum_list (map tree_steps children) +
       (length specs + length children - 1) + 4)"

private lemma macro_tokens_nonempty: "macro_tokens m \<noteq> []"
  by (cases m; simp)

private lemma tree_has_tokens: "tree_tokens t \<noteq> []"
  by (cases t; simp add: macro_tokens_nonempty item_form_nonempty_tokens nested_module_tokens_def printed_impl_tokens_def)

private lemma prefix_first_plain:
  "read_module_lints (function_prefix_tokens attrs v @ Atom NameTok tag # rest) =
    Some ([],function_prefix_tokens attrs v @ Atom NameTok tag # rest)"
  by (cases attrs; cases v; simp add: function_prefix_tokens_def outer_attribute_tokens_def ty_sym_def)

private lemma leaf_first_plain:
  "read_module_lints (item_form_tokens f @ rest) = Some ([],item_form_tokens f @ rest)"
  by (cases f; simp add: generic_qualified_printed_function_tokens_def generic_printed_body_function_tokens_def
      constant_item_tokens_def plain_alias_tokens_def plain_struct_tokens_def plain_enum_tokens_def named_item_tokens_def use_item_tokens_def prefix_first_plain
      trait_path_item_tokens_def trait_path_header_tokens_def token_name_def)

private lemma tree_first_plain:
  "read_module_lints (tree_tokens t @ rest) = Some ([],tree_tokens t @ rest)"
  by (cases t; simp add: macro_tokens_head leaf_first_plain nested_module_tokens_def printed_impl_tokens_def prefix_first_plain token_name_def)

private lemma tree_list_plain:
  "read_module_lints (concat (map tree_tokens ts)) = Some ([],concat (map tree_tokens ts))"
  by (cases ts; simp add: tree_first_plain)

private lemma tokens_length_weight:
  "length ts \<le> weight ts"
proof (induction ts)
  case Nil
  show ?case by simp
next
  case (Cons t ts)
  have "1 \<le> ty_node_count t" by (cases t; simp)
  then show ?case using Cons.IH by simp
qed

private lemma tree_count:
  "length items \<le> weight (concat (map tree_tokens items))"
proof (induction items)
  case Nil
  show ?case by simp
next
  case (Cons i items)
  have "1 \<le> length (tree_tokens i)" using tree_has_tokens[of i] by (cases "tree_tokens i"; simp)
  then have "1 \<le> weight (tree_tokens i)" using tokens_length_weight[of "tree_tokens i"] by arith
  then show ?case using Cons.IH by simp
qed

private lemma child_weight:
  "child \<in> set children \<Longrightarrow> weight (tree_tokens child) \<le> weight (concat (map tree_tokens children))"
  by (induction children; simp; elim disjE; simp)

private lemma module_attr_budget:
  "length attrs \<le> weight (nested_module_tokens attrs v s body)"
proof -
  have length: "length (outer_attribute_tokens as) = 2 * length as" for as
    by (induction as; simp add: outer_attribute_tokens_def)
  have "length attrs \<le> length (nested_module_tokens attrs v s body)"
    by (simp add: nested_module_tokens_def function_prefix_tokens_def length)
  then show ?thesis using tokens_length_weight[of "nested_module_tokens attrs v s body"] by arith
qed

private lemma scan_module_token_weight:
  "weight (nested_module_tokens attrs v s (Some ts)) =
    weight (function_prefix_tokens attrs v) + 3 + weight ts"
proof -
  have group: "ty_node_count (Group Curly ts) = Suc (weight ts)" by (simp add: weight_def)
  show ?thesis unfolding nested_module_tokens_def option.case
    by (simp only: weight_append weight_nil_cons ty_node_count.simps(1) group; simp add: add.assoc)
qed

private lemma read_tree_scope:
  assumes specs: "list_all lint_settings_valid specs"
      and count: "length children \<le> k"
      and reads: "\<And>i rest. i \<in> set children \<Longrightarrow>
          read_item k tab (tree_tokens i @ rest) = Some (tree_ast i,rest)"
  shows "read_module_items k (read_item k tab) (module_attribute_tokens specs @ concat (map tree_tokens children)) =
     Some (linted_items specs (map tree_ast children))"
proof -
  have "read_many k (read_item k tab) (concat (map tree_tokens children)) = Some (map tree_ast children)"
    by (rule read_many_from_individual_items[OF count _ reads]; simp add: tree_has_tokens)
  from read_module_items_with_lints[OF specs tree_list_plain this]
  show ?thesis unfolding linted_items_def .
qed

lemma read_item_tree:
  assumes valid: "tree_valid tab tree" and budget: "Suc (2 * weight (tree_tokens tree)) \<le> k"
  shows "read_item (Suc k) tab (tree_tokens tree @ rest) = Some (tree_ast tree,rest)"
  using valid budget
proof (induction tree arbitrary: k rest)
  case (LeafItem f)
  obtain j where k: "k = Suc j" using LeafItem.prems(2) by (cases k) auto
  have attrs: "length (form_attrs f) \<le> Suc j"
    using item_form_attribute_count[of f] tokens_length_weight[of "item_form_tokens f"] LeafItem.prems(2)
    by (simp only: k tree_tokens.simps; arith)
  have weight: "2 * weight (item_form_tokens f) \<le> Suc j"
    using LeafItem.prems(2) unfolding k tree_tokens.simps by simp
  have "item_form_valid tab f" using LeafItem.prems(1) by simp
  then show ?case unfolding k tree_tokens.simps tree_ast.simps
    by (rule read_item_form[OF _ attrs weight])
next
  case (MacroTree m)
  then show ?case by (simp only: tree_valid.simps tree_tokens.simps tree_ast.simps read_printed_macro)
next
  case (Implementation attrs gs p t ws fs)
  have forms: "list_all attribute_valid attrs" "impl_target_valid tab p t" "list_all (impl_method_form_valid tab) fs"
    "list_all (bare_generic_valid tab) gs" "list_all (where_predicate_valid tab) ws"
    using Implementation.prems(1) by simp_all
  obtain j where k: "k = Suc j" using Implementation.prems(2) by (cases k; auto)
  have attrs: "length attrs \<le> Suc j"
  proof -
    have len: "length (outer_attribute_tokens attrs) = 2 * length attrs"
      by (induction attrs; simp add: outer_attribute_tokens_def)
    have count: "length attrs \<le> length (printed_impl_tokens attrs gs p t ws fs)"
      by (simp add: printed_impl_tokens_def function_prefix_tokens_def len)
    show ?thesis using count tokens_length_weight[of "printed_impl_tokens attrs gs p t ws fs"] Implementation.prems(2)
      unfolding tree_tokens.simps k by arith
  qed
  have target: "2 * weight (compound_type_tokens t) \<le> Suc j"
    using Implementation.prems(2) unfolding tree_tokens.simps k printed_impl_tokens_def impl_target_tokens_def
    by (simp only: append_assoc append_Cons weight_append weight_nil_cons group_token_count; arith)
  have methods: "2 * weight (impl_methods_tokens fs) \<le> Suc j"
    using Implementation.prems(2) unfolding tree_tokens.simps k printed_impl_tokens_def
    by (simp only: append_assoc append_Cons weight_append weight_nil_cons group_token_count; arith)
  have where_fuel: "2 * weight (where_clause_tokens ws) \<le> Suc j"
    and generic_fuel: "2 * weight (bare_generic_header_tokens gs) \<le> Suc j"
    using Implementation.prems(2) unfolding tree_tokens.simps k printed_impl_tokens_def
    by (simp only: append_assoc append_Cons weight_append weight_nil_cons group_token_count; arith)+
  show ?case unfolding k tree_tokens.simps tree_ast.simps
    by (rule read_printed_impl[OF forms(1) attrs forms(2-5) where_fuel target methods generic_fuel])
next
  case (ExternalModule attrs v s i)
  then have attrs: "list_all attribute_valid attrs" "list_all is_item_attr attrs"
    and lookup: "symbol tab s = Some i" and name: "decl_name s"
    by (simp_all add: module_head_valid_def)
  have count: "length attrs \<le> k"
    using module_attr_budget[of attrs v s None] ExternalModule.prems(2) unfolding tree_tokens.simps by arith
  show ?case unfolding tree_tokens.simps tree_ast.simps
    by (rule read_nested_module[OF attrs count lookup name]; simp)
next
  case (InlineModule attrs v s i specs children)
  let ?inner = "module_attribute_tokens specs @ concat (map tree_tokens children)"
  let ?tokens = "nested_module_tokens attrs v s (Some ?inner)"
  have attrs: "list_all attribute_valid attrs" "list_all is_item_attr attrs"
    and lookup: "symbol tab s = Some i" and name: "decl_name s"
    and specs: "list_all lint_settings_valid specs"
    and children: "list_all (tree_valid tab) children"
    using InlineModule.prems(1) by (simp_all add: module_head_valid_def)
  have budget: "Suc (2 * weight ?tokens) \<le> k" using InlineModule.prems(2) by (simp only: tree_tokens.simps)
  obtain j where k: "k = Suc j" using budget by (cases k) auto
  have inner: "Suc (2 * weight ?inner) \<le> j"
    using budget unfolding k scan_module_token_weight by (simp; arith)
  have count: "length attrs \<le> k"
    using module_attr_budget[of attrs v s "Some ?inner"] budget by arith
  have items: "length children \<le> k"
    using inner tree_count[of children] unfolding k by (simp only: weight_append; arith)
  have reads: "read_item k tab (tree_tokens child @ rest') = Some (tree_ast child,rest')"
    if member: "child \<in> set children" for child rest'
  proof -
    have bound: "Suc (2 * weight (tree_tokens child)) \<le> j"
      using child_weight[OF member] inner by (simp only: weight_append; arith)
    have valid: "tree_valid tab child" using children member by (simp add: list_all_iff)
    show ?thesis unfolding k using InlineModule.IH[OF member valid bound] .
  qed
  have parsed: "read_module_items k (read_item k tab) ?inner =
       Some (linted_items specs (map tree_ast children))"
    by (rule read_tree_scope[OF specs items reads])
  show ?case unfolding tree_tokens.simps tree_ast.simps
    by (rule read_nested_module[OF attrs count lookup name]; simp only: option.case; use parsed in blast)
qed

private lemma mod_form_starts:
  "\<exists>c cs. function_prefix_text attrs v @ ''mod '' @ input = c # cs
    \<and> \<not> lx_space c \<and> c \<noteq> CHR 0xEF"
proof (cases attrs)
  case Nil
  then show ?thesis by (cases v; simp add: function_prefix_text_def lx_space_def)
next
  case (Cons a as)
  then show ?thesis by (cases a; simp add: function_prefix_text_def lx_space_def)
qed

private lemma tree_start:
  "\<exists>c cs. tree_text t = c # cs \<and> \<not> lx_space c \<and> c \<noteq> CHR 0xEF"
  by (cases t; simp only: tree_text.simps macro_starts item_form_start mod_form_starts printed_impl_starts)

definition scope_atoms where
  "scope_atoms specs children = map Inl specs @ map Inr children"

abbreviation scope_atom_text where "scope_atom_text \<equiv> case_sum inner_attribute_text tree_text"
abbreviation scope_atom_steps where "scope_atom_steps \<equiv> case_sum inner_attribute_steps tree_steps"
abbreviation scope_atom_tokens where
  "scope_atom_tokens \<equiv> case_sum (\<lambda>spec. module_attribute_tokens [spec]) tree_tokens"

private lemma scope_atom_texts:
  "map scope_atom_text (scope_atoms specs children) =
    map inner_attribute_text specs @ map tree_text children"
  by (simp add: scope_atoms_def comp_def)

private lemma scope_atom_lexemes:
  "concat (map scope_atom_tokens (scope_atoms specs children)) =
     module_attribute_tokens specs @ concat (map tree_tokens children)"
proof -
  have "concat (map (\<lambda>spec. module_attribute_tokens [spec]) specs) = module_attribute_tokens specs"
    by (induction specs; simp_all add: module_attribute_tokens_def)
  then show ?thesis by (simp add: scope_atoms_def comp_def)
qed

definition scope_scan_steps where
  "scope_scan_steps specs children = joined_item_steps scope_atom_steps (scope_atoms specs children)"

private lemma scope_steps_eq:
  "scope_scan_steps specs children =
    sum_list (map inner_attribute_steps specs) + sum_list (map tree_steps children) +
    (length specs + length children - 1)"
  by (simp add: scope_scan_steps_def joined_item_steps_def scope_atoms_def comp_def)

private lemma scope_atom_starts:
  "\<exists>c cs. scope_atom_text x = c # cs \<and> \<not> lx_space c \<and> c \<noteq> CHR 0xEF"
proof (cases x)
  case (Inl spec)
  then show ?thesis by (simp add: inner_attribute_text_def lx_space_def)
next
  case (Inr t)
  show ?thesis unfolding Inr sum.case by (rule tree_start)
qed

private lemma scope_text_start:
  assumes nonempty: "scope_content sep specs (map tree_text children) \<noteq> []"
  shows "\<exists>c cs. scope_content sep specs (map tree_text children) = c # cs
      \<and> \<not> lx_space c \<and> c \<noteq> CHR 0xEF"
proof -
  have eq: "scope_content sep specs (map tree_text children) =
     text_join sep (map scope_atom_text (scope_atoms specs children))"
    by (simp only: scope_content_def scope_atom_texts)
  obtain h t where xs: "scope_atoms specs children = h # t"
    using nonempty unfolding eq by (cases "scope_atoms specs children"; auto)
  obtain c cs where tx: "scope_atom_text h = c # cs" and c: "\<not> lx_space c" "c \<noteq> CHR 0xEF"
    using scope_atom_starts[of h] by blast
  show ?thesis unfolding eq xs list.map text_join.simps using c by (cases t; simp add: tx)
qed

private lemma scope_is_empty:
  "scope_content sep specs (map tree_text children) = [] \<longleftrightarrow> specs = [] \<and> children = []"
proof -
  have terms: "text_join sep (map scope_atom_text chunks) = [] \<longleftrightarrow> chunks = []" for chunks
  proof (cases chunks)
    case Nil
    then show ?thesis by simp
  next
    case (Cons h t)
    obtain c cs where shape: "scope_atom_text h = c # cs" using scope_atom_starts[of h] by blast
    show ?thesis unfolding Cons list.map text_join.simps by (cases t; simp add: shape)
  qed
  have joined: "text_join sep (map inner_attribute_text specs @ map tree_text children) = [] \<longleftrightarrow>
       scope_atoms specs children = []"
    using terms[of "scope_atoms specs children"] by (simp only: scope_atom_texts)
  show ?thesis unfolding scope_content_def joined
    by (simp add: scope_atoms_def)
qed

private lemma scan_tree_scope:
  assumes sep: "sep \<noteq> []" "list_all lx_space sep"
   and lint: "list_all lint_settings_valid specs"
   and reads: "\<And>x k rest a st. x \<in> set children \<Longrightarrow>
       lx_scan (tree_steps x + k) (tree_text x @ rest) a st =
       lx_scan k rest (rev (tree_tokens x) @ a) st"
  shows "lx_scan (scope_scan_steps specs children + n)
      (scope_content sep specs (map tree_text children) @ rest) a st =
      lx_scan n rest (rev (module_attribute_tokens specs @ concat (map tree_tokens children)) @ a) st"
proof -
  let ?atoms = "scope_atoms specs children"
  have first: "\<And>x. x \<in> set ?atoms \<Longrightarrow> \<exists>c cs. scope_atom_text x = c # cs \<and> \<not> lx_space c"
    using scope_atom_starts by blast
  have scans: "lx_scan (scope_atom_steps x + k) (scope_atom_text x @ suffix) acc stk =
      lx_scan k suffix (rev (scope_atom_tokens x) @ acc) stk" if member: "x \<in> set ?atoms" for x k suffix acc stk
  proof (cases x)
    case (Inl spec)
    then have "spec \<in> set specs" using member unfolding scope_atoms_def set_append set_map by auto
    then have good: "lint_settings_valid spec" using lint by (simp add: list_all_iff)
    show ?thesis unfolding Inl sum.case by (rule scan_inner_attribute[OF good])
  next
    case (Inr child)
    then have "child \<in> set children" using member unfolding scope_atoms_def set_append set_map by auto
    then show ?thesis unfolding Inr sum.case by (rule reads)
  qed
  have lexes: "lx_scan (joined_item_steps scope_atom_steps ?atoms + n)
       (text_join sep (map scope_atom_text ?atoms) @ rest) a st =
       lx_scan n rest (rev (concat (map scope_atom_tokens ?atoms)) @ a) st"
    by (rule scan_joined_items[where xs="?atoms" and render=scope_atom_text and steps=scope_atom_steps
         and tokens=scope_atom_tokens, OF sep first scans])
  show ?thesis using lexes
    by (simp only: scope_scan_steps_def scope_content_def scope_atom_lexemes scope_atom_texts)
qed

lemma scan_item_tree:
  assumes "tree_valid tab tree"
  shows "lx_scan (tree_steps tree + n) (tree_text tree @ rest) a st =
    lx_scan n rest (rev (tree_tokens tree) @ a) st"
  using assms
proof (induction tree arbitrary: n rest a st)
  case (LeafItem f)
  then show ?case by (simp only: tree_steps.simps tree_valid.simps tree_text.simps tree_tokens.simps scan_item_form)
next
  case (MacroTree m)
  have ok: "macro_shape m" using MacroTree.prems by simp
  show ?case by (simp only: tree_steps.simps tree_text.simps tree_tokens.simps ok if_True scan_macro_item[OF ok])
next
  case (Implementation attrs gs p t ws fs)
  then have valid: "list_all attribute_valid attrs" "impl_target_valid tab p t" "list_all (impl_method_form_valid tab) fs"
    "list_all (bare_generic_valid tab) gs" "list_all (where_predicate_valid tab) ws"
    by simp_all
  show ?case unfolding tree_text.simps tree_steps.simps tree_tokens.simps
    by (rule scan_printed_impl[OF valid])
next
  case (ExternalModule attrs v s i)
  then have attrs: "list_all attribute_valid attrs" and s: "printed_identifier s"
    by (simp_all add: module_head_valid_def)
  show ?case using scan_external_module[OF attrs s, of v n rest a st]
    by (simp only: tree_steps.simps tree_text.simps tree_tokens.simps add.assoc)
next
  case (InlineModule attrs v s i specs children)
  let ?sep = "scope_separator specs"
  let ?inner = "scope_content ?sep specs (map tree_text children)"
  let ?tokens = "module_attribute_tokens specs @ concat (map tree_tokens children)"
  have attrs: "list_all attribute_valid attrs" and s: "printed_identifier s"
     and specs: "list_all lint_settings_valid specs" and good: "list_all (tree_valid tab) children"
    using InlineModule.prems by (simp_all add: module_head_valid_def)
  have sep: "?sep \<noteq> []" "list_all lx_space ?sep"
    by (simp_all add: scope_separator_def newline_def lx_space_def)
  have reads: "lx_scan (tree_steps x + k) (tree_text x @ suffix) acc stk =
       lx_scan k suffix (rev (tree_tokens x) @ acc) stk"
    if member: "x \<in> set children" for x k suffix acc stk
  proof -
    from member good have "tree_valid tab x" by (simp add: list_all_iff)
    then show ?thesis by (rule InlineModule.IH[OF member])
  qed
  have empty: "?inner = [] \<Longrightarrow> ?tokens = []"
    by (simp add: scope_is_empty module_attribute_tokens_def)
  have starts: "?inner \<noteq> [] \<Longrightarrow> \<exists>c cs. ?inner = c # cs \<and> \<not> lx_space c"
    using scope_text_start by blast
  have remaining: "lx_scan (scope_scan_steps specs children + q) (?inner @ CHR '' '' # suffix) acc stk =
      lx_scan q (CHR '' '' # suffix) (rev ?tokens @ acc) stk" for q suffix acc stk
    by (rule scan_tree_scope[OF sep specs reads])
  have scanned: "lx_scan (function_prefix_steps attrs v +
        (4 + (if ?inner = [] then 2 else scope_scan_steps specs children + 4) + n))
        ((function_prefix_text attrs v @ ''mod '' @ s @ '' '' @ braces ?inner) @ rest) a st =
       lx_scan n rest (rev (nested_module_tokens attrs v s (Some ?tokens)) @ a) st"
    by (rule scan_inline_module[where input="?inner" and ts="?tokens" and steps="scope_scan_steps specs children",
          OF attrs s]; fact empty starts remaining)
  show ?case using scanned
    by (simp only: tree_text.simps tree_steps.simps tree_tokens.simps scope_is_empty scope_steps_eq add.assoc)
qed

private lemma scope_item_texts:
  assumes render: "map (item_text tab) asts = texts"
  shows "text_join newline (map (item_text tab) (linted_items specs asts)) =
    scope_content (scope_separator specs) specs texts"
proof -
  have attrs: "map (\<lambda>spec. ''#!['' @ lint_text spec @ '']'') specs = map inner_attribute_text specs"
    by (intro map_cong[OF refl]; simp add: inner_attribute_text_def)
  show ?thesis
  proof (cases "specs = []")
    case True
    show ?thesis by (simp only: True refl if_True linted_items_def scope_separator_def scope_content_def
        render list.map append_Nil)
  next
    case False
    show ?thesis by (simp only: False if_False linted_items_def scope_separator_def scope_content_def
        list.map text_join.simps refl if_True item_text.simps attrs render)
  qed
qed

lemma print_item_tree:
  assumes "tree_valid tab tree"
  shows "item_text tab (tree_ast tree) = tree_text tree"
  using assms
proof (induction tree)
  case (LeafItem f)
  then show ?case by (simp only: tree_ast.simps tree_text.simps tree_valid.simps print_item_form)
next
  case (MacroTree m)
  then show ?case by simp
next
  case (Implementation attrs gs p t ws fs)
  then have valid: "impl_target_valid tab p t" "list_all (impl_method_form_valid tab) fs"
    "list_all (bare_generic_valid tab) gs" "list_all (where_predicate_valid tab) ws" by simp_all
  show ?case unfolding tree_ast.simps tree_text.simps by (rule print_impl_item[OF valid])
next
  case (ExternalModule attrs v s i)
  then have name: "symbol tab s = Some i" by (simp add: module_head_valid_def)
  show ?case by (simp add: attributed_item_def function_prefix_text_def printed_name[OF name])
next
  case (InlineModule attrs v s i specs children)
  have name: "symbol tab s = Some i" and valid: "list_all (tree_valid tab) children"
    using InlineModule.prems by (simp_all add: module_head_valid_def)
  have item_render: "map (item_text tab) (map tree_ast children) = map tree_text children"
    unfolding map_map
  proof (rule map_cong[OF refl])
    fix x
    assume x: "x \<in> set children"
    then have "tree_valid tab x" using valid by (simp add: list_all_iff)
    then show "(item_text tab \<circ> tree_ast) x = tree_text x"
      using InlineModule.IH[OF x] by simp
  qed
  show ?case by (simp add: attributed_item_def function_prefix_text_def printed_name[OF name]
     scope_item_texts[OF item_render])
qed

private lemma tree_scope_scan_fuel:
  assumes sep: "sep \<noteq> []" and specs: "list_all lint_settings_valid specs"
    and bound: "\<And>x. x \<in> set children \<Longrightarrow> tree_steps x \<le> length (tree_text x)"
  shows "scope_scan_steps specs children \<le> length (scope_content sep specs (map tree_text children))"
  unfolding scope_scan_steps_def scope_content_def scope_atom_texts[symmetric]
proof (rule joined_item_fuel[OF sep])
  fix x
  assume member: "x \<in> set (scope_atoms specs children)"
  show "scope_atom_steps x \<le> length (scope_atom_text x)"
  proof (cases x)
    case (Inl spec)
    then have "spec \<in> set specs" using member unfolding scope_atoms_def set_append set_map by auto
    then have "lint_settings_valid spec" using specs by (simp add: list_all_iff)
    then show ?thesis unfolding Inl sum.case by (rule inner_attribute_fuel)
  next
    case (Inr child)
    then have "child \<in> set children" using member unfolding scope_atoms_def set_append set_map by auto
    then show ?thesis unfolding Inr sum.case by (rule bound)
  qed
qed

lemma tree_scanner_fuel:
  assumes "tree_valid tab tree"
  shows "tree_steps tree \<le> length (tree_text tree)"
  using assms
proof (induction tree)
  case (LeafItem f)
  then show ?case by (simp only: tree_valid.simps tree_steps.simps tree_text.simps item_form_fuel)
next
  case (MacroTree m)
  then show ?case by (simp only: tree_valid.simps tree_steps.simps tree_text.simps if_True macro_item_fuel)
next
  case (Implementation attrs gs p t ws fs)
  then have valid: "list_all attribute_valid attrs" "impl_target_valid tab p t" "list_all (impl_method_form_valid tab) fs"
    "list_all (bare_generic_valid tab) gs" "list_all (where_predicate_valid tab) ws"
    by simp_all
  show ?case unfolding tree_steps.simps tree_text.simps by (rule printed_impl_fuel[OF valid])
next
  case (ExternalModule attrs v s i)
  then have attrs: "list_all attribute_valid attrs" by (simp add: module_head_valid_def)
  show ?case using function_prefix_fuel[OF attrs, of v] by simp
next
  case (InlineModule attrs v s i specs children)
  have attrs: "list_all attribute_valid attrs" and spec: "list_all lint_settings_valid specs"
    and valid: "list_all (tree_valid tab) children"
    using InlineModule.prems by (simp_all add: module_head_valid_def)
  let ?sep = "scope_separator specs"
  let ?contents = "scope_content ?sep specs (map tree_text children)"
  have sep: "?sep \<noteq> []" by (simp add: scope_separator_def newline_def)
  have content_size: "scope_scan_steps specs children \<le> length ?contents"
  proof (rule tree_scope_scan_fuel[OF sep spec])
    fix x
    assume x: "x \<in> set children"
    from x valid have "tree_valid tab x" by (simp add: list_all_iff)
    then show "tree_steps x \<le> length (tree_text x)" by (rule InlineModule.IH[OF x])
  qed
  have brace_size: "(if ?contents = [] then 2 else scope_scan_steps specs children + 4) \<le> length (braces ?contents)"
    using content_size by (simp add: braces_def split: if_splits)
  have length_bound: "function_prefix_steps attrs v + 4 +
      (if ?contents = [] then 2 else scope_scan_steps specs children + 4)
        \<le> length (function_prefix_text attrs v @ ''mod '' @ s @ '' '' @ braces ?contents)"
    using function_prefix_fuel[OF attrs, of v] brace_size by (simp only: length_append list.size; arith)
  show ?case using length_bound
    by (simp only: tree_steps.simps tree_text.simps scope_is_empty scope_steps_eq)
qed

private lemma print_tree_module:
  assumes "list_all (tree_valid tab) ts"
  shows "print_module tab (Module [] (linted_items specs (map tree_ast ts))) =
    source_bytes (scope_content (newline @ newline) specs (map tree_text ts) @ newline)"
proof -
  have items: "map (item_text tab) (map tree_ast ts) = map tree_text ts"
    using assms unfolding map_map by (intro map_cong[OF refl]; simp add: list_all_iff print_item_tree)
  have attrs: "map (\<lambda>spec. ''#!['' @ lint_text spec @ '']'') specs = map inner_attribute_text specs"
    by (intro map_cong[OF refl]; simp add: inner_attribute_text_def)
  show ?thesis
  proof (cases "specs = []")
    case True
    show ?thesis by (simp only: print_module.simps True refl if_True linted_items_def scope_content_def
        items list.map append_Nil)
  next
    case False
    show ?thesis by (simp only: print_module.simps False if_False linted_items_def scope_content_def
        list.map text_join.simps refl if_True item_text.simps attrs items)
  qed
qed

private lemma tree_file_lexed:
  assumes specs: "list_all lint_settings_valid specs" and valid: "list_all (tree_valid tab) children"
  shows "lex_text (scope_content (newline @ newline) specs (map tree_text children) @ newline) =
    Some (module_attribute_tokens specs @ concat (map tree_tokens children))"
proof -
  let ?sep = "newline @ newline"
  let ?contents = "scope_content ?sep specs (map tree_text children)"
  let ?file = "?contents @ newline"
  let ?steps = "scope_scan_steps specs children"
  let ?fuel = "length ?file - Suc ?steps"
  have sep: "?sep \<noteq> []" "list_all lx_space ?sep" by (simp_all add: newline_def lx_space_def)
  have bom: "lx_strip [CHR 0xEF, CHR 0xBB, CHR 0xBF] ?file = None"
  proof (cases "?contents = []")
    case True
    then show ?thesis by (simp add: newline_def)
  next
    case False
    obtain c cs where start: "?contents = c # cs" and c: "CHR 0xEF \<noteq> c"
      using scope_text_start[OF False] by blast
    show ?thesis unfolding start by (simp add: c)
  qed
  have item_fuel: "tree_steps x \<le> length (tree_text x)" if "x \<in> set children" for x
    using valid that by (auto simp: list_all_iff intro: tree_scanner_fuel)
  have fuel: "?steps + Suc ?fuel = length ?file"
    using tree_scope_scan_fuel[OF sep(1) specs item_fuel] by (simp add: newline_def)
  have newline_scan: "lx_scan (Suc ?fuel) newline a [] = Some (rev a)" for a
    unfolding newline_def by (subst lx_scan.simps; subst lx_scan.simps; simp add: lx_space_def del: lx_scan.simps)
  have scans: "lx_scan (tree_steps x + k) (tree_text x @ s) a st =
        lx_scan k s (rev (tree_tokens x) @ a) st" if "x \<in> set children" for x k s a st
  proof -
    have "tree_valid tab x" using valid that by (simp add: list_all_iff)
    then show ?thesis by (rule scan_item_tree)
  qed
  have scanned: "lx_scan (?steps + Suc ?fuel) ?file [] [] =
       lx_scan (Suc ?fuel) newline (rev (module_attribute_tokens specs @ concat (map tree_tokens children)) @ []) []"
    by (rule scan_tree_scope[where specs=specs and children=children and sep="?sep", OF sep specs scans])
  show ?thesis using scanned unfolding lex_text_def bom option.case Let_def
    by (simp only: fuel newline_scan append_Nil2 rev_rev_ident)
qed

private lemma tree_file_reader:
  assumes specs: "list_all lint_settings_valid specs" and valid: "list_all (tree_valid tab) children"
  defines "ts \<equiv> module_attribute_tokens specs @ concat (map tree_tokens children)"
  shows "read_module_items (Suc (ty_fuel ts)) (read_item (Suc (ty_fuel ts)) tab) ts =
     Some (linted_items specs (map tree_ast children))"
proof -
  let ?items = "concat (map tree_tokens children)"
  have fuel: "Suc (2 * weight ?items) \<le> ty_fuel ts"
    by (simp only: ty_fuel_def ts_def weight_def[symmetric] weight_append; arith)
  have count: "length children \<le> Suc (ty_fuel ts)"
    using fuel tree_count[of children] by arith
  have reads: "read_item (Suc (ty_fuel ts)) tab (tree_tokens x @ rest) = Some (tree_ast x,rest)"
    if member: "x \<in> set children" for x rest
  proof -
    have good: "tree_valid tab x" using valid member by (simp add: list_all_iff)
    have enough: "Suc (2 * weight (tree_tokens x)) \<le> ty_fuel ts" using child_weight[OF member] fuel by arith
    show ?thesis by (rule read_item_tree[OF good enough])
  qed
  show ?thesis unfolding ts_def
    by (rule read_tree_scope[OF specs count[unfolded ts_def] reads[unfolded ts_def]])
qed

private lemma nested_module_roundtrip:
  assumes specs: "list_all lint_settings_valid specs" and valid: "list_all (tree_valid tab) children"
    and names: "list_all (\<lambda>s. symbol tab s \<noteq> None)
      ([] # concat (map token_names (module_attribute_tokens specs @ concat (map tree_tokens children))))"
  shows "parse_module tab (print_module tab (Module [] (linted_items specs (map tree_ast children)))) =
      Some (tab, Module [] (linted_items specs (map tree_ast children)))"
proof -
  have chars: "source_chars (source_bytes s) = s" for s
    by (induction s) (simp_all add: source_bytes_def source_chars_def char_of_byte_def byte_of_char_def unat_of_nat)
  show ?thesis
    by (simp only: parse_module_def parse_text_def parse_tokens_def option.case print_tree_module[OF valid] chars tree_file_lexed[OF specs valid]
        intern_known_tokens[OF names] tree_file_reader[OF specs valid] Let_def Option.bind.simps)
qed

definition mixed_module_items where
  "mixed_module_items specs forms = linted_items specs (map item_form_ast forms)"

lemma mixed_module_roundtrip:
  assumes lint: "list_all lint_settings_valid specs" and good: "list_all (item_form_valid tab) forms"
    and names: "list_all (\<lambda>s. symbol tab s \<noteq> None)
      ([] # concat (map token_names (module_attribute_tokens specs @ concat (map item_form_tokens forms))))"
  shows "parse_module tab (print_module tab (Module [] (mixed_module_items specs forms))) =
      Some (tab, Module [] (mixed_module_items specs forms))"
proof -
  have valid: "list_all (tree_valid tab) (map LeafItem forms)" using good by (simp add: list_all_iff)
  have tokens: "map tree_tokens (map LeafItem forms) = map item_form_tokens forms"
    by simp
  have ast: "map tree_ast (map LeafItem forms) = map item_form_ast forms"
    by simp
  have known: "list_all (\<lambda>s. symbol tab s \<noteq> None)
     ([] # concat (map token_names (module_attribute_tokens specs @ concat (map tree_tokens (map LeafItem forms)))))"
    using names by (simp only: tokens)
  show ?thesis using nested_module_roundtrip[OF lint valid known]
    by (simp only: mixed_module_items_def ast)
qed


text \<open>The attribute and module wrappers are chosen by the reader. This
  invariant concerns only their placement, independently of any type,
  pattern or expression inside a declaration.\<close>
private fun reader_item_layout where
  "reader_item_layout (IModuleLints _ _) = False"
| "reader_item_layout (IAttributed attrs x) =
     (attrs \<noteq> [] \<and> (case x of IMod _ _ _ \<Rightarrow> True | IAlias _ _ _ _ _ \<Rightarrow> True
      | IConst _ _ _ _ \<Rightarrow> True | IUse _ _ \<Rightarrow> True | _ \<Rightarrow> False))"
| "reader_item_layout _ = True"

private lemma read_item_layout:
  assumes read: "read_item n tab tokens = Some (i,rest)"
  shows "reader_item_layout i"
proof -
  obtain fuel where n: "n = Suc fuel" using read by (cases n) auto
  have result: "read_item (Suc fuel) tab tokens = Some (i,rest)" using read unfolding n .
  note dispatch = result[unfolded read_item.simps(2)]
  obtain prefix where prefix: "read_attrs (Suc fuel) tokens = Some prefix"
    using dispatch[unfolded Option.bind_eq_Some_conv] by blast
  obtain attrs head where attrs: "read_attrs (Suc fuel) tokens = Some (attrs,head)"
    using prefix by (cases prefix) auto
  note after_attrs = dispatch[simplified attrs Option.bind.simps prod.case]
  obtain visibility where visibility: "read_vis head = Some visibility"
    using after_attrs[unfolded Option.bind_eq_Some_conv] by blast
  obtain v suffix where v: "read_vis head = Some (v,suffix)"
    using visibility by (cases visibility) auto
  note after_vis = after_attrs[simplified v Option.bind.simps prod.case]
  obtain tag body where tag: "suffix = Atom NameTok tag # body"
    using after_vis by (cases suffix; auto split: lexeme.splits lex_kind.splits)
  note raw = after_vis[simplified tag list.case lexeme.case lex_kind.case Let_def]
  from raw show ?thesis
    apply (auto simp: Option.bind_eq_Some_conv map_option_eq_Some attributed_item_def
        split: if_splits prod.splits option.splits list.splits lexeme.splits delim.splits)
    subgoal for a b
      apply (cases b; simp)
      subgoal for t ts
        apply (drule spec[where x=t], drule spec[where x=ts])
        apply (cases t; simp)
        subgoal by auto
        subgoal for d xs
          apply (drule spec[where x=d], drule spec[where x=xs])
          by (cases d; auto)
        done
      done
    subgoal for a b
      apply (cases b; simp)
      subgoal for t ts
        apply (drule spec[where x=t], drule spec[where x=ts])
        apply (cases t; simp)
        subgoal by auto
        subgoal for d xs
          apply (drule spec[where x=d], drule spec[where x=xs])
          by (cases d; auto)
        done
      done
    done
qed

private fun source_leaf_core where
  "source_leaf_core (IUse v t) = True"
| "source_leaf_core (IAlias _ _ _ _ _) = True"
| "source_leaf_core (IConst _ _ _ _) = True"
| "source_leaf_core _ = False"

private fun source_plain_declaration where
  "source_plain_declaration (IStruct _ _ _ _ _ _) = True"
| "source_plain_declaration (IEnum _ _ _ _ _ _) = True"
| "source_plain_declaration (ITrait _ _ _ _ _ _ _) = True"
| "source_plain_declaration (IFn _) = True"
| "source_plain_declaration _ = False"

private fun source_leaf_item where
  "source_leaf_item (IAttributed attrs x) = (attrs \<noteq> [] \<and> source_leaf_core x)"
| "source_leaf_item x = (source_leaf_core x \<or> source_plain_declaration x)"

private lemma source_use_item_names:
  assumes "source_token_valid tab (Atom NameTok ''use'')"
    "printed_token_names_known tab (use_form_tokens form)"
    "printed_token_names_known tab (visibility_tokens v)"
    "printed_token_names_known tab (outer_attribute_tokens attrs)"
  shows "printed_token_names_known tab (use_item_tokens attrs v form)"
  using assms
  by (simp add: source_token_valid_def printed_token_names_known_def use_item_tokens_def
     function_prefix_tokens_def ty_sym_def list_all_append)

private lemma extend_printed_token_names:
  "printed_token_names_known tab a \<Longrightarrow> printed_token_names_known tab b \<Longrightarrow>
   printed_token_names_known tab (a @ b)"
  by (simp add: printed_token_names_known_def list_all_append)

private lemma read_source_named_leaf:
  assumes read: "read_item n tab tokens = Some (x,rest)"
    and source: "list_all (source_token_valid tab) tokens" and leaf: "source_leaf_item x"
  shows "\<exists>form. item_form_valid tab form \<and> item_form_ast form = x \<and>
      printed_token_names_known tab (item_form_tokens form) \<and> list_all (source_token_valid tab) rest"
proof (cases "source_plain_declaration x")
  case True
  show ?thesis
  proof (cases x)
    case (IStruct attrs v i params clause fields)
    obtain form where form: "item_form_valid tab form" "item_form_ast form = IStruct attrs v i params clause fields"
      "printed_token_names_known tab (item_form_tokens form)" "list_all (source_token_valid tab) rest"
      by (rule read_source_struct_form[OF read[unfolded IStruct] source])
    show ?thesis using form unfolding IStruct by blast
  next
    case (IEnum attrs v i params clause variants)
    obtain form where form: "item_form_valid tab form" "item_form_ast form = IEnum attrs v i params clause variants"
      "printed_token_names_known tab (item_form_tokens form)" "list_all (source_token_valid tab) rest"
      by (rule read_source_enum_form[OF read[unfolded IEnum] source])
    show ?thesis using form unfolding IEnum by blast
  next
    case (ITrait attrs v ids params bounds predicates sigs)
    obtain p gs bs ws ms where form: "list_all attribute_valid attrs" "plain_path_valid tab p"
      "list_all (trait_method_valid tab) ms" "plain_type_ids p = ids" "map trait_method_ast ms = sigs"
      "list_all (bare_generic_valid tab) gs" "map bare_generic_ast gs = params"
      "list_all (written_bound_valid tab) bs" "map written_bound_ast bs = bounds"
      "list_all (where_predicate_valid tab) ws" "map where_predicate_ast ws = predicates"
      "printed_token_names_known tab (trait_path_item_tokens attrs v p gs bs ws ms)" "list_all (source_token_valid tab) rest"
      by (rule source_trait_path_item[OF read[unfolded ITrait] source])
    show ?thesis using form unfolding ITrait
      by (intro exI[of _ "TraitForm attrs v p gs bs ws ms"]; simp)
  next
    case (IFn f)
    obtain attrs v sig body where decl: "f = FnDecl attrs v sig body" by (cases f)
    obtain i gs args returns ws where sig: "sig = FnSig i gs args returns ws" by (cases sig)
    have shape: "f = FnDecl attrs v (FnSig i gs args returns ws) body" unfolding decl sig ..
    obtain form where form: "item_form_valid tab form"
      "item_form_ast form = IFn (FnDecl attrs v (FnSig i gs args returns ws) body)"
      "printed_token_names_known tab (item_form_tokens form)" "list_all (source_token_valid tab) rest"
    proof (rule read_source_function_form[OF read[unfolded IFn shape] source])
      fix tokens
      assume parsed: "read_rust_block (expression_fuel tokens) tab tokens = Some body"
        and tokens: "list_all (source_token_valid tab) tokens"
      show "\<exists>form. printed_block_valid tab form \<and> printed_block_ast form = body \<and>
          printed_token_names_known tab (printed_block_tokens form)"
        using read_rust_block_image[OF parsed tokens]
        unfolding source_printed_body_form_def by blast
    qed
    show ?thesis using form unfolding IFn shape by blast
  qed (use True in simp_all)
next
  case False
  obtain attrs core where x: "x = attributed_item attrs core" and core: "source_leaf_core core"
  proof (cases x)
    case (IAttributed attrs child)
    then have attrs: "attrs \<noteq> []" and core: "source_leaf_core child" using leaf by simp_all
    show ?thesis by (rule that[of attrs child]; simp add: IAttributed attrs core attributed_item_def)
  next
    case (IConst v i t e)
    have core: "source_leaf_core x" using leaf unfolding IConst by simp
    show ?thesis by (rule that[OF _ core]; simp add: attributed_item_def)
  qed (use leaf False in \<open>auto intro: that[of "[]" x] simp: attributed_item_def\<close>)
  show ?thesis
  proof (cases core)
    case (IUse v tree)
    obtain form where form: "use_valid tab form" "use_form_ast form = tree"
      "printed_token_names_known tab (use_form_tokens form)"
      "source_token_valid tab (Atom NameTok ''use'')" "list_all (source_token_valid tab) rest"
      "printed_token_names_known tab (visibility_tokens v)" "list_all attribute_valid attrs"
      "printed_token_names_known tab (outer_attribute_tokens attrs)" "list_all is_item_attr attrs"
      by (rule read_source_use_item_source[OF read[unfolded x IUse] source])
    have names: "printed_token_names_known tab (use_item_tokens attrs v form)"
      by (rule source_use_item_names[OF form(4,3,6,8)])
    show ?thesis using form names
      by (intro exI[of _ "UseForm attrs v form"]; simp add: x IUse)
  next
    case (IAlias v i params where_clause t)
    show ?thesis using read_source_alias[OF read[unfolded x IAlias] source]
      unfolding x IAlias by blast
  next
    case (IConst v i t e)
    show ?thesis unfolding x IConst
    proof (rule read_source_constant_form[OF read[unfolded x IConst] source])
      fix rhs tail
      assume init: "read_expr (expression_fuel rhs) tab True 0 rhs = Some (e,tail)"
        and valid: "list_all (source_token_valid tab) rhs"
      show "\<exists>f. printed_argument_valid tab f \<and> argument_ast f = e \<and>
         printed_token_names_known tab (argument_tokens f) \<and> list_all (source_token_valid tab) tail"
      proof -
        have ready: "expression_image tab e" "list_all (source_token_valid tab) tail"
          using read_expr_image[OF init valid] by simp_all
        obtain f where f: "source_argument_form tab f e" using expression_image_argument[OF ready(1)] by blast
        show ?thesis using f ready(2) unfolding source_argument_form_def by blast
      qed
    next
      fix f
      assume "item_form_valid tab f" "item_form_ast f = attributed_item attrs (IConst v i t e)"
        "printed_token_names_known tab (item_form_tokens f)" "list_all (source_token_valid tab) rest"
      then show "\<exists>form. item_form_valid tab form \<and>
        item_form_ast form = attributed_item attrs (IConst v i t e) \<and>
        printed_token_names_known tab (item_form_tokens form) \<and> list_all (source_token_valid tab) rest"
        by blast
    qed
  qed (use core in simp_all)
qed

private lemma read_declaration_cases:
  assumes read: "read_item n tab tokens = Some (item,rest)"
  obtains (Leaf) "source_leaf_item item"
    | (Macro) m where "item = IMacro m"
    | (Impl) attrs params tr t predicates fs where "item = IImpl attrs params tr t predicates fs"
    | (External) attrs v i where "item = attributed_item attrs (IMod v i None)"
    | (Inline) attrs v i kids where "item = attributed_item attrs (IMod v i (Some kids))"
proof (cases item)
  case (IMacro m)
  show thesis by (rule Macro[OF IMacro])
next
  case (IImpl attrs gs tr t ws fs)
  show thesis by (rule Impl[OF IImpl])
next
  case (IMod v i xs)
  show thesis
  proof (cases xs)
    case None
    show thesis by (rule External[of "[]" v i]; simp add: IMod None attributed_item_def)
  next
    case (Some kids)
    show thesis by (rule Inline[of "[]" v i kids]; simp add: IMod Some attributed_item_def)
  qed
next
  case (IAttributed attrs x)
  have layout: "reader_item_layout (IAttributed attrs x)" by (rule read_item_layout[OF read[unfolded IAttributed]])
  have ne: "attrs \<noteq> []" using layout by simp
  show thesis
  proof (cases x)
    case (IMod v i xs)
    show thesis
    proof (cases xs)
      case None
      show thesis by (rule External[of attrs v i]; simp add: IAttributed IMod None ne attributed_item_def)
    next
      case (Some kids)
      show thesis by (rule Inline[of attrs v i kids]; simp add: IAttributed IMod Some ne attributed_item_def)
    qed
  qed (use layout in \<open>auto simp: IAttributed intro: Leaf\<close>)
next
  case (IModuleLints specs xs)
  then show thesis using read_item_layout[OF read] by simp
qed (auto intro: Leaf)

private lemma source_item_forest:
  assumes parsed: "read_many n (read_item k tab) tokens = Some items"
    and valid: "list_all (source_token_valid tab) tokens"
    and element: "\<And>t ts rest. read_item k tab ts = Some (t,rest) \<Longrightarrow> list_all (source_token_valid tab) ts
       \<Longrightarrow>
       \<exists>x. tree_valid tab x \<and> tree_ast x = t \<and> printed_token_names_known tab (tree_tokens x) \<and>
            list_all (source_token_valid tab) rest"
  shows "\<exists>trees. list_all (tree_valid tab) trees \<and> map tree_ast trees = items \<and>
       printed_token_names_known tab (concat (map tree_tokens trees))"
  using parsed valid
proof (induction n arbitrary: tokens items)
  case 0
  then show ?case by (cases tokens; auto intro!: exI[of _ "[]"] simp: printed_token_names_known_def)
next
  case (Suc n)
  show ?case
  proof (cases tokens)
    case Nil
    then show ?thesis using Suc.prems by (intro exI[of _ "[]"]; simp add: printed_token_names_known_def)
  next
    case (Cons t ts)
    obtain x rest tail where first: "read_item k tab tokens = Some (x,rest)"
      and after: "read_many n (read_item k tab) rest = Some tail" and items: "items = x # tail"
      using Suc.prems(1) unfolding Cons by
         (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits)
    obtain tree where tree: "tree_valid tab tree" "tree_ast tree = x"
      "printed_token_names_known tab (tree_tokens tree)" "list_all (source_token_valid tab) rest"
      using element[OF first Suc.prems(2)] by blast
    obtain others where others: "list_all (tree_valid tab) others" "map tree_ast others = tail"
      "printed_token_names_known tab (concat (map tree_tokens others))"
      using Suc.IH[OF after tree(4)] by blast
    show ?thesis using tree(1,2) others(1,2) extend_printed_token_names[OF tree(3) others(3)]
      by (intro exI[of _ "tree # others"]; simp add: items)
  qed
qed

private lemma certify_parsed_items:
  assumes parsed: "read_module_items k (read_item k tab) tokens = Some items"
    and valid: "list_all (source_token_valid tab) tokens"
    and element: "\<And>item ts rest. read_item k tab ts = Some (item,rest) \<Longrightarrow>
        list_all (source_token_valid tab) ts \<Longrightarrow>
        \<exists>t. tree_valid tab t \<and> tree_ast t = item \<and> printed_token_names_known tab (tree_tokens t) \<and>
           list_all (source_token_valid tab) rest"
  shows "\<exists>specs children. list_all lint_settings_valid specs \<and> list_all (tree_valid tab) children \<and>
       items = linted_items specs (map tree_ast children) \<and>
       printed_token_names_known tab (module_attribute_tokens specs @ concat (map tree_tokens children))"
proof -
  obtain specs rest leaves where scope: "read_module_lints tokens = Some (specs,rest)"
    and read: "read_many k (read_item k tab) rest = Some leaves"
    and items: "items = linted_items specs leaves"
    using parsed by (auto simp: read_module_items_def linted_items_def Option.bind_eq_Some_conv split: prod.splits)
  obtain before where suffix: "tokens = before @ rest" using read_lints_is_prefix[OF scope] by blast
  have rest: "list_all (source_token_valid tab) rest" using valid unfolding suffix by (simp add: list_all_append)
  have certificates: "\<exists>trees. list_all (tree_valid tab) trees \<and> map tree_ast trees = leaves \<and>
        printed_token_names_known tab (concat (map tree_tokens trees))"
  proof (rule source_item_forest[OF read rest])
    fix x ts tail
    assume "read_item k tab ts = Some (x,tail)" "list_all (source_token_valid tab) ts"
    then show "\<exists>t. tree_valid tab t \<and> tree_ast t = x \<and> printed_token_names_known tab (tree_tokens t)
        \<and> list_all (source_token_valid tab) tail"
      by (rule element)
  qed
  then obtain trees where tree: "list_all (tree_valid tab) trees" "map tree_ast trees = leaves"
    "printed_token_names_known tab (concat (map tree_tokens trees))" by blast
  have lints: "list_all lint_settings_valid specs" by (rule read_source_module_lints_valid[OF valid scope])
  have lint_names: "printed_token_names_known tab (module_attribute_tokens specs)"
    by (rule read_source_module_lint_names[OF valid scope])
  from lints tree(1,2) extend_printed_token_names[OF lint_names tree(3)] items
  show ?thesis by (intro exI[of _ specs] exI[of _ trees]; simp)
qed

private lemma read_source_mod_head:
  assumes read: "read_item n tab tokens = Some (attributed_item attrs (IMod v i children),rest)"
    and source: "list_all (source_token_valid tab) tokens"
  obtains fuel s remaining where
    "n = Suc fuel" "module_head_valid tab attrs s i" "list_all (source_token_valid tab) remaining"
    "printed_token_names_known tab (function_prefix_tokens attrs v @ [Atom NameTok ''mod'',Atom NameTok s])"
    "(case children of None \<Rightarrow> after_token (ty_sym '';'') remaining = Some rest
      | Some items \<Rightarrow> (\<exists>ts. remaining = Group Curly ts # rest \<and>
        read_module_items fuel (read_item fuel tab) ts = Some items))"
proof -
  obtain fuel head body remaining where fuel: "n = Suc fuel"
    and attrs: "read_attrs n tokens = Some (attrs,head)"
    and vis: "read_vis head = Some (v,Atom NameTok ''mod'' # body)"
    and take: "take_name tab body = Some (i,remaining)"
    and allow: "list_all is_item_attr attrs"
    and kids: "(case children of None \<Rightarrow> after_token (ty_sym '';'') remaining = Some rest
       | Some items \<Rightarrow> (\<exists>ts. remaining = Group Curly ts # rest \<and>
               read_module_items fuel (read_item fuel tab) ts = Some items))"
    by (rule read_source_mod_item_parts[OF read])
  obtain before where before: "tokens = before @ head" using read_attrs_is_prefix[OF attrs] by blast
  have head: "list_all (source_token_valid tab) head" using source unfolding before by (simp add: list_all_append)
  obtain prefix where prefix: "head = prefix @ Atom NameTok ''mod'' # body"
    using read_visibility_tokens[OF vis] by blast
  have keyword: "source_token_valid tab (Atom NameTok ''mod'')" and body: "list_all (source_token_valid tab) body"
    using head unfolding prefix by (simp_all add: list_all_append)
  obtain s where s: "body = Atom NameTok s # remaining" "printed_identifier s" "symbol tab s = Some i" "decl_name s"
    by (rule read_source_declared_name[OF take source_tokens_are_lexed[OF body]])
  have valid: "module_head_valid tab attrs s i"
    using read_source_attrs_valid[OF source attrs] allow s by (simp add: module_head_valid_def)
  have name_valid: "source_token_valid tab (Atom NameTok s)"
    and rest_valid: "list_all (source_token_valid tab) remaining" using body unfolding s(1) by simp_all
  have attr_names: "printed_token_names_known tab (outer_attribute_tokens attrs)"
    by (rule read_source_outer_attribute_names[OF source attrs])
  have vis_names: "printed_token_names_known tab (visibility_tokens v)"
    by (rule read_visibility_names_known[OF vis head])
  have known: "printed_token_names_known tab (function_prefix_tokens attrs v @ [Atom NameTok ''mod'',Atom NameTok s])"
    using attr_names vis_names keyword name_valid
    by (simp add: function_prefix_tokens_def printed_token_names_known_def source_token_valid_def list_all_append)
  show ?thesis by (rule that[OF fuel valid rest_valid known kids])
qed

private lemma read_source_item_tree:
  assumes read: "read_item n tab tokens = Some (item,rest)"
    and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>tree. tree_valid tab tree \<and> tree_ast tree = item \<and>
      printed_token_names_known tab (tree_tokens tree) \<and> list_all (source_token_valid tab) rest"
  using read source
proof (induction n arbitrary: tokens item rest)
  case 0
  then show ?case by simp
next
  case (Suc n)
  consider (Leaf) "source_leaf_item item"
    | (Macro) m where "item = IMacro m"
    | (Impl) attrs params tr t predicates fs where "item = IImpl attrs params tr t predicates fs"
    | (External) attrs v i where "item = attributed_item attrs (IMod v i None)"
    | (Inline) attrs v i kids where "item = attributed_item attrs (IMod v i (Some kids))"
    by (rule read_declaration_cases[OF Suc.prems(1)]; blast)
  then show ?case
  proof cases
    case Leaf
    obtain form where f: "item_form_valid tab form" "item_form_ast form = item"
      "printed_token_names_known tab (item_form_tokens form)" "list_all (source_token_valid tab) rest"
      using read_source_named_leaf[OF Suc.prems(1,2) Leaf] by blast
    show ?thesis using f by (intro exI[of _ "LeafItem form"]; simp)
  next
    case (Macro m)
    show ?thesis using read_source_macro[OF Suc.prems(1)[unfolded Macro] Suc.prems(2)]
      by (intro exI[of _ "MacroTree m"]; simp only: Macro tree_valid.simps tree_ast.simps tree_tokens.simps simp_thms)
  next
    case (Impl attrs params tr ty predicates fs)
    have body: "\<exists>f. printed_block_valid tab f \<and> printed_block_ast f = b \<and>
        printed_token_names_known tab (printed_block_tokens f)"
      if read: "read_rust_block (expression_fuel ts) tab ts = Some b"
        and src: "list_all (source_token_valid tab) ts" for b ts
      using read_rust_block_image[OF read src] unfolding source_printed_body_form_def by blast
    have rendered: "\<exists>gs p t ws methods. list_all attribute_valid attrs \<and> list_all (bare_generic_valid tab) gs \<and> impl_target_valid tab p t \<and>
      list_all (where_predicate_valid tab) ws \<and>
      list_all (impl_method_form_valid tab) methods \<and> printed_impl_ast attrs gs p t ws methods = item \<and>
      printed_token_names_known tab (printed_impl_tokens attrs gs p t ws methods) \<and>
      list_all (source_token_valid tab) rest"
    proof (rule read_source_impl_form[where body_ok="\<lambda>_. True", OF Suc.prems(1)[unfolded Impl] Suc.prems(2)])
      show "list_all (source_impl_method (\<lambda>_. True)) fs"
        by (auto simp: list_all_iff source_impl_method_def split: fn_decl.splits fn_sig.splits)
    next
      fix b ts
      assume "True"
      assume "read_rust_block (expression_fuel ts) tab ts = Some b"
        "list_all (source_token_valid tab) ts"
      then show "\<exists>f. printed_block_valid tab f \<and> printed_block_ast f = b \<and>
        printed_token_names_known tab (printed_block_tokens f)" by (rule body)
    next
      fix gs p t ws methods
      assume "list_all attribute_valid attrs" "list_all (bare_generic_valid tab) gs" "impl_target_valid tab p t"
        "list_all (where_predicate_valid tab) ws" "list_all (impl_method_form_valid tab) methods"
        "printed_impl_ast attrs gs p t ws methods = IImpl attrs params tr ty predicates fs"
        "printed_token_names_known tab (printed_impl_tokens attrs gs p t ws methods)" "list_all (source_token_valid tab) rest"
      then show ?thesis unfolding Impl by blast
    qed
    then obtain gs p t ws methods where f: "list_all attribute_valid attrs" "list_all (bare_generic_valid tab) gs" "impl_target_valid tab p t"
        "list_all (where_predicate_valid tab) ws"
      "list_all (impl_method_form_valid tab) methods" "printed_impl_ast attrs gs p t ws methods = item"
      "printed_token_names_known tab (printed_impl_tokens attrs gs p t ws methods)"
      "list_all (source_token_valid tab) rest" by blast
    show ?thesis using f by (intro exI[of _ "Implementation attrs gs p t ws methods"]; simp)
  next
    case (External attrs v i)
    obtain fuel s remaining where fuel: "Suc n = Suc fuel"
      and head: "module_head_valid tab attrs s i" and remains: "list_all (source_token_valid tab) remaining"
      and names: "printed_token_names_known tab (function_prefix_tokens attrs v @ [Atom NameTok ''mod'',Atom NameTok s])"
      and end_item: "(case None of None \<Rightarrow> after_token (ty_sym '';'') remaining = Some rest
        | Some items \<Rightarrow> (\<exists>ts. remaining = Group Curly ts # rest \<and>
               read_module_items fuel (read_item fuel tab) ts = Some items))"
      by (rule read_source_mod_head[OF Suc.prems(1)[unfolded External] Suc.prems(2)])
    have rest: "list_all (source_token_valid tab) rest"
      by (rule after_token_preserves_source[OF remains]; use end_item in simp)
    show ?thesis using head rest names unfolding External
      by (intro exI[of _ "ExternalModule attrs v s i"]; simp add: nested_module_tokens_def
        printed_token_names_known_def list_all_append ty_sym_def)
  next
    case (Inline attrs v i kids)
    obtain fuel s remaining where fuel: "Suc n = Suc fuel"
      and head: "module_head_valid tab attrs s i" and remains: "list_all (source_token_valid tab) remaining"
      and names: "printed_token_names_known tab (function_prefix_tokens attrs v @ [Atom NameTok ''mod'',Atom NameTok s])"
      and parsed: "(case Some kids of None \<Rightarrow> after_token (ty_sym '';'') remaining = Some rest
        | Some items \<Rightarrow> (\<exists>ts. remaining = Group Curly ts # rest \<and>
             read_module_items fuel (read_item fuel tab) ts = Some items))"
      by (rule read_source_mod_head[OF Suc.prems(1)[unfolded Inline] Suc.prems(2)])
    obtain inner where shape: "remaining = Group Curly inner # rest"
      and children: "read_module_items n (read_item n tab) inner = Some kids"
      using parsed fuel by simp blast
    have group: "source_token_valid tab (Group Curly inner)" and rest: "list_all (source_token_valid tab) rest"
      using remains unfolding shape by simp_all
    have body: "list_all (source_token_valid tab) inner" using group by (simp add: source_token_valid_def list_all_iff)
    have certificates: "\<exists>lints children. list_all lint_settings_valid lints \<and> list_all (tree_valid tab) children
        \<and> kids = linted_items lints (map tree_ast children)
        \<and> printed_token_names_known tab (module_attribute_tokens lints @ concat (map tree_tokens children))"
    proof (rule certify_parsed_items[OF children body])
      fix x ts tail
      assume "read_item n tab ts = Some (x,tail)" "list_all (source_token_valid tab) ts"
      then show "\<exists>t. tree_valid tab t \<and> tree_ast t = x \<and> printed_token_names_known tab (tree_tokens t)
          \<and> list_all (source_token_valid tab) tail"
        by (rule Suc.IH)
    qed
    then obtain lints children where covered: "list_all lint_settings_valid lints" "list_all (tree_valid tab) children"
      "kids = linted_items lints (map tree_ast children)"
      "printed_token_names_known tab (module_attribute_tokens lints @ concat (map tree_tokens children))" by blast
    show ?thesis unfolding Inline using head rest names covered
      by (intro exI[of _ "InlineModule attrs v s i lints children"];
          simp add: nested_module_tokens_def printed_token_names_known_def list_all_append)
  qed
qed

theorem parser_printer_module_roundtrip:
  assumes initial: "parse_module initial_symtab src = Some (tab,m)"
  shows "\<exists>tab'. parse_module tab (print_module tab m) = Some (tab',m)"
proof -
  obtain tokens items lex_input where lexed: "lex_text lex_input = Some tokens"
    and interned: "intern_tokens initial_symtab tokens = Some tab"
    and parsed: "read_module_items (Suc (ty_fuel tokens)) (read_item (Suc (ty_fuel tokens)) tab) tokens = Some items"
    and ast: "m = Module [] items"
    and names: "list_all (\<lambda>s. symbol tab s \<noteq> None) ([] # concat (map token_names tokens))"
    by (rule parsed_module_parts[OF initial])
  have root: "symbol tab [] \<noteq> None" using names by (simp only: list_all_simps; blast)
  have valid: "list_all (source_token_valid tab) tokens"
    by (rule lexed_and_interned_tokens_valid[OF lexed interned])
  have certificates: "\<exists>specs children. list_all lint_settings_valid specs \<and> list_all (tree_valid tab) children \<and>
       items = linted_items specs (map tree_ast children) \<and>
       printed_token_names_known tab (module_attribute_tokens specs @ concat (map tree_tokens children))"
    by (rule certify_parsed_items[OF parsed valid]; rule read_source_item_tree)
  then obtain specs children where scope: "list_all lint_settings_valid specs" "list_all (tree_valid tab) children"
    "items = linted_items specs (map tree_ast children)"
    "printed_token_names_known tab (module_attribute_tokens specs @ concat (map tree_tokens children))" by blast
  have known: "list_all (\<lambda>s. symbol tab s \<noteq> None)
     ([] # concat (map token_names (module_attribute_tokens specs @ concat (map tree_tokens children))))"
    using root scope(4) unfolding printed_token_names_known_def by simp
  have replay: "parse_module tab (print_module tab m) = Some (tab,m)"
    unfolding ast scope(3) by (rule nested_module_roundtrip[OF scope(1,2) known])
  show ?thesis by (rule exI[of _ tab]; rule replay)
qed

end

end
