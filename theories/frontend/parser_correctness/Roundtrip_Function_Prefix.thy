theory Roundtrip_Function_Prefix
  imports Roundtrip_Attributes Roundtrip_Visibility
begin

context begin

definition function_prefix_tokens where
  "function_prefix_tokens attrs v = outer_attribute_tokens attrs @ visibility_tokens v"

definition function_prefix_text where
  "function_prefix_text attrs v = concat (map attr_text attrs) @ vis_text v"

definition function_prefix_steps where
  "function_prefix_steps attrs v = outer_attribute_list_steps attrs + visibility_steps v"

lemma function_prefix_fuel:
  assumes "list_all attribute_valid attrs"
  shows "function_prefix_steps attrs v \<le> length (function_prefix_text attrs v)"
  using outer_attribute_list_fuel[OF assms] visibility_fuel[of v]
  by (simp add: function_prefix_steps_def function_prefix_text_def add_le_mono)

lemma function_text_with_prefix:
  "function_text tab (FnDecl attrs v sig body) =
    function_prefix_text attrs v @ function_text tab (FnDecl [] Priv sig body)"
  by (simp add: function_prefix_text_def)

lemma scan_function_prefix:
  assumes valid: "list_all attribute_valid attrs" and starts: "\<not> lx_space c"
  shows "lx_scan (function_prefix_steps attrs v + n) (function_prefix_text attrs v @ c # rest) a st =
    lx_scan n (c # rest) (rev (function_prefix_tokens attrs v) @ a) st"
proof -
  let ?n = "visibility_steps v + n"
  let ?tail = "vis_text v @ c # rest"
  let ?acc = "rev (outer_attribute_tokens attrs) @ a"
  have tail: "?tail = c # rest \<or> (\<exists>xs. ?tail = CHR ''p'' # xs)"
    by (cases v) auto
  have p: "\<not> lx_space (CHR ''p'')" by (simp add: lx_space_def)
  obtain x xs where xs: "?tail = x # xs" and x: "\<not> lx_space x" using tail p starts by metis
  have attrs_done: "lx_scan (outer_attribute_list_steps attrs + ?n) (concat (map attr_text attrs) @ ?tail) a st =
       lx_scan ?n ?tail ?acc st"
    using scan_outer_attribute_list[OF valid x, of ?n xs a st] by (simp only: xs)
  show ?thesis
    using trans[OF attrs_done scan_visibility[OF starts, of v n rest ?acc st]]
    by (simp only: function_prefix_steps_def function_prefix_text_def function_prefix_tokens_def
        append_assoc add.assoc rev_append)
qed

lemma read_attrs_before_keyword:
  assumes valid: "list_all attribute_valid attrs" and enough: "length attrs \<le> k"
  shows "read_attrs (Suc k) (function_prefix_tokens attrs v @ Atom NameTok kw # rest) =
       Some (attrs,visibility_tokens v @ Atom NameTok kw # rest)"
proof -
  let ?after = "visibility_tokens v @ Atom NameTok kw # rest"
  obtain tag tail where after: "?after = Atom NameTok tag # tail" by (cases v; auto)
  have fuel: "length attrs + Suc (k - length attrs) = Suc k" using enough by simp
  show ?thesis using read_outer_attributes[OF valid, of "k - length attrs" tag tail]
    by (simp only: function_prefix_tokens_def append_assoc after fuel)
qed

lemma read_function_with_prefix:
  assumes valid: "list_all attribute_valid attrs" and fuel: "length attrs \<le> k"
    and parsed: "read_item (Suc k) tab (Atom NameTok ''fn'' # tokens) =
      Some (IFn (FnDecl [] Priv sig body), rest)"
  shows "read_item (Suc k) tab (function_prefix_tokens attrs v @ Atom NameTok ''fn'' # tokens) =
      Some (IFn (FnDecl attrs v sig body), rest)"
proof -
  have core: "read_fn_decl k tab [] Priv tokens = Some (FnDecl [] Priv sig body, rest)"
    using parsed by (auto simp: read_vis_def token_name_def split: option.splits prod.splits)
  have decl: "read_fn_decl k tab attrs v tokens = Some (FnDecl attrs v sig body, rest)"
    using core by (auto simp: read_fn_decl_def Option.bind_eq_Some_conv)
  have vis: "read_vis (visibility_tokens v @ Atom NameTok ''fn'' # tokens) = Some (v, Atom NameTok ''fn'' # tokens)"
    by (rule read_visibility; simp)
  show ?thesis
    by (subst read_item.simps(2); simp only: read_attrs_before_keyword[OF valid fuel] vis decl
        Option.bind.simps prod.case list.case lexeme.case lex_kind.case Let_def if_True refl option.map
        apfst_conv)
qed

end

end
