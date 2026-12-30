theory Roundtrip_Module_Syntax
  imports Roundtrip_Items
begin

context begin

definition nested_module_tokens where
  "nested_module_tokens attrs v name body =
     function_prefix_tokens attrs v @ [Atom NameTok ''mod'', Atom NameTok name] @
     case_option [ty_sym '';''] (\<lambda>ts. [Group Curly ts]) body"

lemma read_nested_module:
  assumes attrs: "list_all attribute_valid attrs" "list_all is_item_attr attrs"
    and budget: "length attrs \<le> k"
    and lookup: "symbol tab name = Some i" and decl: "decl_name name"
    and children: "case body of None \<Rightarrow> items = None
        | Some ts \<Rightarrow> (\<exists>xs. items = Some xs \<and>
             read_module_items k (read_item k tab) ts = Some xs)"
  shows "read_item (Suc k) tab (nested_module_tokens attrs v name body @ rest) =
    Some (attributed_item attrs (IMod v i items), rest)"
proof -
  let ?suffix = "case_option [ty_sym '';''] (\<lambda>ts. [Group Curly ts]) body @ rest"
  let ?item = "Atom NameTok ''mod'' # Atom NameTok name # ?suffix"
  let ?after = "visibility_tokens v @ ?item"
  obtain tag more where after: "?after = Atom NameTok tag # more" by (cases v; auto)
  have count: "length attrs + Suc (k - length attrs) = Suc k" using budget by simp
  have outer: "read_attrs (Suc k) (nested_module_tokens attrs v name body @ rest) =
       Some (attrs, ?after)"
    using read_outer_attributes[OF attrs(1), of "k - length attrs" tag more]
    by (simp only: nested_module_tokens_def function_prefix_tokens_def append_assoc append_Cons
        append_Nil after count)
  have vis: "read_vis ?after = Some (v, ?item)"
    by (rule read_visibility; simp)
  have reader: "take_name tab (Atom NameTok name # ?suffix) = Some (i,?suffix)"
    using lookup decl by simp
  have semicolon: "after_token (ty_sym '';'') (ty_sym '';'' # xs) = Some xs" for xs
    by (simp add: after_token_def ty_sym_def)
  have parsed: "read_item (Suc k) tab (nested_module_tokens attrs v name body @ rest) =
       (case ?suffix of Group Curly tokens # tail \<Rightarrow>
          map_option (\<lambda>xs. (attributed_item attrs (IMod v i (Some xs)),tail))
            (read_module_items k (read_item k tab) tokens)
        | _ \<Rightarrow> map_option (Pair (attributed_item attrs (IMod v i None))) (after_token (ty_sym '';'') ?suffix))"
    by (subst read_item.simps(2); simp add: outer vis reader lookup decl attrs(2) Let_def del: read_item.simps)
  show ?thesis
  proof (cases body)
    case None
    have none: "items = None" using children unfolding None by simp
    show ?thesis using parsed[unfolded None] unfolding None none
      by (simp only: option.case append_Cons append_Nil list.case lexeme.case ty_sym_def semicolon[unfolded ty_sym_def] option.map)
  next
    case (Some ts)
    obtain xs where items: "items = Some xs" and read: "read_module_items k (read_item k tab) ts = Some xs"
      using children unfolding Some by auto
    show ?thesis using parsed[unfolded Some] unfolding Some items
      by (simp only: option.case append_Cons append_Nil list.case lexeme.case delim.case read option.map)
  qed

qed


private lemma scan_module_head:
  assumes valid: "list_all attribute_valid attrs" and name: "printed_identifier name"
    and boundary: "c = CHR '' '' \<or> c = CHR '';''"
  shows "lx_scan (function_prefix_steps attrs v + (3 + n))
       ((function_prefix_text attrs v @ ''mod '' @ name) @ c # rest) a st =
       lx_scan n (c # rest) (Atom NameTok name # Atom NameTok ''mod'' # rev (function_prefix_tokens attrs v) @ a) st"
proof -
  have name_start: "\<exists>x xs. name = x # xs \<and> \<not> lx_space x"
    using name by (cases name; auto simp: printed_identifier_def simple_identifier_def
      lx_name_start_def lx_space_def)
  then obtain x xs where spelling: "name = x # xs" and x: "\<not> lx_space x" by blast
  have m: "\<not> lx_space (CHR ''m'')" by (simp add: lx_space_def)
  have word: "printed_identifier ''mod''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have ending: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or>
        c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':''"
    using boundary by blast
  let ?suffix = "name @ c # rest"
  let ?acc = "rev (function_prefix_tokens attrs v) @ a"
  have prefix: "lx_scan (function_prefix_steps attrs v + (3 + n))
        (function_prefix_text attrs v @ ''mod '' @ ?suffix) a st =
        lx_scan (3 + n) (''mod '' @ ?suffix) ?acc st"
    using scan_function_prefix[OF valid m, of v "3+n" "''od '' @ ?suffix" a st]
    by (simp only: append_Cons append_assoc)
  have keyword_end: "CHR '' '' = CHR ''('' \<or> CHR '' '' = CHR '' '' \<or> CHR '' '' = CHR '')'' \<or>
      CHR '' '' = CHR '';'' \<or> CHR '' '' = CHR '','' \<or> CHR '' '' = CHR '':''" by simp
  have fuel: "3 + n = Suc (Suc (Suc n))" by simp
  have mod_name: "lx_scan (3 + n) (''mod '' @ ?suffix) ?acc st =
        lx_scan (Suc (Suc n)) (CHR '' '' # ?suffix) (Atom NameTok ''mod'' # ?acc) st"
    using scan_printed_identifier[OF word keyword_end, where n="Suc (Suc n)"
      and cs="?suffix" and a="?acc" and st=st]
    by (simp only: fuel append_Cons append_Nil append_assoc)
  have gap: "lx_scan (Suc (Suc n)) (CHR '' '' # ?suffix) (Atom NameTok ''mod'' # ?acc) st =
        lx_scan (Suc n) ?suffix (Atom NameTok ''mod'' # ?acc) st"
    unfolding spelling by (simp only: append_Cons scan_space[OF x])
  show ?thesis using trans[OF prefix trans[OF mod_name trans[OF gap scan_printed_identifier[OF name ending]]]]
    by (simp only: append_assoc)
qed

private lemma scan_module_semicolon:
  "lx_scan (Suc n) (CHR '';'' # s) a st = lx_scan n s (ty_sym '';'' # a) st"
  by (cases s; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
    lx_name_start_def lx_digit_def ty_sym_def spelling_view_def Let_def del: lx_scan.simps)

lemma scan_external_module:
  assumes valid: "list_all attribute_valid attrs" and name: "printed_identifier name"
  shows "lx_scan (function_prefix_steps attrs v + (4 + n))
      ((function_prefix_text attrs v @ ''mod '' @ name @ '';'') @ rest) a st =
      lx_scan n rest (rev (nested_module_tokens attrs v name None) @ a) st"
proof -
  have semi: "CHR '';'' = CHR '' '' \<or> CHR '';'' = CHR '';''" by simp
  have fuel: "4 + n = 3 + Suc n" by simp
  have acc: "rev (nested_module_tokens attrs v name None) @ a =
        ty_sym '';'' # Atom NameTok name # Atom NameTok ''mod'' # rev (function_prefix_tokens attrs v) @ a"
    by (simp add: nested_module_tokens_def)
  show ?thesis using scan_module_head[OF valid name semi, of v "Suc n" rest a st]
    by (simp only: fuel acc scan_module_semicolon append_Cons append_assoc append_Nil)
qed

lemma scan_inline_module:
  assumes valid: "list_all attribute_valid attrs" and name: "printed_identifier name"
    and empty: "input = [] \<Longrightarrow> ts = []"
    and start: "input \<noteq> [] \<Longrightarrow> \<exists>c cs. input = c # cs \<and> \<not> lx_space c"
    and scan: "\<And>q s b stack. lx_scan (steps + q) (input @ CHR '' '' # s) b stack =
                            lx_scan q (CHR '' '' # s) (rev ts @ b) stack"
  shows "lx_scan (function_prefix_steps attrs v + (4 + (if input = [] then 2 else steps + 4) + n))
        ((function_prefix_text attrs v @ ''mod '' @ name @ '' '' @ braces input) @ rest) a st =
      lx_scan n rest (rev (nested_module_tokens attrs v name (Some ts)) @ a) st"
proof -
  let ?n = "(if input = [] then 2 else steps + 4) + n"
  let ?text = "braces input @ rest"
  let ?acc = "Atom NameTok name # Atom NameTok ''mod'' # rev (function_prefix_tokens attrs v) @ a"
  have space: "CHR '' '' = CHR '' '' \<or> CHR '' '' = CHR '';''" by simp
  have scanned_head: "lx_scan (function_prefix_steps attrs v + (3 + Suc ?n))
       ((function_prefix_text attrs v @ ''mod '' @ name) @ CHR '' '' # ?text) a st =
       lx_scan (Suc ?n) (CHR '' '' # ?text) ?acc st"
    by (rule scan_module_head[OF valid name space])
  have brace: "\<not> lx_space (CHR ''{'')" by (simp add: lx_space_def)
  have skip: "lx_scan (Suc ?n) (CHR '' '' # ?text) ?acc st = lx_scan ?n ?text ?acc st"
    by (cases "input = []"; simp only: braces_def refl if_True if_False append_Cons append_Nil scan_space[OF brace])
  have fuel: "4 + (if input = [] then 2 else steps + 4) + n = 3 + Suc ?n" by simp
  have result: "rev (nested_module_tokens attrs v name (Some ts)) @ a = Group Curly ts # ?acc"
    by (simp add: nested_module_tokens_def)
  have body: "lx_scan ?n ?text ?acc st = lx_scan n rest (Group Curly ts # ?acc) st"
    by (rule scan_braced_items[where input=input and ts=ts and steps=steps]; fact empty start scan)
  show ?thesis
    using trans[OF scanned_head trans[OF skip body]]
    by (simp only: fuel result append_Cons append_Nil append_assoc)
qed


lemma read_source_mod_item_parts:
  assumes "read_item n tab tokens = Some (attributed_item expected (IMod v i child),rest)"
  obtains fuel head body name_tail where
    "n = Suc fuel"
    "read_attrs n tokens = Some (expected,head)"
    "read_vis head = Some (v,Atom NameTok ''mod'' # body)"
    "take_name tab body = Some (i,name_tail)"
    "list_all is_item_attr expected"
    "(case child of None \<Rightarrow> after_token (ty_sym '';'') name_tail = Some rest
      | Some items \<Rightarrow> (\<exists>ts. name_tail = Group Curly ts # rest \<and>
           read_module_items fuel (read_item fuel tab) ts = Some items))"
proof -
  obtain fuel where n: "n = Suc fuel" using assms by (cases n) auto
  have result: "read_item (Suc fuel) tab tokens = Some (attributed_item expected (IMod v i child),rest)" using assms unfolding n .
  note dispatch = result[unfolded read_item.simps(2)]
  obtain prefix where prefix: "read_attrs (Suc fuel) tokens = Some prefix"
    using dispatch[unfolded Option.bind_eq_Some_conv] by blast
  obtain attrs head where attrs: "read_attrs (Suc fuel) tokens = Some (attrs,head)"
    using prefix by (cases prefix) auto
  note after_attrs = dispatch[simplified attrs Option.bind.simps prod.case]
  obtain visible where visible: "read_vis head = Some visible"
    using after_attrs[unfolded Option.bind_eq_Some_conv] by blast
  obtain vis suffix where vis: "read_vis head = Some (vis,suffix)"
    using visible by (cases visible) auto
  note after_vis = after_attrs[simplified vis Option.bind.simps prod.case]
  obtain tag body where tag: "suffix = Atom NameTok tag # body"
    using after_vis by (cases suffix; auto split: lexeme.splits lex_kind.splits)
  note raw = after_vis[simplified tag list.case lexeme.case lex_kind.case Let_def]
  have supported: "tag = ''mod'' \<and> list_all is_item_attr attrs"
  proof -
    consider (Module) "tag = ''mod''"
      | (Function) "tag = ''fn''"
      | (Structure) "tag = ''struct''"
      | (Enum) "tag = ''enum''"
      | (Import) "tag = ''use''"
      | (Alias) "tag = ''type''"
      | (Implementation) "tag = ''impl''"
      | (Trait) "tag = ''trait''"
      | (Constant) "tag = ''const''"
      | (Other) "tag \<noteq> ''type''" "tag \<noteq> ''fn''" "tag \<noteq> ''struct''" "tag \<noteq> ''enum''"
          "tag \<noteq> ''use''" "tag \<noteq> ''mod''" "tag \<noteq> ''impl''" "tag \<noteq> ''trait''" "tag \<noteq> ''const''"
      by blast
    then show ?thesis
      using raw by cases (auto simp: Option.bind_eq_Some_conv map_option_eq_Some attributed_item_def
        split: if_splits prod.splits option.splits)
  qed
  have mod_name: "tag = ''mod''" and allow: "list_all is_item_attr attrs" using supported by blast+
  note result = raw[simplified mod_name allow]
  obtain name_id name_tail where name: "take_name tab body = Some (name_id,name_tail)"
    using result by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  note after = result[simplified name Option.bind.simps prod.case]
  have parsed: "attrs = expected \<and> vis = v \<and> name_id = i \<and>
      (case child of None \<Rightarrow> after_token (ty_sym '';'') name_tail = Some rest
       | Some items \<Rightarrow> (\<exists>ts. name_tail = Group Curly ts # rest \<and>
            read_module_items fuel (read_item fuel tab) ts = Some items))"
  proof (cases child)
    case None
    show ?thesis using after unfolding None
      by (auto simp: map_option_eq_Some attributed_item_def split: if_splits list.splits lexeme.splits delim.splits;
          metis lexeme_list_front delim.exhaust)
  next
    case (Some items)
    show ?thesis using after unfolding Some
      by (auto simp: map_option_eq_Some attributed_item_def split: if_splits list.splits lexeme.splits delim.splits;
          metis lexeme_list_front delim.exhaust)
  qed
  show ?thesis
    by (rule that[OF n, of head body name_tail]; use attrs vis name tag mod_name allow n parsed in simp_all)
qed

end

end
