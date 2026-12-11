theory Roundtrip_Items
  imports Roundtrip_Fields Roundtrip_Use Roundtrip_Compound_Types Roundtrip_Printed_Functions
begin

record printed_trait_method =
  method_name :: string
  method_id :: sym_id
  method_params :: "(parameter_head \<times> compound_type_form) list"
  method_return :: "compound_type_form option"

hide_const (open) printed_trait_method.fields printed_trait_method.more

context begin

lemma read_many_from_individual_items:
  assumes limit: "length xs \<le> k"
    and nonempty: "\<And>x. x \<in> set xs \<Longrightarrow> tokens x \<noteq> []"
    and parses: "\<And>x rest. x \<in> set xs \<Longrightarrow> read (tokens x @ rest) = Some (ast x, rest)"
  shows "read_many k read (concat (map tokens xs)) = Some (map ast xs)"
  using limit nonempty parses
proof (induction xs arbitrary: k)
  case Nil
  show ?case by (cases k; simp)
next
  case (Cons x xs)
  obtain smaller where k: "k = Suc smaller" using Cons.prems(1) by (cases k; simp)
  have read_rest: "read_many smaller read (concat (map tokens xs)) = Some (map ast xs)"
    using Cons.prems unfolding k by (intro Cons.IH; auto)
  have first: "read (tokens x @ concat (map tokens xs)) =
      Some (ast x, concat (map tokens xs))"
    by (rule Cons.prems(3); simp)
  have present: "tokens x @ concat (map tokens xs) \<noteq> []"
    using Cons.prems(2)[of x] by simp
  show ?case unfolding k
    by (simp only: list.map concat.simps read_many.simps(2) present if_False first read_rest
        Option.bind.simps prod.case option.map)
qed

definition joined_item_steps where
  "joined_item_steps steps xs = sum_list (map steps xs) + (length xs - 1)"

private lemma drop_indent:
  assumes "list_all lx_space sep" and "\<not> lx_space c"
  shows "dropWhile lx_space (sep @ c # rest) = c # rest"
  using assms by (induction sep; simp_all)

private lemma scan_indent:
  assumes ws: "sep \<noteq> []" and all: "list_all lx_space sep" and c: "\<not> lx_space c"
  shows "lx_scan (Suc n) (sep @ c # rest) a st = lx_scan n (c # rest) a st"
proof -
  obtain w ws where eq: "sep = w # ws" using ws by (cases sep) auto
  have w: "lx_space w" and rest: "list_all lx_space ws" using all unfolding eq by simp_all
  show ?thesis unfolding eq
    by (subst lx_scan.simps; simp add: w drop_indent[OF rest c] del: lx_scan.simps)
qed

lemma scan_joined_items:
  assumes ws: "sep \<noteq> []" "list_all lx_space sep"
    and start: "\<And>x. x \<in> set xs \<Longrightarrow> \<exists>c cs. render x = c # cs \<and> \<not> lx_space c"
    and item: "\<And>x n rest a st. x \<in> set xs \<Longrightarrow>
        lx_scan (steps x + n) (render x @ rest) a st =
        lx_scan n rest (rev (tokens x) @ a) st"
  shows "lx_scan (joined_item_steps steps xs + n) (text_join sep (map render xs) @ rest) a st =
     lx_scan n rest (rev (concat (map tokens xs)) @ a) st"
  using start item
proof (induction xs arbitrary: n a)
  case Nil
  show ?case by (simp add: joined_item_steps_def del: lx_scan.simps)
next
  case (Cons x xs)
  let ?render = "text_join sep (map render xs)"
  let ?n = "joined_item_steps steps xs + n"
  let ?acc = "rev (tokens x) @ a"
  note member_starts = Cons.prems(1) and member_scan = Cons.prems(2) and read_tail = Cons.IH
  show ?case
  proof (cases xs)
    case Nil
    then show ?thesis using Cons.prems(2)[of x n rest a st]
      by (simp add: joined_item_steps_def del: lx_scan.simps)
  next
    case (Cons first more)
    have first_mem: "first \<in> set (x # xs)" by (simp add: Cons)
    obtain c cs where eq: "render first = c # cs" and c: "\<not> lx_space c"
      using member_starts[OF first_mem] by blast
    obtain cs' where joined: "?render = c # cs'" unfolding Cons using eq by (cases more; auto)
    have skip: "lx_scan (Suc ?n) (sep @ ?render @ rest) ?acc st = lx_scan ?n (?render @ rest) ?acc st"
      unfolding joined by (simp only: append_Cons scan_indent[OF ws c])
    have read_first: "lx_scan (steps x + Suc ?n) (render x @ sep @ ?render @ rest) a st =
        lx_scan (Suc ?n) (sep @ ?render @ rest) ?acc st"
      using member_scan[of x "Suc ?n" "sep @ ?render @ rest" a st]
      by simp
    have tail_lexes: "lx_scan ?n (?render @ rest) ?acc st =
        lx_scan n rest (rev (concat (map tokens xs)) @ ?acc) st"
      by (rule Cons.IH; use Cons.prems in auto)
    show ?thesis using trans[OF read_first trans[OF skip tail_lexes]] Cons
      by (simp add: joined_item_steps_def add.assoc del: lx_scan.simps)
  qed
qed

lemma joined_item_fuel:
  assumes sep: "sep \<noteq> []" and item: "\<And>x. x \<in> set xs \<Longrightarrow> steps x \<le> length (render x)"
  shows "joined_item_steps steps xs \<le> length (text_join sep (map render xs))"
  using item
proof (induction xs)
  case Nil
  show ?case by (simp add: joined_item_steps_def)
next
  case (Cons x xs)
  have head: "steps x \<le> length (render x)" using Cons.prems by simp
  have tail: "joined_item_steps steps xs \<le> length (text_join sep (map render xs))"
    by (rule Cons.IH; use Cons.prems in auto)
  have gap: "1 \<le> length sep" using sep by (cases sep) simp_all
  show ?case
  proof (cases xs)
    case Nil
    then show ?thesis using head by (simp add: joined_item_steps_def)
  next
    case (Cons a as)
    have quantity: "joined_item_steps steps (x # xs) = steps x + joined_item_steps steps xs + 1"
      unfolding Cons by (simp add: joined_item_steps_def)
    have length_sum: "length (text_join sep (map render (x # xs))) =
        length (render x) + length sep + length (text_join sep (map render xs))"
      unfolding Cons by simp
    show ?thesis unfolding quantity length_sum using tail head gap by arith
  qed
qed

definition constant_item_tokens where
  "constant_item_tokens attrs v s t value =
    function_prefix_tokens attrs v @ Atom NameTok ''const'' # Atom NameTok s #
    ty_sym '':'' # compound_type_tokens t @ ty_sym ''='' # value @ [ty_sym '';'']"

lemma read_constant_item:
  assumes valid: "list_all attribute_valid attrs" and allows: "list_all is_allow attrs"
    and fuel: "length attrs \<le> Suc k"
    and name: "symbol tab s = Some i" and decl: "decl_name s"
    and type: "compound_type_valid tab t" and type_fuel: "2 * weight (compound_type_tokens t) \<le> Suc k"
    and parsed: "read_expr (expression_fuel (value @ ty_sym '';'' # rest)) tab True 0
          (value @ ty_sym '';'' # rest) = Some (e, ty_sym '';'' # rest)"
  shows "read_item (Suc (Suc k)) tab (constant_item_tokens attrs v s t value @ rest) =
    Some (attributed_item attrs (IConst v i (compound_type_ast t) e), rest)"
proof -
  let ?input = "Atom NameTok s # ty_sym '':'' # compound_type_tokens t @ ty_sym ''='' # value @ ty_sym '';'' # rest"
  let ?after = "visibility_tokens v @ Atom NameTok ''const'' # ?input"
  obtain keyword more where after: "?after = Atom NameTok keyword # more"
    by (cases v; auto)
  have fuel_eq: "length attrs + Suc (Suc k - length attrs) = Suc (Suc k)" using fuel by simp
  have attrs: "read_attrs (Suc (Suc k)) (constant_item_tokens attrs v s t value @ rest) =
    Some (attrs, ?after)"
    using read_outer_attributes[OF valid, of "Suc k - length attrs" keyword more]
    by (simp only: constant_item_tokens_def function_prefix_tokens_def append_assoc append_Cons
        append_Nil after fuel_eq)
  have vis: "read_vis ?after = Some (v, Atom NameTok ''const'' # ?input)"
    by (rule read_visibility; simp)
  have type_read: "read_type (Suc k) tab (compound_type_tokens t @ ty_sym ''='' # value @ ty_sym '';'' # rest) =
        Some (compound_type_ast t, ty_sym ''='' # value @ ty_sym '';'' # rest)"
    by (rule read_compound_type_at_boundary[OF type type_fuel]; blast)
  have same: "ty_same_atom (ty_sym x) (ty_sym x)" for x by (simp add: ty_sym_def)
  show ?thesis
    by (subst read_item.simps(2); simp add: attrs vis type_read parsed name decl allows
        after_token_def same del: read_item.simps read_type.simps read_expr.simps)
qed

definition constant_item_text where
  "constant_item_text attrs v s t e =
    function_prefix_text attrs v @ ''const '' @ s @ '': '' @
    compound_type_text t @ '' = '' @ binary_text 0 e @ '';''"

definition constant_item_steps where
  "constant_item_steps attrs v t e =
     function_prefix_steps attrs v + (5 + (compound_type_steps t + (3 + (binary_steps 0 e + 1))))"

private lemma scan_const_name:
  assumes name: "printed_identifier s" and more: "\<not> lx_space c"
  shows "lx_scan (5 + n) (''const '' @ s @ '': '' @ c # rest) a st =
     lx_scan n (c # rest) (ty_sym '':'' # Atom NameTok s # Atom NameTok ''const'' # a) st"
proof -
  have kw: "printed_identifier ''const''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_char_def lx_name_start_def)
  have name_start: "\<exists>x xs. s = x # xs \<and> \<not> lx_space x"
    using name by (cases s; auto simp: printed_identifier_def simple_identifier_def
        lx_space_def lx_name_start_def)
  then obtain x xs where s: "s = x # xs" and x: "\<not> lx_space x" by blast
  have colon: "lx_scan (Suc k) (CHR '':'' # CHR '' '' # input) acc stk =
      lx_scan k (CHR '' '' # input) (ty_sym '':'' # acc) stk" for k input acc stk
    by (subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def
        lx_punctuation_def lx_delim_def ty_sym_def spelling_view_def Let_def del: lx_scan.simps)
  have scan_kw: "lx_scan (Suc k) (''const'' @ CHR '' '' # input) acc stk =
      lx_scan k (CHR '' '' # input) (Atom NameTok ''const'' # acc) stk" for k input acc stk
    by (rule scan_printed_identifier[OF kw]; simp)
  have scan_sep: "lx_scan (Suc k) (s @ CHR '':'' # input) acc stk =
      lx_scan k (CHR '':'' # input) (Atom NameTok s # acc) stk" for k input acc stk
    by (rule scan_printed_identifier[OF name]; simp)
  have skip: "lx_scan (Suc k) (CHR '' '' # s @ input) acc stk =
      lx_scan k (s @ input) acc stk" for k input acc stk
    unfolding s by (simp only: append_Cons scan_space[OF x])
  have fuel: "5 + n = Suc (Suc (Suc (Suc (Suc n))))" by simp
  have src: "''const '' @ s @ '': '' @ c # rest =
      ''const'' @ CHR '' '' # s @ CHR '':'' # CHR '' '' # c # rest" by simp
  show ?thesis unfolding fuel src
    by (simp only: scan_kw skip scan_sep colon scan_space[OF more])
qed

lemma scan_constant_item:
  assumes attrs: "list_all attribute_valid attrs" and name: "printed_identifier s"
    and type: "compound_type_valid tab t" and expr: "binary_tree_valid tab e"
  shows "lx_scan (constant_item_steps attrs v t e + n) (constant_item_text attrs v s t e @ rest) a st =
    lx_scan n rest (rev (constant_item_tokens attrs v s t (binary_tokens 0 e)) @ a) st"
proof -
  let ?val = "binary_text 0 e"
  let ?type = "compound_type_text t"
  let ?semi = "CHR '';'' # rest"
  obtain ec ecs where e_text: "?val = ec # ecs" and ec: "\<not> lx_space ec"
    using binary_start[OF expr, of 0] by blast
  obtain tc tcs where t_text: "?type = tc # tcs" and tc: "\<not> lx_space tc"
    using compound_type_start[OF type] by blast
  have expr_start: "lx_scan (Suc (Suc (Suc k))) ('' = '' @ ?val @ ?semi) acc stk =
        lx_scan k (?val @ ?semi) (ty_sym ''='' # acc) stk" for k acc stk
    by (simp only: e_text append_assoc append_Cons append_Nil scan_assignment_separator[OF ec, unfolded append_Cons append_Nil])
  have type_start: "lx_scan (5 + k) (''const '' @ s @ '': '' @ ?type @ tail) acc stk =
        lx_scan k (?type @ tail) (ty_sym '':'' # Atom NameTok s # Atom NameTok ''const'' # acc) stk"
    for k tail acc stk
    using scan_const_name[OF name tc, of k "tcs @ tail" acc stk]
    by (simp only: t_text append_Cons append_Nil2 append_assoc)
  have prefix: "lx_scan (function_prefix_steps attrs v + k) (function_prefix_text attrs v @ ''const '' @ tail) acc stk =
        lx_scan k (''const '' @ tail) (rev (function_prefix_tokens attrs v) @ acc) stk"
    for k tail acc stk
  proof -
    have c: "\<not> lx_space (CHR ''c'')" by (simp add: lx_space_def)
    show ?thesis using scan_function_prefix[OF attrs c, of v k "''onst '' @ tail" acc stk]
      by (simp only: append_Cons append_assoc)
  qed
  have type_scan: "lx_scan (compound_type_steps t + k) (?type @ '' = '' @ tail) acc stk =
      lx_scan k ('' = '' @ tail) (rev (compound_type_tokens t) @ acc) stk" for k tail acc stk
    using scans[OF compound_type_lexes[OF type] space_ending, where n=k and s="''= '' @ tail" and a=acc and st=stk]
    by (simp only: simp_thms append_Cons append_assoc)
  have expr_scan: "lx_scan (binary_steps 0 e + Suc n) (?val @ ?semi) acc stk =
      lx_scan (Suc n) ?semi (rev (binary_tokens 0 e) @ acc) stk" for acc stk
    using scans[OF binary_lexes[OF expr, of 0], where c="CHR '';''" and n="Suc n" and s=rest and a=acc and st=stk]
    by (simp only: simp_thms)
  let ?n1 = "binary_steps 0 e + Suc n"
  let ?n2 = "Suc (Suc (Suc ?n1))"
  let ?n3 = "compound_type_steps t + ?n2"
  let ?n4 = "5 + ?n3"
  let ?right = "'' = '' @ ?val @ ?semi"
  let ?header = "s @ '': '' @ ?type @ ?right"
  have fuel: "constant_item_steps attrs v t e + n = function_prefix_steps attrs v + ?n4"
    by (simp add: constant_item_steps_def add.assoc)
  let ?p = "rev (function_prefix_tokens attrs v) @ a"
  let ?h = "ty_sym '':'' # Atom NameTok s # Atom NameTok ''const'' # ?p"
  let ?t = "rev (compound_type_tokens t) @ ?h"
  let ?e = "ty_sym ''='' # ?t"
  have all: "lx_scan (function_prefix_steps attrs v + ?n4)
         (function_prefix_text attrs v @ ''const '' @ ?header) a st =
       lx_scan n rest (ty_sym '';'' # rev (binary_tokens 0 e) @ ?e) st"
    by (rule trans[OF prefix trans[OF type_start trans[OF type_scan
        trans[OF expr_start trans[OF expr_scan scan_semicolon]]]]])
  show ?thesis using all
    by (simp only: fuel constant_item_text_def constant_item_tokens_def append_assoc
        rev_append rev.simps append_Cons append_Nil)

qed

private lemma item_word_start:
  "printed_identifier s \<Longrightarrow> \<exists>c cs. s = c # cs \<and> \<not> lx_space c"
  by (cases s; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)

definition named_item_text where
  "named_item_text attrs v kw s = function_prefix_text attrs v @ kw @ '' '' @ s"

definition named_item_tokens where
  "named_item_tokens attrs v kw s = function_prefix_tokens attrs v @ [Atom NameTok kw,Atom NameTok s]"

lemma scan_named_item:
  assumes attrs: "list_all attribute_valid attrs"
    and names: "printed_identifier kw" "printed_identifier s"
    and ending: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':''"
  shows "lx_scan (function_prefix_steps attrs v + (3 + n)) (named_item_text attrs v kw s @ c # rest) a st =
    lx_scan n (c # rest) (rev (named_item_tokens attrs v kw s) @ a) st"
proof -
  obtain x xs where kw: "kw = x # xs" and x: "\<not> lx_space x" using item_word_start[OF names(1)] by blast
  obtain y ys where name: "s = y # ys" and y: "\<not> lx_space y" using item_word_start[OF names(2)] by blast
  let ?right = "s @ c # rest"
  let ?acc = "rev (function_prefix_tokens attrs v) @ a"
  have prefix: "lx_scan (function_prefix_steps attrs v + (3 + n))
       (function_prefix_text attrs v @ kw @ '' '' @ ?right) a st =
       lx_scan (3 + n) (kw @ '' '' @ ?right) ?acc st"
    using scan_function_prefix[OF attrs x, of v "3+n" "xs @ '' '' @ ?right" a st]
    by (simp only: kw append_Cons append_assoc)
  have space: "CHR '' '' = CHR ''('' \<or> CHR '' '' = CHR '' '' \<or> CHR '' '' = CHR '')'' \<or>
      CHR '' '' = CHR '';'' \<or> CHR '' '' = CHR '','' \<or> CHR '' '' = CHR '':''" by simp
  have counts: "3 + n = Suc (Suc (Suc n))" by simp
  have keyword: "lx_scan (3 + n) (kw @ '' '' @ ?right) ?acc st =
      lx_scan (Suc (Suc n)) (CHR '' '' # ?right) (Atom NameTok kw # ?acc) st"
    using scan_printed_identifier[OF names(1) space, of "Suc (Suc n)" ?right ?acc st]
    by (simp only: counts append_Cons append_Nil)
  have gap: "lx_scan (Suc (Suc n)) (CHR '' '' # ?right) (Atom NameTok kw # ?acc) st =
        lx_scan (Suc n) ?right (Atom NameTok kw # ?acc) st"
    unfolding name by (simp only: append_Cons scan_space[OF y])
  show ?thesis using trans[OF prefix trans[OF keyword trans[OF gap scan_printed_identifier[OF names(2) ending]]]]
    by (simp only: named_item_text_def named_item_tokens_def append_assoc rev_append rev.simps append_Cons append_Nil)
qed

definition plain_alias_tokens where
  "plain_alias_tokens attrs v s ty =
      named_item_tokens attrs v ''type'' s @ ty_sym ''='' # ty @ [ty_sym '';'']"

lemma read_plain_alias:
  assumes attrs: "list_all attribute_valid attrs" "list_all is_allow attrs"
    and enough: "length attrs \<le> Suc k"
    and name: "symbol tab s = Some i" "decl_name s"
    and read: "read_type (Suc k) tab (ts @ ty_sym '';'' # rest) = Some (t,ty_sym '';'' # rest)"
  shows "read_item (Suc (Suc k)) tab (plain_alias_tokens attrs v s ts @ rest) =
    Some (attributed_item attrs (IAlias v i [] [] t),rest)"
proof -
  let ?rhs = "ty_sym ''='' # ts @ ty_sym '';'' # rest"
  let ?body = "Atom NameTok s # ?rhs"
  let ?after = "visibility_tokens v @ Atom NameTok ''type'' # ?body"
  have prefix: "read_attrs (Suc (Suc k)) (plain_alias_tokens attrs v s ts @ rest) = Some (attrs,?after)"
    using read_attrs_before_keyword[OF attrs(1) enough, of v "''type''" ?body]
    by (simp only: plain_alias_tokens_def named_item_tokens_def append_assoc append_Cons append_Nil)
  have vis: "read_vis ?after = Some (v,Atom NameTok ''type'' # ?body)"
    by (rule read_visibility; simp)
  have generic: "read_generics (Suc k) tab ?rhs = Some ([],?rhs)"
    by (simp add: read_generics_def ty_sym_def)
  have clause: "read_where (Suc k) tab ?rhs = Some ([],?rhs)"
    by (simp add: read_where_def token_name_def ty_sym_def)
  have eq: "after_token (ty_sym ''='') ?rhs = Some (ts @ ty_sym '';'' # rest)"
    and end_item: "after_token (ty_sym '';'') (ty_sym '';'' # rest) = Some rest"
    by (simp_all add: after_token_def ty_sym_def)
  show ?thesis by (subst read_item.simps(2);
     simp add: prefix vis name attrs(2) generic clause eq end_item read del: read_item.simps read_type.simps)
qed

definition plain_alias_text where
  "plain_alias_text attrs v s t = named_item_text attrs v ''type'' s @ '' = '' @ t @ '';''"

lemma scan_plain_alias:
  assumes attrs: "list_all attribute_valid attrs"
    and name: "printed_identifier s"
    and first: "\<exists>c cs. text = c # cs \<and> \<not> lx_space c"
    and ty: "\<And>k us acc stack. lx_scan (steps+k) (text @ CHR '';'' # us) acc stack =
        lx_scan k (CHR '';'' # us) (rev ts @ acc) stack"
  shows "lx_scan (function_prefix_steps attrs v + (7 + steps) + n) (plain_alias_text attrs v s text @ rest) a st =
       lx_scan n rest (rev (plain_alias_tokens attrs v s ts) @ a) st"
proof -
  let ?content = "text @ CHR '';'' # rest"
  let ?k = "steps + Suc n"
  let ?budget = "Suc (Suc (Suc ?k))"
  let ?acc = "rev (named_item_tokens attrs v ''type'' s) @ a"
  have word: "printed_identifier ''type''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have space: "CHR '' '' = CHR ''('' \<or> CHR '' '' = CHR '' '' \<or> CHR '' '' = CHR '')'' \<or>
      CHR '' '' = CHR '';'' \<or> CHR '' '' = CHR '','' \<or> CHR '' '' = CHR '':''" by simp
  have header: "lx_scan (function_prefix_steps attrs v + (3 + ?budget))
        (named_item_text attrs v ''type'' s @ '' = '' @ ?content) a st =
        lx_scan ?budget ('' = '' @ ?content) ?acc st"
    using scan_named_item[OF attrs word name space, of v ?budget "''= '' @ ?content" a st]
    by (simp only: append_assoc append_Cons)
  obtain c cs where body: "text = c # cs" and c: "\<not> lx_space c" using first by blast
  have shape: "?content = c # (cs @ CHR '';'' # rest)" unfolding body by simp
  have sep: "lx_scan ?budget ('' = '' @ ?content) ?acc st =
      lx_scan ?k ?content (ty_sym ''='' # ?acc) st"
    unfolding shape by (rule scan_assignment_separator[OF c])
  have semicolon: "lx_scan (Suc n) (CHR '';'' # rest) acc st =
      lx_scan n rest (ty_sym '';'' # acc) st" for acc
    by (cases rest; subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def
        lx_punctuation_def lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)
  have fuel: "function_prefix_steps attrs v + (7 + steps) + n = function_prefix_steps attrs v + (3 + ?budget)"
    by (simp add: add.assoc)
  show ?thesis using trans[OF header trans[OF sep trans[OF ty semicolon]]]
    by (simp only: fuel plain_alias_text_def plain_alias_tokens_def append_assoc append_Cons append_Nil
        rev_append rev.simps)
qed

definition plain_struct_tokens where
  "plain_struct_tokens attrs v s f = named_item_tokens attrs v ''struct'' s @ fields_form_tokens f @ struct_end_tokens f"

definition plain_struct_text where
  "plain_struct_text attrs v s f = named_item_text attrs v ''struct'' s @ fields_form_text f @ struct_end_text f"

definition plain_struct_steps where
  "plain_struct_steps attrs v f = function_prefix_steps attrs v + 3 + fields_form_steps f +
     length (struct_end_text f)"

lemma read_plain_struct_item:
  assumes attrs: "list_all attribute_valid attrs" and fuel: "length attrs \<le> Suc k"
    and name: "symbol tab s = Some i" "decl_name s" and fields: "fields_form_valid tab f"
    and budget: "2 * weight (fields_form_tokens f) \<le> Suc k"
  shows "read_item (Suc (Suc k)) tab (plain_struct_tokens attrs v s f @ rest) =
      Some (IStruct attrs v i [] [] (fields_form_ast f),rest)"
proof -
  let ?suffix = "fields_form_tokens f @ struct_end_tokens f @ rest"
  let ?body = "Atom NameTok s # ?suffix"
  let ?after = "visibility_tokens v @ Atom NameTok ''struct'' # ?body"
  have attributes: "read_attrs (Suc (Suc k)) (plain_struct_tokens attrs v s f @ rest) = Some (attrs,?after)"
    using read_attrs_before_keyword[OF attrs fuel, of v "''struct''" ?body]
    by (simp only: plain_struct_tokens_def named_item_tokens_def append_assoc append_Cons append_Nil)
  have vis: "read_vis ?after = Some (v,Atom NameTok ''struct'' # ?body)"
    by (rule read_visibility; simp)
  have no_generics: "read_generics (Suc k) tab ?suffix = Some ([],?suffix)"
    by (cases f; simp add: read_generics_def ty_sym_def)
  have rest: "struct_tail (Suc k) tab ?suffix = Some (([],fields_form_ast f),rest)"
    by (rule read_plain_struct_fields[OF fields budget])
  show ?thesis
    by (subst read_item.simps(2); simp add: attributes vis name no_generics rest del: read_item.simps)
qed

lemma print_plain_struct_item:
  assumes "symbol tab s = Some i" "fields_form_valid tab f"
  shows "item_text tab (IStruct attrs v i [] [] (fields_form_ast f)) = plain_struct_text attrs v s f"
  using print_fields_form[OF assms(2)] printed_name[OF assms(1)]
  by (cases f; simp add: plain_struct_text_def named_item_text_def function_prefix_text_def angles_def where_text_def)

private lemma scan_struct_terminator:
  "lx_scan (length (struct_end_text f) + k) (struct_end_text f @ rest) a st =
      lx_scan k rest (rev (struct_end_tokens f) @ a) st"
proof -
  have semi: "lx_scan (Suc k) (CHR '';'' # rest) a st = lx_scan k rest (ty_sym '';'' # a) st"
    by (cases rest; subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def
        lx_digit_def lx_punctuation_def lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)
  show ?thesis using semi by (cases f; simp del: lx_scan.simps)
qed

lemma scan_plain_struct:
  assumes attrs: "list_all attribute_valid attrs" and name: "printed_identifier s" and fields: "fields_form_valid tab f"
  shows "lx_scan (plain_struct_steps attrs v f + n) (plain_struct_text attrs v s f @ rest) a st =
     lx_scan n rest (rev (plain_struct_tokens attrs v s f) @ a) st"
proof -
  let ?frag = "fields_form_text f @ struct_end_text f @ rest"
  let ?budget = "fields_form_steps f + (length (struct_end_text f) + n)"
  let ?p = "named_item_tokens attrs v ''struct'' s"
  have word: "printed_identifier ''struct''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  obtain c cs where shape: "?frag = c # cs"
    and end_name: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or>
        c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':''"
    by (cases f; auto simp: parens_def enclosure_def)
  have head: "lx_scan (function_prefix_steps attrs v + (3 + ?budget))
      (named_item_text attrs v ''struct'' s @ ?frag) a st =
     lx_scan ?budget ?frag (rev ?p @ a) st"
    using scan_named_item[OF attrs word name end_name, of v ?budget cs a st] by (simp only: shape)
  have parsed: "lx_scan ?budget ?frag (rev ?p @ a) st =
      lx_scan (length (struct_end_text f)+n) (struct_end_text f @ rest)
         (rev (fields_form_tokens f) @ rev ?p @ a) st"
    by (rule scan_fields_form[OF fields])
  show ?thesis using trans[OF head trans[OF parsed scan_struct_terminator]]
    by (simp only: plain_struct_steps_def plain_struct_text_def plain_struct_tokens_def add.assoc
         append_assoc rev_append)
qed

lemma plain_struct_fuel:
  assumes "list_all attribute_valid attrs" "fields_form_valid tab f"
  shows "plain_struct_steps attrs v f \<le> length (plain_struct_text attrs v s f)"
  using function_prefix_fuel[OF assms(1), of v] fields_form_fuel[OF assms(2)]
  by (simp add: plain_struct_steps_def plain_struct_text_def named_item_text_def; arith)

definition item_name_valid where
  "item_name_valid tab s i = (printed_identifier s \<and> decl_name s \<and> symbol tab s = Some i)"

definition variant_form_valid where
  "variant_form_valid tab = (\<lambda>(s,i,f). item_name_valid tab s i \<and> fields_form_valid tab f)"

definition variant_form_ast where
  "variant_form_ast = (\<lambda>(s,i,f). (i,fields_form_ast f))"

definition variant_form_text where
  "variant_form_text = (\<lambda>(s,i,f). s @ fields_form_text f)"

definition variant_form_tokens where
  "variant_form_tokens = (\<lambda>(s,i,f). Atom NameTok s # fields_form_tokens f)"

definition variant_form_steps where
  "variant_form_steps = (\<lambda>(s,i,f). Suc (fields_form_steps f))"

private lemma read_variant_form:
  assumes valid: "variant_form_valid tab x" and fuel: "2 * weight (variant_form_tokens x) \<le> Suc k"
  shows "read_variant (Suc k) tab (variant_form_tokens x) = Some (variant_form_ast x)"
proof -
  obtain s i f where x: "x = (s,i,f)" by (cases x; auto)
  have name: "decl_name s" "symbol tab s = Some i" and field: "fields_form_valid tab f"
    using valid unfolding x variant_form_valid_def item_name_valid_def by simp_all
  have budget: "2 * weight (fields_form_tokens f) \<le> Suc k"
    using fuel unfolding x by (simp add: variant_form_tokens_def; arith)
  show ?thesis unfolding x variant_form_tokens_def variant_form_ast_def read_variant_def
    by (simp add: name read_variant_field_form[OF field budget])
qed

private lemma variant_form_flat:
  "variant_form_tokens x \<noteq> [] \<and> flat_chunk (ty_sym '','') (variant_form_tokens x)"
proof -
  obtain s i f where x: "x = (s,i,f)" by (cases x; auto)
  show ?thesis unfolding x variant_form_tokens_def prod.case
    by (cases f; simp_all add: flat_chunk_def ty_sym_def)
qed

lemma read_variant_forms:
  assumes valid: "list_all (variant_form_valid tab) fs"
    and fuel: "2 * weight (join_tokens (ty_sym '','') (map variant_form_tokens fs)) \<le> Suc k"
  shows "ty_map_options (read_variant (Suc k) tab)
         (ty_csv (join_tokens (ty_sym '','') (map variant_form_tokens fs))) = Some (map variant_form_ast fs)"
proof -
  have flat: "list_all (\<lambda>ts. ts \<noteq> [] \<and> flat_chunk (ty_sym '','') ts) (map variant_form_tokens fs)"
    by (induction fs; simp add: variant_form_flat)
  have read: "list_all (\<lambda>f. read_variant (Suc k) tab (variant_form_tokens f) = Some (variant_form_ast f)) fs"
    unfolding list_all_iff
  proof (intro ballI)
    fix f assume f: "f \<in> set fs"
    have member: "variant_form_tokens f \<in> set (map variant_form_tokens fs)" using f by simp
    have good: "variant_form_valid tab f" using valid f unfolding list_all_iff by blast
    have budget: "2 * weight (variant_form_tokens f) \<le> Suc k"
      using weight_join_contains[OF member, of "ty_sym '',''"] fuel by arith
    show "read_variant (Suc k) tab (variant_form_tokens f) = Some (variant_form_ast f)"
      by (rule read_variant_form[OF good budget])
  qed
  show ?thesis unfolding csv_of_joined_tokens[OF flat]
    by (rule read_complete_list[where reader="read_variant (Suc k) tab" and encode=variant_form_tokens
       and expected=variant_form_ast, OF read])
qed

private lemma variant_name_starts:
  "printed_identifier name \<Longrightarrow> \<exists>c cs. name = c # cs \<and> \<not> lx_space c"
  by (cases name; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)

private lemma variant_form_piece:
  assumes "variant_form_valid tab x"
  shows "piece_valid_before (CHR '' '') variant_form_steps variant_form_text variant_form_tokens x"
proof -
  obtain s i f where x: "x = (s,i,f)" by (cases x; auto)
  have name: "printed_identifier s" and field: "fields_form_valid tab f"
    using assms unfolding x variant_form_valid_def item_name_valid_def by simp_all
  have chars: "\<exists>c cs. s @ fields_form_text f = c # cs \<and> \<not> lx_space c"
    using variant_name_starts[OF name] by auto
  have piece: "lexes_piece_before (CHR '' '') (Suc (fields_form_steps f)) (s @ fields_form_text f)
        (Atom NameTok s # fields_form_tokens f)"
    unfolding lexes_piece_before_def
  proof (intro allI impI)
    fix n a st c rest
    assume delim: "c = CHR '','' \<or> c = CHR '' ''"
    let ?after = "fields_form_text f @ c # rest"
    let ?k = "fields_form_steps f + n"
    obtain z zs where cut: "?after = z # zs"
      and end_name: "z = CHR ''('' \<or> z = CHR '' '' \<or> z = CHR '')'' \<or> z = CHR '';'' \<or> z = CHR '','' \<or> z = CHR '':''"
      using delim by (cases f; auto simp: parens_def enclosure_def)
    have lex_name: "lx_scan (Suc ?k) (s @ ?after) a st = lx_scan ?k ?after (Atom NameTok s # a) st"
      using scan_printed_identifier[OF name end_name, of ?k zs a st]
      by (simp only: cut)
    from trans[OF lex_name scan_fields_form[OF field, of n "c # rest" "Atom NameTok s # a" st]]
    show "lx_scan (Suc (fields_form_steps f) + n) ((s @ fields_form_text f) @ c # rest) a st =
       lx_scan n (c # rest) (rev (Atom NameTok s # fields_form_tokens f) @ a) st"
      by (simp only: append_assoc add_Suc rev.simps append_Cons append_Nil)
  qed
  show ?thesis using piece chars unfolding x piece_valid_before_def variant_form_steps_def variant_form_text_def variant_form_tokens_def
    by (simp only: prod.case; blast)
qed

private lemma print_variant_form:
  assumes "variant_form_valid tab x"
  shows "(case variant_form_ast x of (i,fs) \<Rightarrow> name_text tab i @ fields_text tab fs) = variant_form_text x"
proof -
  obtain s i f where x: "x = (s,i,f)" by (cases x; auto)
  have id: "symbol tab s = Some i" and fields: "fields_form_valid tab f"
    using assms unfolding x variant_form_valid_def item_name_valid_def by simp_all
  show ?thesis unfolding x variant_form_text_def variant_form_ast_def
    by (simp only: prod.case printed_name[OF id] print_fields_form[OF fields])
qed

private lemma variant_form_fuel:
  assumes "variant_form_valid tab x"
  shows "variant_form_steps x \<le> length (variant_form_text x)"
proof -
  obtain s i f where x: "x = (s,i,f)" by (cases x; auto)
  have name: "printed_identifier s" and fields: "fields_form_valid tab f"
    using assms unfolding x variant_form_valid_def item_name_valid_def by simp_all
  obtain c cs where s: "s = c # cs" using variant_name_starts[OF name] by blast
  show ?thesis using fields_form_fuel[OF fields] unfolding x variant_form_steps_def variant_form_text_def s by simp
qed

definition plain_enum_body where
  "plain_enum_body fs = join_tokens (ty_sym '','') (map variant_form_tokens fs)"

definition plain_enum_tokens where
  "plain_enum_tokens attrs v s fs = named_item_tokens attrs v ''enum'' s @ [Group Curly (plain_enum_body fs)]"

definition plain_enum_text where
  "plain_enum_text attrs v s fs = named_item_text attrs v ''enum'' s @ '' '' @ braces (comma_join (map variant_form_text fs))"

definition plain_enum_body_steps where
  "plain_enum_body_steps fs = (if fs = [] then 3 else 5 + comma_list_steps variant_form_steps fs)"

definition plain_enum_steps where
  "plain_enum_steps attrs v fs = function_prefix_steps attrs v + 3 + plain_enum_body_steps fs"

lemma read_plain_enum_item:
  assumes attrs: "list_all attribute_valid attrs" and fuel: "length attrs \<le> Suc k"
    and name: "symbol tab s = Some i" "decl_name s" and fs: "list_all (variant_form_valid tab) fs"
    and budget: "2 * weight (plain_enum_body fs) \<le> Suc k"
  shows "read_item (Suc (Suc k)) tab (plain_enum_tokens attrs v s fs @ rest) =
      Some (IEnum attrs v i [] [] (map variant_form_ast fs),rest)"
proof -
  let ?group = "Group Curly (plain_enum_body fs) # rest"
  let ?body = "Atom NameTok s # ?group"
  let ?after = "visibility_tokens v @ Atom NameTok ''enum'' # ?body"
  have attributes: "read_attrs (Suc (Suc k)) (plain_enum_tokens attrs v s fs @ rest) = Some (attrs,?after)"
    using read_attrs_before_keyword[OF attrs fuel, of v "''enum''" ?body]
    by (simp only: plain_enum_tokens_def named_item_tokens_def append_assoc append_Cons append_Nil)
  have vis: "read_vis ?after = Some (v,Atom NameTok ''enum'' # ?body)" by (rule read_visibility; simp)
  have rows: "ty_map_options (read_variant (Suc k) tab) (ty_csv (plain_enum_body fs)) =
      Some (map variant_form_ast fs)"
    unfolding plain_enum_body_def by (rule read_variant_forms[OF fs budget[unfolded plain_enum_body_def]])
  show ?thesis
    by (subst read_item.simps(2); simp add: attributes vis name read_generics_def read_where_def
         take_block_def rows del: read_item.simps)
qed

private lemma variant_forms_scanned:
  assumes "list_all (variant_form_valid tab) fs"
  shows "list_all (piece_valid_before (CHR '' '') variant_form_steps variant_form_text variant_form_tokens) fs"
  unfolding list_all_iff
proof (intro ballI)
  fix v assume "v \<in> set fs"
  then have good: "variant_form_valid tab v" using assms unfolding list_all_iff by blast
  show "piece_valid_before (CHR '' '') variant_form_steps variant_form_text variant_form_tokens v"
    by (rule variant_form_piece[OF good])
qed

private lemma variant_forms_text_start:
  assumes "list_all (variant_form_valid tab) fs" "fs \<noteq> []"
  shows "\<exists>c cs. comma_join (map variant_form_text fs) = c # cs \<and> \<not> lx_space c"
proof -
  obtain x xs where fs: "fs = x # xs" using assms(2) by (cases fs; auto)
  have good: "piece_valid_before (CHR '' '') variant_form_steps variant_form_text variant_form_tokens x"
    using variant_forms_scanned[OF assms(1)] unfolding fs by simp
  obtain c cs where start: "variant_form_text x = c # cs" "\<not> lx_space c"
    using good unfolding piece_valid_before_def by blast
  show ?thesis unfolding fs using start by (cases xs; simp add: comma_join_def; blast)
qed

private lemma scan_plain_enum_body:
  assumes fs: "list_all (variant_form_valid tab) fs"
  shows "lx_scan (plain_enum_body_steps fs + n) (('' '' @ braces (comma_join (map variant_form_text fs))) @ rest) a st =
    lx_scan n rest (Group Curly (plain_enum_body fs) # a) st"
proof -
  let ?text = "comma_join (map variant_form_text fs)"
  let ?body = "plain_enum_body fs"
  let ?k = "comma_list_steps variant_form_steps fs"
  let ?braces = "if ?text = [] then 2 else ?k + 4"
  have empty: "?text = [] \<longleftrightarrow> fs = []"
    using variant_forms_text_start[OF fs] by (cases fs; auto simp: comma_join_def)
  have scanned: "lx_scan (?braces + n) (braces ?text @ rest) a st = lx_scan n rest (Group Curly ?body # a) st"
  proof (rule scan_braced_items)
    show "?text = [] \<Longrightarrow> ?body = []" by (simp add: empty plain_enum_body_def)
    show "?text \<noteq> [] \<Longrightarrow> \<exists>c cs. ?text = c # cs \<and> \<not> lx_space c"
      by (intro variant_forms_text_start[OF fs]; simp add: empty)
    show "\<And>q s b stack. lx_scan (?k + q) (?text @ CHR '' '' # s) b stack =
          lx_scan q (CHR '' '' # s) (rev ?body @ b) stack"
      unfolding plain_enum_body_def by (rule scan_comma_list_before[OF variant_forms_scanned[OF fs]])
  qed
  obtain cs where braces: "braces ?text = CHR ''{'' # cs" by (cases "?text = []"; auto simp: braces_def)
  have space: "\<not> lx_space (CHR ''{'')" by (simp add: lx_space_def)
  have fuel: "plain_enum_body_steps fs + n = Suc (?braces+n)" by (simp add: plain_enum_body_steps_def empty)
  show ?thesis using scanned
    by (simp only: fuel braces append_Cons append_Nil scan_space[OF space])
qed

lemma scan_plain_enum:
  assumes attrs: "list_all attribute_valid attrs" and name: "printed_identifier s"
    and fs: "list_all (variant_form_valid tab) fs"
  shows "lx_scan (plain_enum_steps attrs v fs + n) (plain_enum_text attrs v s fs @ rest) a st =
     lx_scan n rest (rev (plain_enum_tokens attrs v s fs) @ a) st"
proof -
  let ?remaining = "braces (comma_join (map variant_form_text fs)) @ rest"
  let ?fuel = "plain_enum_body_steps fs + n"
  let ?header = "named_item_tokens attrs v ''enum'' s"
  have enum: "printed_identifier ''enum''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have space: "CHR '' '' = CHR ''('' \<or> CHR '' '' = CHR '' '' \<or> CHR '' '' = CHR '')'' \<or>
    CHR '' '' = CHR '';'' \<or> CHR '' '' = CHR '','' \<or> CHR '' '' = CHR '':''" by simp
  have head: "lx_scan (function_prefix_steps attrs v + (3 + ?fuel))
      (named_item_text attrs v ''enum'' s @ CHR '' '' # ?remaining) a st =
     lx_scan ?fuel (CHR '' '' # ?remaining) (rev ?header @ a) st"
    by (rule scan_named_item[OF attrs enum name space])
  have body: "lx_scan ?fuel (CHR '' '' # ?remaining) (rev ?header @ a) st =
      lx_scan n rest (Group Curly (plain_enum_body fs) # rev ?header @ a) st"
    using scan_plain_enum_body[OF fs, of n rest "rev ?header @ a" st]
    by (simp only: append_Cons append_Nil)
  show ?thesis using trans[OF head body]
    by (simp only: plain_enum_steps_def plain_enum_tokens_def plain_enum_text_def append_assoc
        add.assoc append_Cons append_Nil rev_append rev.simps)
qed

lemma print_plain_enum_item:
  assumes name: "symbol tab s = Some i" and fs: "list_all (variant_form_valid tab) fs"
  shows "item_text tab (IEnum attrs v i [] [] (map variant_form_ast fs)) = plain_enum_text attrs v s fs"
proof -
  have pieces: "map (\<lambda>(n,fields). name_text tab n @ fields_text tab fields) (map variant_form_ast fs) =
                map variant_form_text fs"
    unfolding map_map
  proof (rule map_cong[OF refl])
    fix x assume "x \<in> set fs"
    then have x: "variant_form_valid tab x" using fs unfolding list_all_iff by blast
    show "((\<lambda>(n,fields). name_text tab n @ fields_text tab fields) \<circ> variant_form_ast) x = variant_form_text x"
      by (simp only: comp_apply print_variant_form[OF x])
  qed
  show ?thesis
    by (simp only: item_text.simps pieces printed_name[OF name] plain_enum_text_def named_item_text_def
        function_prefix_text_def list.map angles_def refl if_True where_text_def append_assoc append_Nil append_Cons)
qed

lemma plain_enum_fuel:
  assumes attrs: "list_all attribute_valid attrs" and fs: "list_all (variant_form_valid tab) fs"
  shows "plain_enum_steps attrs v fs \<le> length (plain_enum_text attrs v s fs)"
proof -
  have all: "list_all (\<lambda>x. variant_form_steps x \<le> length (variant_form_text x)) fs"
    unfolding list_all_iff
  proof (intro ballI)
    fix x assume "x \<in> set fs"
    then have x: "variant_form_valid tab x" using fs unfolding list_all_iff by blast
    show "variant_form_steps x \<le> length (variant_form_text x)" by (rule variant_form_fuel[OF x])
  qed
  have steps: "plain_enum_body_steps fs \<le> length ('' '' @ braces (comma_join (map variant_form_text fs)))"
  proof (cases "fs = []")
    case True
    then show ?thesis by (simp add: plain_enum_body_steps_def comma_join_def braces_def)
  next
    case False
    obtain x xs where shape: "comma_join (map variant_form_text fs) = x # xs"
      using variant_forms_text_start[OF fs False] by blast
    have count: "comma_list_steps variant_form_steps fs \<le> length (comma_join (map variant_form_text fs))"
      by (rule comma_list_fuel[where steps=variant_form_steps and representation=variant_form_text, OF all])
    show ?thesis using count unfolding False by (simp add: shape plain_enum_body_steps_def braces_def)
  qed
  show ?thesis using function_prefix_fuel[OF attrs, of v] steps
    by (simp add: plain_enum_steps_def plain_enum_text_def named_item_text_def; arith)
qed

lemma read_printed_item_path:
  assumes valid: "plain_path_valid tab p" and stop: "path_end rest"
  shows "read_path tab (plain_type_tokens p @ rest) = Some (plain_type_ids p,rest)"
proof (cases p)
  case (PlainRelative ns)
  have ready: "written_path_names tab ns" "ns \<noteq> []" using valid unfolding PlainRelative by simp_all
  show ?thesis unfolding PlainRelative plain_type_tokens.simps plain_type_ids.simps
    by (rule read_relative_written_path[OF ready stop])
next
  case (PlainAbsolute root ns)
  have ready: "written_path_names tab ns" "ns \<noteq> []" "symbol tab [] = Some root"
    using valid unfolding PlainAbsolute by simp_all
  show ?thesis unfolding PlainAbsolute plain_type_tokens.simps plain_type_ids.simps append_Cons
    by (rule read_absolute_written_path[OF ready(1,2) stop ready(3)])
qed

lemma print_item_path:
  assumes "plain_path_valid tab p"
  shows "path_text tab (plain_type_ids p) = plain_type_text p"
  using assms by (cases p; simp add: print_relative_written_path print_absolute_written_path)

lemma scan_printed_item_path:
  assumes valid: "plain_path_valid tab p"
    and stop: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or>
      c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']''"
  shows "lx_scan (plain_type_steps p + n) (plain_type_text p @ c # rest) a st =
      lx_scan n (c # rest) (rev (plain_type_tokens p) @ a) st"
proof (cases p)
  case (PlainRelative ns)
  have names: "list_all (\<lambda>name. printed_identifier (fst name)) ns" using valid unfolding PlainRelative by simp
  show ?thesis unfolding PlainRelative plain_type_steps.simps plain_type_text.simps plain_type_tokens.simps
    by (rule scan_relative_path[OF names stop])
next
  case (PlainAbsolute root ns)
  have names: "list_all (\<lambda>name. printed_identifier (fst name)) ns" using valid unfolding PlainAbsolute by simp
  show ?thesis using scan_absolute_path[OF names stop, of n rest a st]
    unfolding PlainAbsolute by (simp only: plain_type_steps.simps plain_type_text.simps plain_type_tokens.simps
        append_assoc add_Suc)
qed

lemma printed_item_path_starts:
  assumes "plain_path_valid tab p"
  shows "\<exists>c cs. plain_type_text p = c # cs \<and> \<not> lx_space c"
proof (cases p)
  case (PlainRelative ns)
  obtain s i tail where shape: "ns = (s,i) # tail"
    using assms unfolding PlainRelative by (cases ns; auto)
  have id: "printed_identifier s" using assms unfolding PlainRelative shape by simp
  obtain c cs where word: "s = c # cs" and start: "\<not> lx_space c"
    using id by (cases s; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)
  show ?thesis unfolding PlainRelative shape using start by (cases tail; simp add: word)
next
  case (PlainAbsolute root ns)
  show ?thesis unfolding PlainAbsolute by (simp add: lx_space_def)
qed

lemma printed_item_path_steps:
  assumes "plain_path_valid tab p"
  shows "plain_type_steps p \<le> length (plain_type_text p)"
proof (cases p)
  case (PlainRelative ns)
  have names: "list_all (\<lambda>e. printed_identifier (fst e)) ns" using assms unfolding PlainRelative by simp
  show ?thesis using relative_path_fuel[OF names] unfolding PlainRelative by simp
next
  case (PlainAbsolute root ns)
  have names: "list_all (\<lambda>e. printed_identifier (fst e)) ns" using assms unfolding PlainAbsolute by simp
  show ?thesis using relative_path_fuel[OF names] unfolding PlainAbsolute by (simp; arith)
qed

definition plain_trait_method_tokens where
  "plain_trait_method_tokens name ps ret =
    [token_name ''fn'', Atom NameTok name, Group Round (function_parameter_tokens ps)] @
      return_form_tokens ret @ [ty_sym '';'']"

definition plain_trait_method_ast where
  "plain_trait_method_ast i ps ret = FnSig i [] (map parameter_ast ps) (map_option compound_type_ast ret) []"

lemma read_plain_trait_method:
  assumes name: "symbol tab name = Some i" "decl_name name"
    and params: "list_all (parameter_valid tab) ps" and params_fuel: "2 * weight (function_parameter_tokens ps) \<le> Suc k"
    and ret: "return_form_valid tab r" and ret_fuel: "2 * weight (return_form_tokens r) \<le> Suc k"
  shows "read_trait_method (Suc k) tab (plain_trait_method_tokens name ps r @ rest) =
      Some (plain_trait_method_ast i ps r, rest)"
proof -
  have args: "ty_map_options (read_param (Suc k) tab) (ty_csv (function_parameter_tokens ps)) =
      Some (map parameter_ast ps)"
    unfolding function_parameter_tokens_def using params_fuel[unfolded function_parameter_tokens_def]
    by (rule read_parameter_list[OF params])
  show ?thesis
  proof (cases r)
    case None
    show ?thesis unfolding None
      by (simp add: plain_trait_method_tokens_def plain_trait_method_ast_def return_form_tokens_def read_trait_method_def
           read_fn_sig_def read_generics_def read_where_def ty_sym_def token_name_def after_token_def args name Let_def)
  next
    case (Some t)
    have t: "compound_type_valid tab t" using ret unfolding Some return_form_valid_def by simp
    have fuel: "2 * weight (compound_type_tokens t) \<le> Suc k"
      using ret_fuel unfolding Some by (simp add: return_form_tokens_def ty_sym_def; arith)
    have parsed: "read_type (Suc k) tab (compound_type_tokens t @ ty_sym '';'' # rest) =
      Some (compound_type_ast t,ty_sym '';'' # rest)"
      by (rule read_compound_type_before_semicolon[OF t fuel])
    show ?thesis unfolding Some
      by (simp add: plain_trait_method_tokens_def plain_trait_method_ast_def return_form_tokens_def read_trait_method_def
           read_fn_sig_def read_generics_def read_where_def ty_sym_def token_name_def after_token_def args name
           parsed[unfolded ty_sym_def] Let_def del: read_type.simps)
  qed
qed

lemma source_plain_trait_method:
  assumes read: "read_trait_method k tab tokens = Some (s,rest)"
  obtains head suffix where
    "tokens = token_name ''fn'' # head"
    "read_fn_sig k tab head = Some (s,ty_sym '';'' # suffix)"
    "suffix = rest"
proof -
  have same_name: "ty_same_atom (token_name ''fn'') t \<Longrightarrow> t = token_name ''fn''" for t
    by (cases t; simp add: token_name_def)
  have same_semi: "ty_same_atom (ty_sym '';'') t \<Longrightarrow> t = ty_sym '';''" for t
    by (cases t; simp add: ty_sym_def)
  obtain head tail where fn: "after_token (token_name ''fn'') tokens = Some head"
    and sig: "read_fn_sig k tab head = Some (s,tail)"
    and semi: "after_token (ty_sym '';'') tail = Some rest"
    using read unfolding read_trait_method_def
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits)
  have head: "tokens = token_name ''fn'' # head" using fn unfolding after_token_def
    by (cases tokens; auto dest: same_name split: if_splits)
  have tail: "tail = ty_sym '';'' # rest" using semi unfolding after_token_def
    by (cases tail; auto dest: same_semi split: if_splits)
  show thesis by (rule that[OF head sig[unfolded tail] refl])
qed


private lemma scan_return_at_separator:
  assumes valid_ret: "return_form_valid tab ret"
    and delimiter: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  shows "lx_scan (return_form_steps ret + n) (return_form_text ret @ c # rest) a st =
    lx_scan n (c # rest) (rev (return_form_tokens ret) @ a) st"
  using valid_ret
proof (cases ret)
  case None
  then show ?thesis by (simp add: return_form_steps_def return_form_text_def return_form_tokens_def optional_text_def del: lx_scan.simps)
next
  case (Some t)
  have valid: "compound_type_valid tab t" using valid_ret Some by (simp add: return_form_valid_def)
  let ?ty = "compound_type_text t"
  let ?n = "compound_type_steps t + n"
  obtain x xs where first: "?ty = x # xs" and x: "\<not> lx_space x" using compound_type_start[OF valid] by blast
  have after_space: "lx_scan (Suc ?n) (CHR '' '' # ?ty @ c # rest) (ty_sym ''->'' # a) st =
       lx_scan ?n (?ty @ c # rest) (ty_sym ''->'' # a) st"
    using scan_space[OF x, of ?n "xs @ c # rest" "ty_sym ''->'' # a" st]
    by (simp only: first append_Cons)
  have ty: "lx_scan ?n (?ty @ c # rest) (ty_sym ''->'' # a) st =
       lx_scan n (c # rest) (rev (compound_type_tokens t) @ ty_sym ''->'' # a) st"
    by (rule scans[OF compound_type_lexes[OF valid] delimiter])
  have arrow: "lx_scan (Suc (Suc (Suc ?n))) ('' -> '' @ ?ty @ c # rest) a st =
      lx_scan (Suc ?n) (CHR '' '' # ?ty @ c # rest) (ty_sym ''->'' # a) st"
  proof -
    have lex: "lx_scan (Suc (Suc ?n)) (''-> '' @ ?ty @ c # rest) a st =
         lx_scan (Suc ?n) (CHR '' '' # ?ty @ c # rest) (ty_sym ''->'' # a) st"
      by (rule scan_arrow)
    show ?thesis using lex[unfolded append_Cons append_Nil]
      by (subst lx_scan.simps; simp add: lx_space_def del: lx_scan.simps)
  qed
  have steps: "3 + compound_type_steps t + n = Suc (Suc (Suc ?n))" by simp
  show ?thesis unfolding Some return_form_steps_def return_form_text_def return_form_tokens_def optional_text_def
    using trans[OF arrow trans[OF after_space ty]]
    by (simp only: steps option.case rev.simps append_Cons append_Nil append_assoc)
qed
definition plain_trait_method_text where
  "plain_trait_method_text name ps ret =
    ''fn '' @ name @ parens (comma_join (map parameter_text ps)) @ return_form_text ret @ '';''"

definition plain_trait_method_steps where
  "plain_trait_method_steps ps ret = 5 + parameter_list_steps ps + return_form_steps ret + 1"

lemma print_plain_trait_method:
  assumes name: "symbol tab s = Some i" and args: "list_all (parameter_valid tab) ps"
    and ret: "return_form_valid tab r"
  shows "signature_text tab (plain_trait_method_ast i ps r) @ '';'' = plain_trait_method_text s ps r"
  using ret parameter_list_text_agrees[OF args]
  by (cases r; simp add: plain_trait_method_ast_def plain_trait_method_text_def where_text_def
       printed_name[OF name] return_form_text_def optional_text_def
       return_form_valid_def print_compound_type angles_def del: map_map)

lemma scan_plain_trait_method:
  assumes name: "printed_identifier s" and params: "list_all (parameter_valid tab) ps"
    and ret: "return_form_valid tab r"
  shows "lx_scan (plain_trait_method_steps ps r + n) (plain_trait_method_text s ps r @ rest) a st =
    lx_scan n rest (rev (plain_trait_method_tokens s ps r) @ a) st"
proof -
  let ?header = "''fn '' @ s @ parens (comma_join (map parameter_text ps))"
  let ?ast = "[token_name ''fn'', Atom NameTok s, Group Round (function_parameter_tokens ps)]"
  let ?return = "return_form_tokens r"
  let ?prefix_fuel = "5 + parameter_list_steps ps"
  let ?tail_fuel = "return_form_steps r + Suc n"
  let ?semi = "CHR '';'' # rest"
  have heading: "lx_scan (?prefix_fuel + ?tail_fuel) (?header @ return_form_text r @ ?semi) a st =
      lx_scan ?tail_fuel (return_form_text r @ ?semi) (rev ?ast @ a) st"
    using scan_function_arguments[OF name params, of ?tail_fuel "return_form_text r @ ?semi" a st]
    by (simp only: rev.simps append_Cons append_Nil append_assoc token_name_def)
  have colon: "CHR '';'' = CHR '' '' \<or> CHR '';'' = CHR '')'' \<or> CHR '';'' = CHR '';'' \<or>
      CHR '';'' = CHR '','' \<or> CHR '';'' = CHR '']''" by simp
  have read_return: "lx_scan ?tail_fuel (return_form_text r @ ?semi) (rev ?ast @ a) st =
      lx_scan (Suc n) ?semi (rev ?return @ rev ?ast @ a) st"
    using scan_return_at_separator[OF ret colon, of "Suc n" rest "rev ?ast @ a" st]
    by (simp only: append_assoc)
  have tail: "lx_scan (Suc n) ?semi (rev ?return @ rev ?ast @ a) st =
      lx_scan n rest (ty_sym '';'' # rev ?return @ rev ?ast @ a) st"
    by (rule scan_semicolon)
  have fuel: "plain_trait_method_steps ps r + n = ?prefix_fuel + ?tail_fuel"
    unfolding plain_trait_method_steps_def by arith
  show ?thesis unfolding fuel plain_trait_method_text_def plain_trait_method_tokens_def
    using trans[OF heading trans[OF read_return tail]]
    by (simp only: rev_append rev.simps append_Cons append_Nil append_assoc)
qed

definition trait_method_valid :: "symtab \<Rightarrow> printed_trait_method \<Rightarrow> bool" where
  "trait_method_valid tab m =
    (item_name_valid tab (method_name m) (method_id m) \<and> list_all (parameter_valid tab) (method_params m) \<and>
     return_form_valid tab (method_return m))"

definition trait_method_ast where
  "trait_method_ast m = plain_trait_method_ast (method_id m) (method_params m) (method_return m)"

definition trait_method_tokens where
  "trait_method_tokens m = plain_trait_method_tokens (method_name m) (method_params m) (method_return m)"

definition trait_method_text where
  "trait_method_text m = plain_trait_method_text (method_name m) (method_params m) (method_return m)"

definition trait_method_steps where
  "trait_method_steps m = plain_trait_method_steps (method_params m) (method_return m)"

lemma read_complete_trait_method:
  assumes valid: "trait_method_valid tab m" and limit: "2 * weight (trait_method_tokens m) \<le> k"
  shows "read_trait_method k tab (trait_method_tokens m @ rest) = Some (trait_method_ast m,rest)"
proof -
  obtain fuel where k: "k = Suc fuel"
    using limit unfolding trait_method_tokens_def plain_trait_method_tokens_def token_name_def
    by (cases k; auto simp: weight_def)
  have found: "symbol tab (method_name m) = Some (method_id m)" and decl: "decl_name (method_name m)"
    and params: "list_all (parameter_valid tab) (method_params m)" and ret: "return_form_valid tab (method_return m)"
    using valid by (simp_all add: trait_method_valid_def item_name_valid_def)
  have size: "weight (trait_method_tokens m) =
      4 + weight (function_parameter_tokens (method_params m)) + weight (return_form_tokens (method_return m))"
    unfolding trait_method_tokens_def plain_trait_method_tokens_def
    by (simp only: weight_nil_cons group_token_count weight_append ty_node_count.simps(1)
        token_name_def ty_sym_def append_Cons append_Nil; arith)
  have params_fuel: "2 * weight (function_parameter_tokens (method_params m)) \<le> Suc fuel"
    and ret_fuel: "2 * weight (return_form_tokens (method_return m)) \<le> Suc fuel"
    using limit unfolding k size by (simp only: add_mult_distrib2; arith)+
  show ?thesis unfolding k trait_method_tokens_def trait_method_ast_def
    by (rule read_plain_trait_method[OF found decl params params_fuel ret ret_fuel])
qed

lemma read_trait_methods:
  assumes valid: "list_all (trait_method_valid tab) ms" and count: "length ms \<le> k"
    and budget: "2 * weight (concat (map trait_method_tokens ms)) \<le> k"
  shows "read_many k (read_trait_method k tab) (concat (map trait_method_tokens ms)) =
    Some (map trait_method_ast ms)"
proof (rule read_many_from_individual_items[OF count])
  fix m
  assume m: "m \<in> set ms"
  show "trait_method_tokens m \<noteq> []" by (simp add: trait_method_tokens_def plain_trait_method_tokens_def)
next
  fix m rest
  assume m: "m \<in> set ms"
  have ready: "trait_method_valid tab m" using valid m unfolding list_all_iff by blast
  have bound: "weight (trait_method_tokens m) \<le> weight (concat (map trait_method_tokens ms))"
    using m by (induction ms; auto simp: weight_append)
  have cost: "2 * weight (trait_method_tokens m) \<le> k" using budget bound by arith
  show "read_trait_method k tab (trait_method_tokens m @ rest) = Some (trait_method_ast m,rest)"
    by (rule read_complete_trait_method[OF ready cost])
qed

lemma scan_trait_method:
  assumes "trait_method_valid tab m"
  shows "lx_scan (trait_method_steps m + n) (trait_method_text m @ rest) a st =
      lx_scan n rest (rev (trait_method_tokens m) @ a) st"
proof -
  have ready: "printed_identifier (method_name m)"
    "list_all (parameter_valid tab) (method_params m)" "return_form_valid tab (method_return m)"
    using assms unfolding trait_method_valid_def item_name_valid_def by simp_all
  show ?thesis unfolding trait_method_steps_def trait_method_text_def trait_method_tokens_def
    by (rule scan_plain_trait_method[OF ready])
qed

lemma trait_method_text_starts:
  "\<exists>c cs. trait_method_text m = c # cs \<and> \<not> lx_space c"
  by (intro exI[of _ "CHR ''f''"]; simp add: trait_method_text_def plain_trait_method_text_def lx_space_def)

definition trait_body_text where
  "trait_body_text ms = text_join '' '' (map trait_method_text ms)"

definition trait_body_tokens where
  "trait_body_tokens ms = concat (map trait_method_tokens ms)"

definition trait_body_steps where
  "trait_body_steps ms = (if ms = [] then 2 else joined_item_steps trait_method_steps ms + 4)"

definition trait_path_header_tokens where
  "trait_path_header_tokens attrs v p = function_prefix_tokens attrs v @ token_name ''trait'' # plain_type_tokens p"

definition trait_path_item_tokens where
  "trait_path_item_tokens attrs v p ms = trait_path_header_tokens attrs v p @ [Group Curly (trait_body_tokens ms)]"

definition trait_path_header_text where
  "trait_path_header_text attrs v p = function_prefix_text attrs v @ ''trait '' @ plain_type_text p"

definition trait_path_item_text where
  "trait_path_item_text attrs v p ms = trait_path_header_text attrs v p @ '' '' @ braces (trait_body_text ms)"

definition trait_path_item_steps where
  "trait_path_item_steps attrs v p ms =
      function_prefix_steps attrs v + (3 + plain_type_steps p + trait_body_steps ms)"

lemma read_trait_path_item:
  assumes attrs: "list_all attribute_valid attrs" and attr_count: "length attrs \<le> Suc k"
    and path: "plain_path_valid tab p"
    and body_count: "length ms \<le> Suc k" and body_budget: "2 * weight (trait_body_tokens ms) \<le> Suc k"
    and methods: "list_all (trait_method_valid tab) ms"
  shows "read_item (Suc (Suc k)) tab (trait_path_item_tokens attrs v p ms @ rest) =
     Some (ITrait attrs v (plain_type_ids p) [] [] [] (map trait_method_ast ms),rest)"
proof -
  let ?group = "Group Curly (trait_body_tokens ms)"
  let ?suffix = "?group # rest"
  let ?header = "plain_type_tokens p @ ?suffix"
  let ?after = "visibility_tokens v @ Atom NameTok ''trait'' # ?header"
  have attributes: "read_attrs (Suc (Suc k)) (trait_path_item_tokens attrs v p ms @ rest) = Some (attrs,?after)"
    using read_attrs_before_keyword[OF attrs attr_count, of v "''trait''" ?header]
    by (simp only: trait_path_item_tokens_def trait_path_header_tokens_def function_prefix_tokens_def
        token_name_def append_assoc append_Cons append_Nil)
  have vis: "read_vis ?after = Some (v,Atom NameTok ''trait'' # ?header)"
    by (rule read_visibility; simp)
  have boundary: "path_end ?suffix" by simp
  have path: "read_path tab ?header = Some (plain_type_ids p,?suffix)"
    by (rule read_printed_item_path[OF path boundary])
  have body: "read_many (Suc k) (read_trait_method (Suc k) tab) (trait_body_tokens ms) = Some (map trait_method_ast ms)"
    using read_trait_methods[OF methods body_count body_budget[unfolded trait_body_tokens_def]]
    unfolding trait_body_tokens_def .
  show ?thesis
    by (subst read_item.simps(2); simp add: attributes vis path body read_generics_def read_where_def
        ty_sym_def token_name_def take_block_def Let_def del: read_item.simps read_many.simps read_path.simps)
qed

lemma print_trait_path_item:
  assumes path: "plain_path_valid tab p" and methods: "list_all (trait_method_valid tab) ms"
  shows "item_text tab (ITrait attrs v (plain_type_ids p) [] [] [] (map trait_method_ast ms)) =
      trait_path_item_text attrs v p ms"
proof -
  have contents: "map (\<lambda>s. signature_text tab s @ '';'') (map trait_method_ast ms) = map trait_method_text ms"
    unfolding map_map
  proof (rule map_cong[OF refl])
    fix x assume x: "x \<in> set ms"
    have pre: "trait_method_valid tab x" using methods x unfolding list_all_iff by blast
    have ready: "symbol tab (method_name x) = Some (method_id x)"
      "list_all (parameter_valid tab) (method_params x)" "return_form_valid tab (method_return x)"
      using pre by (simp_all add: trait_method_valid_def item_name_valid_def)
    show "((\<lambda>s. signature_text tab s @ '';'') \<circ> trait_method_ast) x = trait_method_text x"
      unfolding comp_def trait_method_ast_def trait_method_text_def by (rule print_plain_trait_method[OF ready])
  qed
  show ?thesis by (simp only: item_text.simps contents angles_def where_text_def list.map print_item_path[OF path]
       trait_path_item_text_def trait_path_header_text_def function_prefix_text_def trait_body_text_def
       if_True refl append_Cons append_Nil append_assoc)
qed

private lemma scan_trait_body:
  assumes methods: "list_all (trait_method_valid tab) ms"
  shows "lx_scan (trait_body_steps ms + n) (braces (trait_body_text ms) @ rest) a st =
      lx_scan n rest (Group Curly (trait_body_tokens ms) # a) st"
proof -
  let ?text = "trait_body_text ms"
  let ?body = "trait_body_tokens ms"
  let ?steps = "joined_item_steps trait_method_steps ms"
  let ?fuel = "trait_body_steps ms + n"
  have empty: "?text = [] \<longleftrightarrow> ms = []"
    by (cases ms; simp add: trait_body_text_def trait_method_text_def plain_trait_method_text_def)
  have after_start: "\<exists>c cs. ?text = c # cs \<and> \<not> lx_space c" if "?text \<noteq> []"
    using that unfolding trait_body_text_def
    by (cases ms; simp add: trait_method_text_def plain_trait_method_text_def lx_space_def)
  have inner: "lx_scan (?steps + q) (?text @ CHR '' '' # tail) b stack =
      lx_scan q (CHR '' '' # tail) (rev ?body @ b) stack" for q tail b stack
    unfolding trait_body_text_def trait_body_tokens_def
  proof (rule scan_joined_items)
    show "'' '' \<noteq> []" "list_all lx_space '' ''" by (simp_all add: lx_space_def)
    show "\<And>m. m \<in> set ms \<Longrightarrow> \<exists>c cs. trait_method_text m = c # cs \<and> \<not> lx_space c"
      by (rule trait_method_text_starts)
    fix m j suffix seed frames
    assume "m \<in> set ms"
    with methods have "trait_method_valid tab m" by (simp add: list_all_iff)
    then show "lx_scan (trait_method_steps m + j) (trait_method_text m @ suffix) seed frames =
      lx_scan j suffix (rev (trait_method_tokens m) @ seed) frames"
      by (rule scan_trait_method)
  qed
  show ?thesis
    unfolding trait_body_steps_def empty[symmetric]
  proof (rule scan_braced_items)
    show "?text = [] \<Longrightarrow> ?body = []" by (simp add: empty trait_body_tokens_def)
    show "?text \<noteq> [] \<Longrightarrow> \<exists>c cs. ?text = c # cs \<and> \<not> lx_space c"
      by (rule after_start)
    show "\<And>q tail b stack. lx_scan (?steps + q) (?text @ CHR '' '' # tail) b stack =
      lx_scan q (CHR '' '' # tail) (rev ?body @ b) stack"
      by (rule inner)
  qed
qed

lemma scan_trait_path_item:
  assumes attrs: "list_all attribute_valid attrs" and path: "plain_path_valid tab p"
    and methods: "list_all (trait_method_valid tab) ms"
  shows "lx_scan (trait_path_item_steps attrs v p ms + n) (trait_path_item_text attrs v p ms @ rest) a st =
      lx_scan n rest (rev (trait_path_item_tokens attrs v p ms) @ a) st"
proof -
  let ?head = "rev (function_prefix_tokens attrs v) @ a"
  let ?keyword = "token_name ''trait''"
  let ?path_text = "plain_type_text p"
  let ?path_acc = "rev (plain_type_tokens p) @ ?keyword # ?head"
  let ?brace_text = "braces (trait_body_text ms)"
  let ?brace_fuel = "trait_body_steps ms + n"
  let ?suffix = "CHR '' '' # ?brace_text @ rest"
  let ?path_fuel = "plain_type_steps p + Suc ?brace_fuel"
  let ?end = "?path_text @ ?suffix"
  let ?entry = "''trait '' @ ?end"
  have keyword: "printed_identifier ''trait''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have start: "\<not> lx_space (CHR ''t'')" "\<not> lx_space (CHR ''{'')" by (simp_all add: lx_space_def)
  have prefix: "lx_scan (function_prefix_steps attrs v + Suc (Suc ?path_fuel))
      (function_prefix_text attrs v @ ?entry) a st = lx_scan (Suc (Suc ?path_fuel)) ?entry ?head st"
    using scan_function_prefix[OF attrs start(1), of v "Suc (Suc ?path_fuel)" "''rait '' @ ?end" a st]
    by (simp only: append_Cons append_Nil)
  have kw: "lx_scan (Suc (Suc ?path_fuel)) ?entry ?head st =
      lx_scan (Suc ?path_fuel) (CHR '' '' # ?end) (?keyword # ?head) st"
    using scan_printed_identifier_at_separator[OF keyword, of "CHR '' ''" "Suc ?path_fuel" ?end ?head st]
    by (simp only: token_name_def append_Cons append_Nil simp_thms)
  obtain c cs where starts: "?path_text = c # cs" and c: "\<not> lx_space c"
    using printed_item_path_starts[OF path] by blast
  have space: "lx_scan (Suc ?path_fuel) (CHR '' '' # ?end) (?keyword # ?head) st =
      lx_scan ?path_fuel ?end (?keyword # ?head) st"
    unfolding starts by (simp only: append_Cons scan_space[OF c])
  have name: "lx_scan ?path_fuel ?end (?keyword # ?head) st =
      lx_scan (Suc ?brace_fuel) ?suffix ?path_acc st"
    by (rule scan_printed_item_path[OF path]; simp)
  obtain text_tail where brace: "?brace_text = CHR ''{'' # text_tail"
    by (cases "trait_body_text ms = []"; auto simp: braces_def)
  have gap: "lx_scan (Suc ?brace_fuel) ?suffix ?path_acc st =
      lx_scan ?brace_fuel (?brace_text @ rest) ?path_acc st"
    unfolding brace by (simp only: append_Cons scan_space[OF start(2)])
  have block: "lx_scan ?brace_fuel (?brace_text @ rest) ?path_acc st =
       lx_scan n rest (Group Curly (trait_body_tokens ms) # ?path_acc) st"
    by (rule scan_trait_body[OF methods])
  have fuel: "trait_path_item_steps attrs v p ms + n = function_prefix_steps attrs v + Suc (Suc ?path_fuel)"
    unfolding trait_path_item_steps_def by arith
  show ?thesis using trans[OF prefix trans[OF kw trans[OF space trans[OF name trans[OF gap block]]]]]
    by (simp only: fuel trait_path_item_text_def trait_path_header_text_def trait_path_item_tokens_def
          trait_path_header_tokens_def append_assoc append_Cons append_Nil rev_append rev.simps)
qed

private lemma trait_method_fuel:
  assumes valid: "trait_method_valid tab m"
  shows "trait_method_steps m \<le> length (trait_method_text m)"
proof -
  obtain s i ps r where form: "m = \<lparr>method_name = s, method_id = i, method_params = ps, method_return = r\<rparr>"
    by (cases m; auto)
  have name: "printed_identifier s" and params: "list_all (parameter_valid tab) ps" and ret: "return_form_valid tab r"
    using valid unfolding form by (simp_all add: trait_method_valid_def item_name_valid_def)
  have bound: "return_form_steps r \<le> length (return_form_text r)"
  proof (cases r)
    case None
    then show ?thesis by (simp add: return_form_steps_def return_form_text_def optional_text_def)
  next
    case (Some t)
    have t: "compound_type_valid tab t" using ret unfolding Some return_form_valid_def by simp
    show ?thesis using compound_type_text_fuel[OF t] unfolding Some
      by (simp add: return_form_steps_def return_form_text_def optional_text_def)
  qed
  show ?thesis using bound parameter_list_steps_bound[OF params]
    unfolding form trait_method_steps_def trait_method_text_def
    by (simp add: plain_trait_method_steps_def plain_trait_method_text_def parens_def enclosure_def; arith)
qed

lemma trait_path_item_fuel:
  assumes attrs: "list_all attribute_valid attrs" and path: "plain_path_valid tab p"
    and methods: "list_all (trait_method_valid tab) ms"
  shows "trait_path_item_steps attrs v p ms \<le> length (trait_path_item_text attrs v p ms)"
proof -
  have list_limit: "joined_item_steps trait_method_steps ms \<le> length (trait_body_text ms)"
    unfolding trait_body_text_def
  proof (rule joined_item_fuel)
    show "'' '' \<noteq> []" by simp
    fix m assume "m \<in> set ms"
    with methods have "trait_method_valid tab m" by (simp add: list_all_iff)
    then show "trait_method_steps m \<le> length (trait_method_text m)" by (rule trait_method_fuel)
  qed
  have empty: "trait_body_text ms = [] \<longleftrightarrow> ms = []"
    by (cases ms; simp add: trait_body_text_def trait_method_text_def plain_trait_method_text_def)
  have body: "trait_body_steps ms \<le> length (braces (trait_body_text ms))"
    using list_limit unfolding trait_body_steps_def empty[symmetric] by (simp add: braces_def)
  show ?thesis using body printed_item_path_steps[OF path] function_prefix_fuel[OF attrs, of v]
    by (simp add: trait_path_item_steps_def trait_path_item_text_def trait_path_header_text_def; arith)
qed

lemma method_count_within_weight:
  "length ms \<le> weight (trait_body_tokens ms)"
proof (induction ms)
  case Nil
  then show ?case by (simp add: trait_body_tokens_def)
next
  case (Cons m ms)
  have "1 \<le> weight (trait_method_tokens m)"
    by (simp add: trait_method_tokens_def plain_trait_method_tokens_def token_name_def; arith)
  then show ?case using Cons.IH unfolding trait_body_tokens_def by (simp; arith)
qed

datatype item_form =
    FunctionForm "attr list" vis string sym_id "(parameter_head \<times> compound_type_form) list"
      "compound_type_form option" printed_block_form
  | ConstantForm "attr list" vis string sym_id compound_type_form binary_tree
  | AliasForm "attr list" vis string sym_id compound_type_form
  | UseForm "attr list" vis use_form
  | StructForm "attr list" vis string sym_id fields_form
  | EnumForm "attr list" vis string sym_id "(string \<times> sym_id \<times> fields_form) list"
  | TraitForm "attr list" vis plain_type_path "printed_trait_method list"

fun form_attrs where
  "form_attrs (FunctionForm attrs v s i ps r form_body) = attrs"
| "form_attrs (ConstantForm attrs v s i t e) = attrs"
| "form_attrs (AliasForm attrs v s i t) = attrs"
| "form_attrs (UseForm attrs v t) = attrs"
| "form_attrs (StructForm attrs v s i f) = attrs"
| "form_attrs (EnumForm attrs v s i fs) = attrs"
| "form_attrs (TraitForm attrs v p ms) = attrs"

fun item_form_valid where
  "item_form_valid tab (FunctionForm attrs v s i ps r form_body) =
    (list_all attribute_valid attrs \<and> item_name_valid tab s i \<and> return_form_valid tab r
     \<and> printed_block_valid tab form_body \<and> list_all (parameter_valid tab) ps)"
| "item_form_valid tab (ConstantForm attrs v s i t e) =
    (list_all attribute_valid attrs \<and> list_all is_allow attrs \<and> item_name_valid tab s i
     \<and> compound_type_valid tab t \<and> binary_tree_valid tab e)"
| "item_form_valid tab (AliasForm attrs v s i t) =
    (list_all attribute_valid attrs \<and> list_all is_allow attrs \<and> item_name_valid tab s i
      \<and> compound_type_valid tab t)"
| "item_form_valid tab (UseForm attrs v t) = (list_all attribute_valid attrs \<and> list_all is_allow attrs \<and> use_valid tab t)"
| "item_form_valid tab (StructForm attrs v s i f) =
    (list_all attribute_valid attrs \<and> item_name_valid tab s i \<and> fields_form_valid tab f)"
| "item_form_valid tab (EnumForm attrs v s i fs) =
    (list_all attribute_valid attrs \<and> item_name_valid tab s i \<and> list_all (variant_form_valid tab) fs)"
| "item_form_valid tab (TraitForm attrs v p ms) =
    (list_all attribute_valid attrs \<and> plain_path_valid tab p \<and> list_all (trait_method_valid tab) ms)"

fun item_form_ast where
  "item_form_ast (FunctionForm attrs v s i ps r form_body) =
     IFn (FnDecl attrs v (FnSig i [] (map parameter_ast ps) (map_option compound_type_ast r) []) (printed_block_ast form_body))"
| "item_form_ast (ConstantForm attrs v s i t e) = attributed_item attrs (IConst v i (compound_type_ast t) (binary_ast e))"
| "item_form_ast (AliasForm attrs v s i t) = attributed_item attrs (IAlias v i [] [] (compound_type_ast t))"
| "item_form_ast (UseForm attrs v t) = attributed_item attrs (IUse v (use_form_ast t))"
| "item_form_ast (StructForm attrs v s i f) = IStruct attrs v i [] [] (fields_form_ast f)"
| "item_form_ast (EnumForm attrs v s i fs) = IEnum attrs v i [] [] (map variant_form_ast fs)"
| "item_form_ast (TraitForm attrs v p ms) = ITrait attrs v (plain_type_ids p) [] [] [] (map trait_method_ast ms)"

fun item_form_text where
  "item_form_text (FunctionForm attrs v s i ps r form_body) = qualified_printed_function_text attrs v s ps r form_body"
| "item_form_text (ConstantForm attrs v s i t e) = constant_item_text attrs v s t e"
| "item_form_text (AliasForm attrs v s i t) = plain_alias_text attrs v s (compound_type_text t)"
| "item_form_text (UseForm attrs v t) = use_item_text attrs v t"
| "item_form_text (StructForm attrs v s i f) = plain_struct_text attrs v s f"
| "item_form_text (EnumForm attrs v s i fs) = plain_enum_text attrs v s fs"
| "item_form_text (TraitForm attrs v p ms) = trait_path_item_text attrs v p ms"

fun item_form_tokens where
  "item_form_tokens (FunctionForm attrs v s i ps r form_body) = qualified_printed_function_tokens attrs v s ps r form_body"
| "item_form_tokens (ConstantForm attrs v s i t e) = constant_item_tokens attrs v s t (binary_tokens 0 e)"
| "item_form_tokens (AliasForm attrs v s i t) = plain_alias_tokens attrs v s (compound_type_tokens t)"
| "item_form_tokens (UseForm attrs v t) = use_item_tokens attrs v t"
| "item_form_tokens (StructForm attrs v s i f) = plain_struct_tokens attrs v s f"
| "item_form_tokens (EnumForm attrs v s i fs) = plain_enum_tokens attrs v s fs"
| "item_form_tokens (TraitForm attrs v p ms) = trait_path_item_tokens attrs v p ms"

fun item_form_steps where
  "item_form_steps (FunctionForm attrs v s i ps r form_body) = qualified_printed_function_steps attrs v ps r form_body"
| "item_form_steps (ConstantForm attrs v s i t e) = constant_item_steps attrs v t e"
| "item_form_steps (AliasForm attrs v s i t) = function_prefix_steps attrs v + (7 + compound_type_steps t)"
| "item_form_steps (UseForm attrs v t) = use_item_steps attrs v t"
| "item_form_steps (StructForm attrs v s i f) = plain_struct_steps attrs v f"
| "item_form_steps (EnumForm attrs v s i fs) = plain_enum_steps attrs v fs"
| "item_form_steps (TraitForm attrs v p ms) = trait_path_item_steps attrs v p ms"

lemma read_item_form:
  assumes valid: "item_form_valid tab form" and enough: "length (form_attrs form) \<le> Suc k"
        "2 * weight (item_form_tokens form) \<le> Suc k"
  shows "read_item (Suc (Suc k)) tab (item_form_tokens form @ rest) = Some (item_form_ast form, rest)"
proof (cases form)
  case (FunctionForm attrs v s i ps r form_body)
  then have attrs: "list_all attribute_valid attrs" and fuel: "length attrs \<le> Suc k"
    and lookup: "symbol tab s = Some i" and name: "decl_name s" and r: "return_form_valid tab r"
    and body: "printed_block_valid tab form_body" and params: "list_all (parameter_valid tab) ps"
    using valid enough by (simp_all add: item_name_valid_def)
  have ret_fuel: "2 * weight (return_form_tokens r) \<le> Suc k"
    using enough(2) unfolding FunctionForm
    by (simp add: qualified_printed_function_tokens_def printed_body_function_tokens_def weight_append; arith)
  have params_fuel: "2 * weight (function_parameter_tokens ps) \<le> Suc k"
    using enough(2) unfolding FunctionForm item_form_tokens.simps
    by (simp only: qualified_printed_function_tokens_def printed_body_function_tokens_def weight_append weight_nil_cons group_token_count; arith)
  show ?thesis using read_qualified_printed_function[OF attrs fuel lookup name r body params ret_fuel params_fuel, of v rest]
    by (simp only: FunctionForm item_form_tokens.simps item_form_ast.simps)
next
  case (ConstantForm attrs v s i t e)
  then have attrs: "list_all attribute_valid attrs" "list_all is_allow attrs"
    and fuel: "length attrs \<le> Suc k" and lookup: "symbol tab s = Some i" and name: "decl_name s"
    and t: "compound_type_valid tab t" and e: "binary_tree_valid tab e"
    using valid enough by (simp_all add: item_name_valid_def)
  let ?rest = "ty_sym '';'' # rest"
  let ?ts = "binary_tokens 0 e @ ?rest"
  have size: "4 * weight (binary_tokens 0 e) + 2 \<le> expression_fuel ?ts"
    unfolding expression_fuel_def ty_fuel_def weight_def[symmetric]
    using weight_append[of "binary_tokens 0 e" ?rest] by (simp add: ty_sym_def add.assoc)
  have boundary: "operator_boundary 0 ?rest" by (simp add: ty_sym_def)
  have parsed: "read_expr (expression_fuel ?ts) tab True 0 ?ts = Some (binary_ast e, ?rest)"
    by (rule read_binary_tokens[OF e size boundary])
  have type_fuel: "2 * weight (compound_type_tokens t) \<le> Suc k"
    using enough(2) unfolding ConstantForm item_form_tokens.simps constant_item_tokens_def by (simp; arith)
  show ?thesis using read_constant_item[OF attrs fuel lookup name t type_fuel parsed, of v]
    by (simp only: ConstantForm item_form_tokens.simps item_form_ast.simps)
next
  case (AliasForm attrs v s i t)
  then have attrs: "list_all attribute_valid attrs" "list_all is_allow attrs"
    and fuel: "length attrs \<le> Suc k" and name: "symbol tab s = Some i" "decl_name s"
    and ty: "compound_type_valid tab t"
    using valid enough by (simp_all add: item_name_valid_def)
  have bound: "2 * weight (compound_type_tokens t) \<le> Suc k"
    using enough(2) unfolding AliasForm item_form_tokens.simps plain_alias_tokens_def
    by (simp add: add.assoc; arith)
  show ?thesis unfolding AliasForm item_form_tokens.simps item_form_ast.simps
    by (rule read_plain_alias[OF attrs fuel name read_compound_type_before_semicolon[OF ty bound]])
next
  case (UseForm attrs v t)
  have attrs: "list_all attribute_valid attrs" "list_all is_allow attrs"
    and good: "use_valid tab t" using valid unfolding UseForm by simp_all
  have enough_attrs: "length attrs \<le> Suc k" using enough(1) unfolding UseForm by simp
  have enough_tree: "weight (use_form_tokens t) \<le> Suc k"
    using enough(2) unfolding UseForm item_form_tokens.simps use_item_tokens_def
    by (simp add: add.assoc; arith)
  show ?thesis unfolding UseForm item_form_tokens.simps item_form_ast.simps
    by (rule read_use_item[OF attrs enough_attrs enough_tree good])
next
  case (StructForm attrs v s i f)
  then have attrs: "list_all attribute_valid attrs" and fuel: "length attrs \<le> Suc k"
    and name: "symbol tab s = Some i" "decl_name s" and fields: "fields_form_valid tab f"
    using valid enough by (simp_all add: item_name_valid_def)
  have budget: "2 * weight (fields_form_tokens f) \<le> Suc k"
    using enough(2) unfolding StructForm item_form_tokens.simps plain_struct_tokens_def by (simp; arith)
  show ?thesis unfolding StructForm item_form_tokens.simps item_form_ast.simps
    by (rule read_plain_struct_item[OF attrs fuel name fields budget])
next
  case (EnumForm attrs v s i fs)
  then have attrs: "list_all attribute_valid attrs" and fuel: "length attrs \<le> Suc k"
    and name: "symbol tab s = Some i" "decl_name s" and variants: "list_all (variant_form_valid tab) fs"
    using valid enough by (simp_all add: item_name_valid_def)
  have budget: "2 * weight (plain_enum_body fs) \<le> Suc k"
    using enough(2) unfolding EnumForm item_form_tokens.simps plain_enum_tokens_def
    by (simp only: weight_append weight_nil_cons group_token_count; arith)
  show ?thesis unfolding EnumForm item_form_tokens.simps item_form_ast.simps
    by (rule read_plain_enum_item[OF attrs fuel name variants budget])
next
  case (TraitForm attrs v p ms)
  then have attrs: "list_all attribute_valid attrs" and count: "length attrs \<le> Suc k"
    and path: "plain_path_valid tab p" and methods: "list_all (trait_method_valid tab) ms"
    using valid enough by simp_all
  have budget: "2 * weight (trait_body_tokens ms) \<le> Suc k"
    using enough(2) unfolding TraitForm item_form_tokens.simps trait_path_item_tokens_def
    by (simp only: weight_append weight_nil_cons group_token_count; arith)
  have bodies: "length ms \<le> Suc k" using method_count_within_weight[of ms] budget by arith
  show ?thesis unfolding TraitForm item_form_tokens.simps item_form_ast.simps
    by (rule read_trait_path_item[OF attrs count path bodies budget methods])
qed

lemma scan_item_form:
  assumes valid: "item_form_valid tab form"
  shows "lx_scan (item_form_steps form + n) (item_form_text form @ rest) a st =
    lx_scan n rest (rev (item_form_tokens form) @ a) st"
proof (cases form)
  case (FunctionForm attrs v s i ps r form_body)
  then have attrs: "list_all attribute_valid attrs" and name: "printed_identifier s" and r: "return_form_valid tab r"
    and body: "printed_block_valid tab form_body" and params: "list_all (parameter_valid tab) ps"
    using valid by (simp_all add: item_name_valid_def)
  show ?thesis unfolding FunctionForm item_form_steps.simps item_form_text.simps item_form_tokens.simps
    by (rule scan_qualified_printed_function[OF attrs name r body params])
next
  case (ConstantForm attrs v s i t e)
  then have attrs: "list_all attribute_valid attrs" and name: "printed_identifier s"
    and t: "compound_type_valid tab t" and e: "binary_tree_valid tab e"
    using valid by (simp_all add: item_name_valid_def)
  show ?thesis unfolding ConstantForm item_form_steps.simps item_form_text.simps item_form_tokens.simps
    by (rule scan_constant_item[OF attrs name t e])
next
  case (AliasForm attrs v s i t)
  then have attrs: "list_all attribute_valid attrs" and name: "printed_identifier s"
    and ty: "compound_type_valid tab t" using valid by (simp_all add: item_name_valid_def)
  have scan_type: "\<And>k us acc stack.
      lx_scan (compound_type_steps t + k) (compound_type_text t @ CHR '';'' # us) acc stack =
      lx_scan k (CHR '';'' # us) (rev (compound_type_tokens t) @ acc) stack"
    by (rule scans[OF compound_type_lexes[OF ty]]; simp)
  show ?thesis unfolding AliasForm item_form_steps.simps item_form_text.simps item_form_tokens.simps
    by (rule scan_plain_alias[OF attrs name compound_type_start[OF ty] scan_type])
next
  case (UseForm attrs v t)
  then have "list_all attribute_valid attrs" "use_valid tab t" using valid by simp_all
  then show ?thesis unfolding UseForm item_form_steps.simps item_form_text.simps item_form_tokens.simps
    by (rule scan_use_item)
next
  case (StructForm attrs v s i f)
  then have "list_all attribute_valid attrs" "printed_identifier s" "fields_form_valid tab f"
    using valid by (simp_all add: item_name_valid_def)
  then show ?thesis unfolding StructForm item_form_steps.simps item_form_text.simps item_form_tokens.simps
    by (rule scan_plain_struct)
next
  case (EnumForm attrs v s i fs)
  then have "list_all attribute_valid attrs" "printed_identifier s" "list_all (variant_form_valid tab) fs"
    using valid by (simp_all add: item_name_valid_def)
  then show ?thesis unfolding EnumForm item_form_steps.simps item_form_text.simps item_form_tokens.simps
    by (rule scan_plain_enum)
next
  case (TraitForm attrs v p ms)
  then have "list_all attribute_valid attrs" "plain_path_valid tab p" "list_all (trait_method_valid tab) ms"
    using valid by simp_all
  then show ?thesis unfolding TraitForm item_form_steps.simps item_form_text.simps item_form_tokens.simps
    by (rule scan_trait_path_item)
qed

private lemma prefix_start:
  assumes c: "\<not> lx_space c" "c \<noteq> CHR 0xEF"
  shows "\<exists>x xs. function_prefix_text attrs v @ c # rest = x # xs \<and>
       \<not> lx_space x \<and> x \<noteq> CHR 0xEF"
proof (cases attrs)
  case Nil
  then show ?thesis using c by (cases v; simp add: lx_space_def function_prefix_text_def)
next
  case (Cons a as)
  then show ?thesis by (cases a; simp add: lx_space_def function_prefix_text_def)
qed

lemma item_form_start:
  "\<exists>c cs. item_form_text form = c # cs \<and> \<not> lx_space c \<and> c \<noteq> CHR 0xEF"
proof (cases form)
  case (FunctionForm attrs v s i ps r form_body)
  have c: "\<not> lx_space (CHR ''f'')" "CHR ''f'' \<noteq> CHR 0xEF" by (simp_all add: lx_space_def)
  show ?thesis
    unfolding FunctionForm item_form_text.simps qualified_printed_function_text_def printed_body_function_text_def
    using prefix_start[OF c, of attrs v "''n '' @ s @ parens (comma_join (map parameter_text ps))
      @ return_form_text r @ '' '' @ braces (printed_block_content form_body)"]
    by (simp only: append_Cons append_assoc)
next
  case (ConstantForm attrs v s i t e)
  have c: "\<not> lx_space (CHR ''c'')" "CHR ''c'' \<noteq> CHR 0xEF" by (simp_all add: lx_space_def)
  show ?thesis
    unfolding ConstantForm item_form_text.simps constant_item_text_def
    using prefix_start[OF c, of attrs v "''onst '' @ s @ '': '' @ compound_type_text t
       @ '' = '' @ binary_text 0 e @ '';''"]
    by (simp only: append_Cons append_assoc)
next
  case (AliasForm attrs v s i t)
  have c: "\<not> lx_space (CHR ''t'')" "CHR ''t'' \<noteq> CHR 0xEF" by (simp_all add: lx_space_def)
  show ?thesis unfolding AliasForm item_form_text.simps plain_alias_text_def named_item_text_def
    using prefix_start[OF c, of attrs v "''ype '' @ s @ '' = '' @ compound_type_text t @ '';''"]
    by (simp only: append_Cons append_assoc append_Nil)
next
  case (UseForm attrs v t)
  have c: "\<not> lx_space (CHR ''u'')" "CHR ''u'' \<noteq> CHR 0xEF" by (simp_all add: lx_space_def)
  show ?thesis unfolding UseForm item_form_text.simps use_item_text_def
    using prefix_start[OF c, of attrs v "''se '' @ use_form_text t @ '';''"]
    by (simp only: append_Cons append_assoc append_Nil)
next
  case (StructForm attrs v s i f)
  have ch: "\<not> lx_space (CHR ''s'')" "CHR ''s'' \<noteq> CHR 0xEF" by (simp_all add: lx_space_def)
  show ?thesis unfolding StructForm item_form_text.simps plain_struct_text_def named_item_text_def
    using prefix_start[OF ch, of attrs v "''truct '' @ s @ fields_form_text f @ struct_end_text f"]
    by (simp only: append_Cons append_assoc append_Nil)
next
  case (EnumForm attrs v s i fs)
  have ch: "\<not> lx_space (CHR ''e'')" "CHR ''e'' \<noteq> CHR 0xEF" by (simp_all add: lx_space_def)
  show ?thesis unfolding EnumForm item_form_text.simps plain_enum_text_def named_item_text_def
    using prefix_start[OF ch, of attrs v "''num '' @ s @ '' '' @ braces (comma_join (map variant_form_text fs))"]
    by (simp only: append_Cons append_assoc append_Nil)
next
  case (TraitForm attrs v p ms)
  have ch: "\<not> lx_space (CHR ''t'')" "CHR ''t'' \<noteq> CHR 0xEF" by (simp_all add: lx_space_def)
  show ?thesis unfolding TraitForm item_form_text.simps trait_path_item_text_def trait_path_header_text_def
    using prefix_start[OF ch, of attrs v "''rait '' @ plain_type_text p @ '' '' @ braces (trait_body_text ms)"]
    by (simp only: append_Cons append_assoc append_Nil)
qed

lemma item_form_nonempty_tokens: "item_form_tokens form \<noteq> []"
  by (cases form; simp add: qualified_printed_function_tokens_def printed_body_function_tokens_def constant_item_tokens_def plain_alias_tokens_def plain_struct_tokens_def plain_enum_tokens_def named_item_tokens_def use_item_tokens_def
      trait_path_item_tokens_def trait_path_header_tokens_def)

lemma item_form_attribute_count:
  "length (form_attrs form) \<le> length (item_form_tokens form)"
proof -
  have count: "length (outer_attribute_tokens attrs) = 2 * length attrs" for attrs
    by (induction attrs) (simp_all add: outer_attribute_tokens_def)
  show ?thesis by (cases form; simp add: qualified_printed_function_tokens_def constant_item_tokens_def plain_alias_tokens_def plain_struct_tokens_def plain_enum_tokens_def named_item_tokens_def use_item_tokens_def
      trait_path_item_tokens_def trait_path_header_tokens_def
      function_prefix_tokens_def count)
qed

lemma print_item_form:
  assumes valid: "item_form_valid tab form"
  shows "item_text tab (item_form_ast form) = item_form_text form"
proof (cases form)
  case (FunctionForm attrs v s i ps r form_body)
  then have name: "symbol tab s = Some i" and ret: "return_form_valid tab r"
    and block: "printed_block_valid tab form_body" and params: "list_all (parameter_valid tab) ps"
    using valid by (simp_all add: item_name_valid_def)
  have ret_text: "optional_text '' -> '' (type_text tab) (map_option compound_type_ast r) = return_form_text r"
    using ret unfolding return_form_text_def return_form_valid_def
    by (cases r; auto simp: optional_text_def print_compound_type)
  have unprefixed: "function_text tab (FnDecl [] Priv (FnSig i [] (map parameter_ast ps) (map_option compound_type_ast r) []) (printed_block_ast form_body)) =
      printed_body_function_text s ps r form_body"
    apply (simp only: function_text.simps signature_text.simps)
    apply (subst parameter_list_text_agrees[OF params])
    apply (subst ret_text)
    by (simp add: where_text_def printed_name[OF name] print_printed_block[OF block]
        angles_def printed_body_function_text_def)
  show ?thesis
    unfolding FunctionForm item_form_ast.simps item_form_text.simps item_text.simps
    by (simp only: function_text_with_prefix[of tab attrs v] unprefixed qualified_printed_function_text_def)
next
  case (ConstantForm attrs v s i t e)
  then have name: "symbol tab s = Some i" and t: "compound_type_valid tab t" and e: "binary_tree_valid tab e"
    using valid by (simp_all add: item_name_valid_def)
  show ?thesis using print_compound_type[OF t]
    by (simp add: ConstantForm constant_item_text_def print_binary[OF e] function_prefix_text_def
        attributed_item_def printed_name[OF name])
next
  case (AliasForm attrs v s i t)
  then have name: "symbol tab s = Some i" and ty: "compound_type_valid tab t"
    using valid by (simp_all add: item_name_valid_def)
  show ?thesis unfolding AliasForm item_form_ast.simps item_form_text.simps
    using print_compound_type[OF ty] printed_name[OF name]
    by (cases attrs; simp add: attributed_item_def plain_alias_text_def named_item_text_def
        function_prefix_text_def angles_def where_text_def)
next
  case (UseForm attrs v t)
  then have "use_valid tab t" using valid by simp
  then show ?thesis unfolding UseForm item_form_ast.simps item_form_text.simps
    by (rule print_use_item)
next
  case (StructForm attrs v s i f)
  then have "symbol tab s = Some i" "fields_form_valid tab f" using valid by (simp_all add: item_name_valid_def)
  then show ?thesis unfolding StructForm item_form_ast.simps item_form_text.simps
    by (rule print_plain_struct_item)
next
  case (EnumForm attrs v s i fs)
  then have "symbol tab s = Some i" "list_all (variant_form_valid tab) fs" using valid by (simp_all add: item_name_valid_def)
  then show ?thesis unfolding EnumForm item_form_ast.simps item_form_text.simps
    by (rule print_plain_enum_item)
next
  case (TraitForm attrs v p ms)
  then have "plain_path_valid tab p" "list_all (trait_method_valid tab) ms" using valid by simp_all
  then show ?thesis unfolding TraitForm item_form_ast.simps item_form_text.simps
    by (rule print_trait_path_item)
qed

lemma item_form_fuel:
  assumes valid: "item_form_valid tab form"
  shows "item_form_steps form \<le> length (item_form_text form)"
proof (cases form)
  case (FunctionForm attrs v s i ps r form_body)
  then have attrs: "list_all attribute_valid attrs" and ret: "return_form_valid tab r"
    and block: "printed_block_valid tab form_body" and params: "list_all (parameter_valid tab) ps"
    using valid by simp_all
  have return: "return_form_steps r \<le> length (return_form_text r)"
  proof (cases r)
    case None
    then show ?thesis by (simp add: return_form_steps_def return_form_text_def optional_text_def)
  next
    case (Some t)
    have "compound_type_valid tab t" using ret unfolding Some return_form_valid_def by simp
    from compound_type_text_fuel[OF this] show ?thesis unfolding Some
      by (simp add: return_form_steps_def return_form_text_def optional_text_def)
  qed
  have body: "printed_body_function_steps ps r form_body \<le>
      length (printed_body_function_text s ps r form_body)"
    using return parameter_list_steps_bound[OF params] printed_block_fuel[OF block]
    unfolding printed_body_function_steps_def printed_body_function_text_def
    by (cases "printed_block_content form_body = []";
      simp add: braces_def parens_def enclosure_def; arith)
  show ?thesis using function_prefix_fuel[OF attrs, of v] body
    unfolding FunctionForm item_form_steps.simps item_form_text.simps qualified_printed_function_steps_def qualified_printed_function_text_def
    by (simp add: add_le_mono)
next
  case (ConstantForm attrs v s i t e)
  then have attrs: "list_all attribute_valid attrs" and t: "compound_type_valid tab t" and e: "binary_tree_valid tab e"
    using valid by simp_all
  show ?thesis using function_prefix_fuel[OF attrs, of v] compound_type_text_fuel[OF t] binary_fuel[OF e, of 0]
    unfolding ConstantForm item_form_steps.simps item_form_text.simps constant_item_steps_def constant_item_text_def
    by (simp; arith)
next
  case (AliasForm attrs v s i t)
  then have attrs: "list_all attribute_valid attrs" and ty: "compound_type_valid tab t"
    using valid by simp_all
  show ?thesis using function_prefix_fuel[OF attrs, of v] compound_type_text_fuel[OF ty]
    unfolding AliasForm item_form_steps.simps item_form_text.simps plain_alias_text_def named_item_text_def
    by (simp; arith)
next
  case (UseForm attrs v t)
  then have "list_all attribute_valid attrs" "use_valid tab t" using valid by simp_all
  then show ?thesis unfolding UseForm item_form_steps.simps item_form_text.simps
    by (rule use_item_fuel)
next
  case (StructForm attrs v s i f)
  then have "list_all attribute_valid attrs" "fields_form_valid tab f" using valid by simp_all
  then show ?thesis unfolding StructForm item_form_steps.simps item_form_text.simps
    by (rule plain_struct_fuel)
next
  case (EnumForm attrs v s i fs)
  then have "list_all attribute_valid attrs" "list_all (variant_form_valid tab) fs" using valid by simp_all
  then show ?thesis unfolding EnumForm item_form_steps.simps item_form_text.simps
    by (rule plain_enum_fuel)
next
  case (TraitForm attrs v p ms)
  then have "list_all attribute_valid attrs" "plain_path_valid tab p" "list_all (trait_method_valid tab) ms"
    using valid by simp_all
  then show ?thesis unfolding TraitForm item_form_steps.simps item_form_text.simps
    by (rule trait_path_item_fuel)
qed

lemma read_source_alias_parts:
  assumes "read_item n tab tokens = Some (attributed_item expected (IAlias v i [] [] ty), rest)"
  obtains fuel head body named generics clause rhs after where
    "n = Suc fuel"
    "read_attrs n tokens = Some (expected,head)"
    "read_vis head = Some (v,Atom NameTok ''type'' # body)"
    "take_name tab body = Some (i,named)"
    "read_generics fuel tab named = Some ([],generics)"
    "read_where fuel tab generics = Some ([],clause)"
    "after_token (ty_sym ''='') clause = Some rhs"
    "read_type fuel tab rhs = Some (ty,after)"
    "after_token (ty_sym '';'') after = Some rest"
    "list_all is_allow expected"
proof -
  obtain fuel where n: "n = Suc fuel" using assms by (cases n) auto
  have result: "read_item (Suc fuel) tab tokens = Some (attributed_item expected (IAlias v i [] [] ty),rest)" using assms unfolding n .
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
  have supported: "tag = ''type'' \<and> list_all is_allow attrs"
  proof -
    consider (Alias) "tag = ''type''"
      | (Function) "tag = ''fn''"
      | (Structure) "tag = ''struct''"
      | (Enum) "tag = ''enum''"
      | (Import) "tag = ''use''"
      | (External) "tag = ''mod''"
      | (Implementation) "tag = ''impl''"
      | (Trait) "tag = ''trait''"
      | (Constant) "tag = ''const''"
      | (Other) "tag \<noteq> ''type''" "tag \<noteq> ''fn''" "tag \<noteq> ''struct''" "tag \<noteq> ''enum''"
          "tag \<noteq> ''use''" "tag \<noteq> ''mod''" "tag \<noteq> ''impl''" "tag \<noteq> ''trait''" "tag \<noteq> ''const''"
      by blast
    then show ?thesis
    proof cases
      case External
      from raw[simplified External] show ?thesis
        by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some attributed_item_def
             split: if_splits prod.splits option.splits list.splits lexeme.splits delim.splits;
             metis lexeme_list_front delim.exhaust)
    qed (use raw in \<open>auto simp: Option.bind_eq_Some_conv map_option_eq_Some attributed_item_def
             split: if_splits prod.splits option.splits\<close>)
  qed
  have typename: "tag = ''type''" and allow: "list_all is_allow attrs" using supported by blast+
  note alias_result = raw[simplified typename allow]
  obtain named generics clause rhs after where original: "attrs = expected" "tag = ''type''" "vis = v"
    "take_name tab body = Some (i,named)"
    "read_generics fuel tab named = Some ([],generics)"
    "read_where fuel tab generics = Some ([],clause)"
    "after_token (ty_sym ''='') clause = Some rhs"
    "read_type fuel tab rhs = Some (ty,after)"
    "after_token (ty_sym '';'') after = Some rest"
    "list_all is_allow expected"
    using alias_result typename allow
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some attributed_item_def
        split: if_splits prod.splits)
  show ?thesis by (rule that[OF n]; use attrs vis tag original n in simp_all)
qed

lemma read_source_alias:
  assumes read: "read_item n tab tokens = Some (attributed_item attrs (IAlias v i [] [] ty),rest)"
    and source: "list_all (source_token_valid tab) tokens" and simple: "source_compound_type ty"
  obtains f where "item_form_valid tab f"
    "item_form_ast f = attributed_item attrs (IAlias v i [] [] ty)"
    "printed_token_names_known tab (item_form_tokens f)"
    "list_all (source_token_valid tab) rest"
proof -
  obtain fuel head body named generics clause rhs after where
    fuel: "n = Suc fuel" and outer: "read_attrs n tokens = Some (attrs,head)"
    and vis: "read_vis head = Some (v,Atom NameTok ''type'' # body)"
    and name: "take_name tab body = Some (i,named)"
    and generics: "read_generics fuel tab named = Some ([],generics)"
    and clause: "read_where fuel tab generics = Some ([],clause)"
    and equals: "after_token (ty_sym ''='') clause = Some rhs"
    and parsed: "read_type fuel tab rhs = Some (ty,after)"
    and semi: "after_token (ty_sym '';'') after = Some rest" and allow: "list_all is_allow attrs"
    by (rule read_source_alias_parts[OF read])
  obtain before where head: "tokens = before @ head" using read_attrs_is_prefix[OF outer] by blast
  have valid_head: "list_all (source_token_valid tab) head" using source unfolding head by (simp add: list_all_append)
  obtain vis_prefix where body: "head = vis_prefix @ Atom NameTok ''type'' # body"
    using read_visibility_tokens[OF vis] by blast
  have kw: "source_token_valid tab (Atom NameTok ''type'')" and body_valid: "list_all (source_token_valid tab) body"
    using valid_head unfolding body by (simp_all add: list_all_append)
  obtain s where name_shape: "body = Atom NameTok s # named" and name_print: "printed_identifier s"
    and lookup: "symbol tab s = Some i" and decl: "decl_name s"
    by (rule read_source_declared_name[OF name source_tokens_are_lexed[OF body_valid]])
  have name_valid: "source_token_valid tab (Atom NameTok s)" and name_tail: "list_all (source_token_valid tab) named"
    using body_valid unfolding name_shape by simp_all
  have gen_valid: "list_all (source_token_valid tab) generics"
    by (rule read_generics_remainder_has_source_tokens[OF name_tail generics])
  have rhs_valid: "list_all (source_token_valid tab) rhs"
    by (rule after_token_preserves_source[OF _ equals]; use gen_valid read_empty_where_is_identity[OF clause] in simp)
  obtain t where form: "compound_type_valid tab t" "compound_type_ast t = ty"
    "list_all (source_token_valid tab) after"
    using read_source_compound_type[OF parsed rhs_valid simple] by blast
  have type_names: "printed_token_names_known tab (compound_type_tokens t)"
    by (rule compound_type_names_known[OF form(1)])
  have rest_valid: "list_all (source_token_valid tab) rest" by (rule after_token_preserves_source[OF form(3) semi])
  have attrs: "list_all attribute_valid attrs" by (rule read_source_attrs_valid[OF source outer])
  have attr_names: "printed_token_names_known tab (outer_attribute_tokens attrs)"
    by (rule read_source_outer_attribute_names[OF source outer])
  have vis_names: "printed_token_names_known tab (visibility_tokens v)"
    by (rule read_visibility_names_known[OF vis valid_head])
  let ?f = "AliasForm attrs v s i t"
  have safe: "item_form_valid tab ?f" using attrs allow name_print lookup decl form(1)
    by (simp add: item_name_valid_def)
  have tree: "item_form_ast ?f = attributed_item attrs (IAlias v i [] [] ty)"
    using form(2) by simp
  have names: "printed_token_names_known tab (item_form_tokens ?f)"
    using attr_names vis_names type_names kw name_valid unfolding source_token_valid_def
    by (simp add: printed_token_names_known_def plain_alias_tokens_def named_item_tokens_def
         function_prefix_tokens_def ty_sym_def list_all_append)
  show ?thesis by (rule that[OF safe tree names rest_valid])
qed


private lemma struct_tail_before_non_tuple:
  assumes "\<not> (\<exists>args tail. ts = Group Round args # tail)"
  shows "struct_tail k tab ts = do {
      (ws, after) \<leftarrow> read_where k tab ts;
      case after of Group Curly body # rest \<Rightarrow>
          map_option (\<lambda>fs. ((ws,FNamed fs), rest)) (ty_map_options (named_field k tab) (ty_csv body))
       | _ \<Rightarrow> map_option (\<lambda>rest. ((ws,FUnit),rest)) (after_token (ty_sym '';'') after)
    }"
  using assms unfolding struct_tail_def
  by (cases ts; auto split: lexeme.splits delim.splits)

private lemma read_fields_before_no_group:
  assumes "\<not> (\<exists>args tail. ts = Group Round args # tail)"
    "\<not> (\<exists>args tail. ts = Group Curly args # tail)"
  shows "read_fields k tab ts = Some (FUnit,ts)"
proof (cases ts)
  case Nil
  then show ?thesis by simp
next
  case (Cons t tail)
  show ?thesis
  proof (cases t)
    case (Atom kind word)
    then show ?thesis using Cons by simp
  next
    case (Group d body)
    have d: "d \<noteq> Round" "d \<noteq> Curly"
      using assms unfolding Cons Group by auto
    then have "d = Square" by (cases d; simp_all)
    then show ?thesis unfolding Cons Group by simp
  qed
qed

lemma read_plain_struct_tail_source:
  assumes read: "struct_tail k tab ts = Some (([],fs),rest)"
  shows "\<exists>after. read_fields k tab ts = Some (fs,after) \<and>
      (case fs of FNamed _ \<Rightarrow> after = rest | _ \<Rightarrow> after_token (ty_sym '';'') after = Some rest)"
proof (cases "\<exists>args tail. ts = Group Round args # tail")
  case True
  obtain args tail where ts: "ts = Group Round args # tail" using True by blast
  obtain items after where fields: "ty_map_options (tuple_field k tab) (ty_csv args) = Some items"
    and clause: "read_where k tab tail = Some ([],after)" and semi: "after_token (ty_sym '';'') after = Some rest"
    and ast: "fs = FTuple items"
    using read unfolding ts struct_tail_def
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits)
  have after: "after = tail" using read_empty_where_is_identity[OF clause] .
  show ?thesis using fields semi unfolding ts ast after by (intro exI[of _ tail]; simp)
next
  case False
  note non_tuple = False
  note dispatch = read[unfolded struct_tail_before_non_tuple[OF False]]
  obtain clause where clause: "read_where k tab ts = Some clause"
    using dispatch unfolding Option.bind_eq_Some_conv by blast
  obtain ws after where shape: "clause = (ws,after)" by (cases clause)
  note continued = dispatch[simplified clause shape Option.bind.simps prod.case]
  have empty: "ws = []"
  proof (cases after)
    case Nil
    then show ?thesis using continued by (auto simp: map_option_eq_Some)
  next
    case (Cons first args)
    show ?thesis
    proof (cases first)
      case (Atom kind word)
      then show ?thesis using continued unfolding Cons by (auto simp: map_option_eq_Some)
    next
      case (Group d body)
      then show ?thesis using continued unfolding Cons by (cases d; auto simp: map_option_eq_Some)
    qed
  qed
  have clause: "read_where k tab ts = Some ([],after)" using clause unfolding shape empty .
  have after: "after = ts" by (rule read_empty_where_is_identity[OF clause])
  note rs = read[unfolded struct_tail_before_non_tuple[OF False] clause after]
  show ?thesis
  proof (cases "\<exists>body tail. ts = Group Curly body # tail")
    case True
    obtain body tail where shape: "ts = Group Curly body # tail" using True by blast
    obtain items where named: "ty_map_options (named_field k tab) (ty_csv body) = Some items"
      and ast: "fs = FNamed items" and suffix: "rest = tail"
      using rs unfolding shape
      by (auto simp: map_option_eq_Some)
    show ?thesis unfolding shape ast suffix using named by (intro exI[of _ tail]; simp)
  next
    case False
    have fields: "read_fields k tab ts = Some (FUnit,ts)"
      by (rule read_fields_before_no_group[OF non_tuple False])
    have end_case: "(case ts of Group Curly body # tail \<Rightarrow>
         map_option (\<lambda>fs. (([],FNamed fs),tail)) (ty_map_options (named_field k tab) (ty_csv body))
        | _ \<Rightarrow> map_option (\<lambda>tail. (([],FUnit),tail)) (after_token (ty_sym '';'') ts)) =
       map_option (\<lambda>tail. (([],FUnit),tail)) (after_token (ty_sym '';'') ts)"
    proof (cases ts)
      case Nil
      then show ?thesis by simp
    next
      case (Cons tok more)
      show ?thesis
      proof (cases tok)
        case (Atom k s)
        then show ?thesis using Cons by simp
      next
        case (Group d body)
        have ne: "d \<noteq> Curly" using False unfolding Cons Group by auto
        then show ?thesis unfolding Cons Group by (cases d; simp_all)
      qed
    qed
    have result: "fs = FUnit" "after_token (ty_sym '';'') ts = Some rest"
      using rs by (simp_all add: end_case map_option_eq_Some)
    show ?thesis using fields unfolding result(1) by (intro exI[of _ ts]; simp add: result(2))
  qed
qed

lemma read_source_struct_parts:
  assumes "read_item n tab tokens = Some (IStruct expected v i [] [] fields,rest)"
  obtains fuel head body named generics where
    "n = Suc fuel"
    "read_attrs n tokens = Some (expected,head)"
    "read_vis head = Some (v,Atom NameTok ''struct'' # body)"
    "take_name tab body = Some (i,named)"
    "read_generics fuel tab named = Some ([],generics)"
    "struct_tail fuel tab generics = Some (([],fields),rest)"
proof -
  obtain fuel where n: "n = Suc fuel" using assms by (cases n) auto
  have result: "read_item (Suc fuel) tab tokens = Some (IStruct expected v i [] [] fields,rest)" using assms unfolding n .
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
  have tag_name: "tag = ''struct''"
  proof -
    consider (Here) "tag = ''struct''"
      | (Function) "tag = ''fn''"
      | (Sibling) "tag = ''enum''"
      | (Import) "tag = ''use''"
      | (Module) "tag = ''mod''"
      | (Alias) "tag = ''type''"
      | (Implementation) "tag = ''impl''"
      | (Trait) "tag = ''trait''"
      | (Constant) "tag = ''const''"
      | (Other) "tag \<noteq> ''struct''" "tag \<noteq> ''enum''" "tag \<noteq> ''fn''"
          "tag \<noteq> ''use''" "tag \<noteq> ''mod''" "tag \<noteq> ''type''"
          "tag \<noteq> ''impl''" "tag \<noteq> ''trait''" "tag \<noteq> ''const''"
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
  note selected = raw[simplified tag_name]
  obtain named generics where original: "attrs = expected" "vis = v"
    "take_name tab body = Some (i,named)"
    "read_generics fuel tab named = Some ([],generics)"
    "struct_tail fuel tab generics = Some (([],fields),rest)"
    using selected by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits)
  show ?thesis by (rule that[OF n]; use attrs vis tag tag_name n original in simp_all)
qed

lemma read_source_enum_parts:
  assumes "read_item n tab tokens = Some (IEnum expected v i [] [] variants,rest)"
  obtains fuel head body named generics clause args where
    "n = Suc fuel"
    "read_attrs n tokens = Some (expected,head)"
    "read_vis head = Some (v,Atom NameTok ''enum'' # body)"
    "take_name tab body = Some (i,named)"
    "read_generics fuel tab named = Some ([],generics)"
    "read_where fuel tab generics = Some ([],clause)"
    "take_block clause = Some (args,rest)"
    "ty_map_options (read_variant fuel tab) (ty_csv args) = Some variants"
proof -
  obtain fuel where n: "n = Suc fuel" using assms by (cases n) auto
  have result: "read_item (Suc fuel) tab tokens = Some (IEnum expected v i [] [] variants,rest)" using assms unfolding n .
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
  have tag_name: "tag = ''enum''"
  proof -
    consider (Here) "tag = ''enum''"
      | (Function) "tag = ''fn''"
      | (Sibling) "tag = ''struct''"
      | (Import) "tag = ''use''"
      | (Module) "tag = ''mod''"
      | (Alias) "tag = ''type''"
      | (Implementation) "tag = ''impl''"
      | (Trait) "tag = ''trait''"
      | (Constant) "tag = ''const''"
      | (Other) "tag \<noteq> ''enum''" "tag \<noteq> ''struct''" "tag \<noteq> ''fn''"
          "tag \<noteq> ''use''" "tag \<noteq> ''mod''" "tag \<noteq> ''type''"
          "tag \<noteq> ''impl''" "tag \<noteq> ''trait''" "tag \<noteq> ''const''"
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
  note selected = raw[simplified tag_name]
  obtain named generics clause args where original: "attrs = expected" "vis = v"
    "take_name tab body = Some (i,named)"
    "read_generics fuel tab named = Some ([],generics)"
    "read_where fuel tab generics = Some ([],clause)"
    "take_block clause = Some (args,rest)"
    "ty_map_options (read_variant fuel tab) (ty_csv args) = Some variants"
    using selected by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits)
  show ?thesis by (rule that[OF n]; use attrs vis tag tag_name n original in simp_all)
qed

private lemma read_named_item_header_source:
  assumes source: "list_all (source_token_valid tab) ts"
    and attrs: "read_attrs n ts = Some (attrs,head)"
    and vis: "read_vis head = Some (v,Atom NameTok keyword # body)"
    and name: "take_name tab body = Some (i,tail)"
  obtains s where "item_name_valid tab s i" "list_all attribute_valid attrs"
    "printed_token_names_known tab (named_item_tokens attrs v keyword s)"
    "list_all (source_token_valid tab) tail"
proof -
  obtain before where head: "ts = before @ head" using read_attrs_is_prefix[OF attrs] by blast
  have source_head: "list_all (source_token_valid tab) head" using source unfolding head by (simp add: list_all_append)
  have shape: "head = visibility_tokens v @ Atom NameTok keyword # body" by (rule read_visibility_tokens[OF vis])
  have keyword: "source_token_valid tab (Atom NameTok keyword)" and source_body: "list_all (source_token_valid tab) body"
    using source_head unfolding shape by (simp_all add: list_all_append)
  obtain s where shape: "body = Atom NameTok s # tail" and printed: "printed_identifier s"
    and sym: "symbol tab s = Some i" and decl: "decl_name s"
    by (rule read_source_declared_name[OF name source_tokens_are_lexed[OF source_body]])
  have good: "item_name_valid tab s i" using printed sym decl by (simp add: item_name_valid_def)
  have token: "source_token_valid tab (Atom NameTok s)" and tail: "list_all (source_token_valid tab) tail"
    using source_body unfolding shape by simp_all
  have attr_valid: "list_all attribute_valid attrs" by (rule read_source_attrs_valid[OF source attrs])
  have attr_names: "printed_token_names_known tab (outer_attribute_tokens attrs)"
    by (rule read_source_outer_attribute_names[OF source attrs])
  have vis_names: "printed_token_names_known tab (visibility_tokens v)"
    by (rule read_visibility_names_known[OF vis source_head])
  have known: "printed_token_names_known tab (named_item_tokens attrs v keyword s)"
    using attr_names vis_names keyword token
    by (simp add: named_item_tokens_def function_prefix_tokens_def printed_token_names_known_def
         source_token_valid_def list_all_append)
  show ?thesis by (rule that[OF good attr_valid known tail])
qed

private lemma read_source_constant_parts:
  assumes "read_item n tab tokens = Some (attributed_item expected (IConst v i t e),rest)"
  obtains fuel head body named ty after rhs tail where
    "n = Suc fuel" "read_attrs n tokens = Some (expected,head)"
    "read_vis head = Some (v,Atom NameTok ''const'' # body)"
    "take_name tab body = Some (i,named)"
    "after_token (ty_sym '':'') named = Some ty"
    "read_type fuel tab ty = Some (t,after)"
    "after_token (ty_sym ''='') after = Some rhs"
    "read_expr (expression_fuel rhs) tab True 0 rhs = Some (e,tail)"
    "after_token (ty_sym '';'') tail = Some rest"
    "list_all is_allow expected"
proof -
  obtain fuel where n: "n = Suc fuel" using assms by (cases n) auto
  have result: "read_item (Suc fuel) tab tokens = Some (attributed_item expected (IConst v i t e),rest)" using assms unfolding n .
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
  have supported: "tag = ''const'' \<and> list_all is_allow attrs"
  proof -
    consider (Alias) "tag = ''type''"
      | (Function) "tag = ''fn''"
      | (Structure) "tag = ''struct''"
      | (Enum) "tag = ''enum''"
      | (Import) "tag = ''use''"
      | (External) "tag = ''mod''"
      | (Implementation) "tag = ''impl''"
      | (Trait) "tag = ''trait''"
      | (Constant) "tag = ''const''"
      | (Other) "tag \<noteq> ''type''" "tag \<noteq> ''fn''" "tag \<noteq> ''struct''" "tag \<noteq> ''enum''"
          "tag \<noteq> ''use''" "tag \<noteq> ''mod''" "tag \<noteq> ''impl''" "tag \<noteq> ''trait''" "tag \<noteq> ''const''"
      by blast
    then show ?thesis
    proof cases
      case External
      from raw[simplified External] show ?thesis
        by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some attributed_item_def
             split: if_splits prod.splits option.splits list.splits lexeme.splits delim.splits;
             metis lexeme_list_front delim.exhaust)
    qed (use raw in \<open>auto simp: Option.bind_eq_Some_conv map_option_eq_Some attributed_item_def
             split: if_splits prod.splits option.splits\<close>)
  qed
  have typename: "tag = ''const''" and allow: "list_all is_allow attrs" using supported by blast+
  note const_result = raw[simplified typename allow]
  obtain named ty after rhs tail where original: "attrs = expected" "tag = ''const''" "vis = v"
    "take_name tab body = Some (i,named)"
    "after_token (ty_sym '':'') named = Some ty"
    "read_type fuel tab ty = Some (t,after)"
    "after_token (ty_sym ''='') after = Some rhs"
    "read_expr (expression_fuel rhs) tab True 0 rhs = Some (e,tail)"
    "after_token (ty_sym '';'') tail = Some rest"
    "list_all is_allow expected"
    using const_result typename allow
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some attributed_item_def
        split: if_splits prod.splits)
  show ?thesis by (rule that[OF n]; use attrs vis tag original n in simp_all)
qed

lemma read_source_constant_form:
  assumes read: "read_item n tab tokens = Some (attributed_item attrs (IConst v i t e),rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and supported: "source_compound_type t" and ordinary: "source_binary_expr e"
  obtains f where "item_form_valid tab f"
    "item_form_ast f = attributed_item attrs (IConst v i t e)"
    "printed_token_names_known tab (item_form_tokens f)" "list_all (source_token_valid tab) rest"
proof -
  obtain fuel head body named ty after rhs tail where
    attrs: "read_attrs n tokens = Some (attrs,head)"
    and vis: "read_vis head = Some (v,Atom NameTok ''const'' # body)"
    and name: "take_name tab body = Some (i,named)"
    and colon: "after_token (ty_sym '':'') named = Some ty"
    and read_type: "read_type fuel tab ty = Some (t,after)"
    and equals: "after_token (ty_sym ''='') after = Some rhs"
    and init: "read_expr (expression_fuel rhs) tab True 0 rhs = Some (e,tail)"
    and semi: "after_token (ty_sym '';'') tail = Some rest"
    and allowed: "list_all is_allow attrs"
    by (rule read_source_constant_parts[OF read]; blast)
  obtain s where head: "item_name_valid tab s i" "list_all attribute_valid attrs"
    "printed_token_names_known tab (named_item_tokens attrs v ''const'' s)"
    "list_all (source_token_valid tab) named"
    by (rule read_named_item_header_source[OF source attrs vis name])
  have ty: "list_all (source_token_valid tab) ty" by (rule after_token_preserves_source[OF head(4) colon])
  obtain t_form where type: "compound_type_valid tab t_form" "compound_type_ast t_form = t"
    "list_all (source_token_valid tab) after"
    using read_source_compound_type[OF read_type ty supported] by blast
  have rhs: "list_all (source_token_valid tab) rhs" by (rule after_token_preserves_source[OF type(3) equals])
  obtain f where f: "binary_tree_valid tab f" "binary_ast f = e"
    "printed_token_names_known tab (binary_tokens 0 f)" "list_all (source_token_valid tab) tail"
    using read_source_binary_expression_form[OF init ordinary rhs] unfolding expression_form_def by blast
  have rest: "list_all (source_token_valid tab) rest" by (rule after_token_preserves_source[OF f(4) semi])
  let ?f = "ConstantForm attrs v s i t_form f"
  have valid: "item_form_valid tab ?f" using head(1,2) allowed type(1) f(1) by simp
  have ast: "item_form_ast ?f = attributed_item attrs (IConst v i t e)" using type(2) f(2) by simp
  have printed: "printed_token_names_known tab (item_form_tokens ?f)"
    using head(3) compound_type_names_known[OF type(1)] f(3)
    by (simp add: constant_item_tokens_def named_item_tokens_def printed_token_names_known_def
         ty_sym_def list_all_append)
  show ?thesis by (rule that[OF valid ast printed rest])
qed

private lemma read_source_fn_parts:
  assumes "read_item n tab tokens = Some (IFn (FnDecl expected v sig b),rest)"
  obtains fuel head body header body_tokens where
    "n = Suc fuel" "read_attrs n tokens = Some (expected,head)"
    "read_vis head = Some (v,Atom NameTok ''fn'' # body)"
    "read_fn_sig fuel tab body = Some (sig,header)"
    "take_block header = Some (body_tokens,rest)"
    "read_rust_block (expression_fuel body_tokens) tab body_tokens = Some b"
proof -
  obtain fuel where n: "n = Suc fuel" using assms by (cases n) auto
  have result: "read_item (Suc fuel) tab tokens = Some (IFn (FnDecl expected v sig b),rest)" using assms unfolding n .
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
  have supported: "tag = ''fn''"
  proof -
    consider (Alias) "tag = ''type''"
      | (Function) "tag = ''fn''"
      | (Structure) "tag = ''struct''"
      | (Enum) "tag = ''enum''"
      | (Import) "tag = ''use''"
      | (External) "tag = ''mod''"
      | (Implementation) "tag = ''impl''"
      | (Trait) "tag = ''trait''"
      | (Constant) "tag = ''const''"
      | (Other) "tag \<noteq> ''type''" "tag \<noteq> ''fn''" "tag \<noteq> ''struct''" "tag \<noteq> ''enum''"
          "tag \<noteq> ''use''" "tag \<noteq> ''mod''" "tag \<noteq> ''impl''" "tag \<noteq> ''trait''" "tag \<noteq> ''const''"
      by blast
    then show ?thesis
    proof cases
      case External
      from raw[simplified External] show ?thesis
        by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some attributed_item_def
             split: if_splits prod.splits option.splits list.splits lexeme.splits delim.splits;
             metis lexeme_list_front delim.exhaust)
    qed (use raw in \<open>auto simp: Option.bind_eq_Some_conv map_option_eq_Some attributed_item_def
             split: if_splits prod.splits option.splits\<close>)
  qed
  note selected = raw[simplified supported]
  obtain f where decl: "read_fn_decl fuel tab attrs vis body = Some (f,rest)"
    and same: "f = FnDecl expected v sig b"
    using selected by (auto simp: map_option_eq_Some split: prod.splits)
  obtain body_tokens header where parsed:
    "read_fn_sig fuel tab body = Some (sig,header)"
    "take_block header = Some (body_tokens,rest)"
    "read_rust_block (expression_fuel body_tokens) tab body_tokens = Some b"
    "attrs = expected" "vis = v"
    using decl unfolding same read_fn_decl_def
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits)
  show ?thesis by (rule that[OF n]; use attrs vis tag parsed supported n in simp_all)
qed


private lemma read_source_plain_signature:
  assumes read: "read_fn_sig n tab ts = Some (FnSig i [] args returns [],after)"
  obtains named group remainder ret_end where
    "take_name tab ts = Some (i,named)"
    "read_generics n tab named = Some ([], Group Round group # remainder)"
    "ty_map_options (read_param n tab) (ty_csv group) = Some args"
    "(if ty_starts (ty_sym ''->'') remainder then
       map_option (apfst Some) (read_type n tab (tl remainder)) else Some (None,remainder)) = Some (returns,ret_end)"
    "read_where n tab ret_end = Some ([],after)"
proof -
  note steps = read[unfolded read_fn_sig_def]
  obtain nm named where name: "take_name tab ts = Some (nm,named)"
    using steps by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  note after_name = steps[simplified name Option.bind.simps prod.case]
  obtain gg tokens where generics: "read_generics n tab named = Some (gg,tokens)"
    using after_name by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  note after_generics = after_name[simplified generics Option.bind.simps prod.case]
  obtain group remainder where group: "tokens = Group Round group # remainder"
    using after_generics
  proof (cases tokens)
    case Nil
    then show thesis using after_generics by simp
  next
    case (Cons tok tail)
    from after_generics[unfolded Cons] obtain payload where tok: "tok = Group Round payload"
      by (cases tok; auto split: delim.splits)
    show thesis
    proof (rule that[of payload tail])
      show "tokens = Group Round payload # tail" by (simp only: Cons tok)
    qed
  qed
  note parsed = after_generics[simplified group list.case lexeme.case delim.case]
  let ?return = "if ty_starts (ty_sym ''->'') remainder then
      map_option (apfst Some) (read_type n tab (tl remainder)) else Some (None,remainder)"
  obtain parameters target ret_end constraints where actual:
    "ty_map_options (read_param n tab) (ty_csv group) = Some parameters"
    "?return = Some (target,ret_end)" "read_where n tab ret_end = Some (constraints,after)"
    and sig: "FnSig nm gg parameters target constraints = FnSig i [] args returns []"
    using parsed by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  from sig have eq: "nm = i" "gg = []" "parameters = args" "target = returns" "constraints = []" by simp_all
  show ?thesis by (rule that[OF name[unfolded eq] generics[unfolded eq group] actual[unfolded eq]])
qed

private lemma source_function_return:
  assumes read: "(if ty_starts (ty_sym ''->'') remainder then
       map_option (apfst Some) (read_type n tab (tl remainder)) else Some (None,remainder)) = Some (returns,after)"
    and source: "list_all (source_token_valid tab) remainder"
    and valid: "all_opt source_compound_type returns"
  obtains r where "return_form_valid tab r" "map_option compound_type_ast r = returns"
    "printed_token_names_known tab (return_form_tokens r)" "list_all (source_token_valid tab) after"
proof (cases "ty_starts (ty_sym ''->'') remainder")
  case False
  then have shape: "returns = None" "after = remainder" using read by simp_all
  show ?thesis using that[of None] source unfolding shape
    by (simp add: return_form_valid_def return_form_tokens_def printed_token_names_known_def)
next
  case True
  obtain t where parse: "read_type n tab (tl remainder) = Some (t,after)" and shape: "returns = Some t"
    using read True by (auto simp: map_option_eq_Some apfst_def split: prod.splits)
  have input: "list_all (source_token_valid tab) (tl remainder)" using source by (cases remainder; simp)
  have good: "source_compound_type t" using valid unfolding shape all_opt_def by simp
  obtain f where f: "compound_type_valid tab f" "compound_type_ast f = t"
    "list_all (source_token_valid tab) after"
    using read_source_compound_type[OF parse input good] by blast
  show ?thesis using that[of "Some f"] f compound_type_names_known[OF f(1)] unfolding shape
    by (simp add: return_form_valid_def return_form_tokens_def printed_token_names_known_def ty_sym_def)
qed

lemma read_source_local_function_header:
  assumes parsed: "read_fn_sig k tab tokens = Some (FnSig i [] params ret [],Group Curly body # rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and supported: "list_all source_parameter_supported params" "all_opt source_compound_type ret"
  obtains s ps r where "printed_identifier s" "decl_name s" "symbol tab s = Some i"
    "list_all (parameter_valid tab) ps" "map parameter_ast ps = params"
    "return_form_valid tab r" "map_option compound_type_ast r = ret"
    "printed_token_names_known tab [Atom NameTok s]"
    "printed_token_names_known tab (function_parameter_tokens ps)"
    "printed_token_names_known tab (return_form_tokens r)"
    "list_all (source_token_valid tab) body" "list_all (source_token_valid tab) rest"
proof -
  obtain named group remainder ret_end where
    name: "take_name tab tokens = Some (i,named)"
    and gen: "read_generics k tab named = Some ([],Group Round group # remainder)"
    and args: "ty_map_options (read_param k tab) (ty_csv group) = Some params"
    and returns: "(if ty_starts (ty_sym ''->'') remainder then
      map_option (apfst Some) (read_type k tab (tl remainder)) else Some (None,remainder)) = Some (ret,ret_end)"
    and wh: "read_where k tab ret_end = Some ([],Group Curly body # rest)"
    by (rule read_source_plain_signature[OF parsed])
  obtain s where name_src: "tokens = Atom NameTok s # named" "printed_identifier s"
      "symbol tab s = Some i" "decl_name s"
    by (rule read_source_declared_name[OF name source_tokens_are_lexed[OF source]])
  have named: "list_all (source_token_valid tab) named" using source unfolding name_src(1) by simp
  have group_rem: "list_all (source_token_valid tab) (Group Round group # remainder)"
    by (rule read_generics_remainder_has_source_tokens[OF named gen])
  have group: "list_all (source_token_valid tab) group" and rem: "list_all (source_token_valid tab) remainder"
    using group_rem by (simp_all add: source_token_valid_def list_all_iff)
  obtain ps where ps: "list_all (\<lambda>p. parameter_valid tab p \<and>
        printed_token_names_known tab (parameter_tokens p)) ps" "map parameter_ast ps = params"
    using read_source_parameter_list[OF args group supported(1)] by blast
  have names: "printed_token_names_known tab (function_parameter_tokens ps)"
    unfolding function_parameter_tokens_def
    by (rule parameter_list_tokens_known; use ps in \<open>auto simp: list_all_iff\<close>)
  have good: "list_all (parameter_valid tab) ps" using ps by (auto simp: list_all_iff)
  obtain r where r: "return_form_valid tab r" "map_option compound_type_ast r = ret"
    "printed_token_names_known tab (return_form_tokens r)" "list_all (source_token_valid tab) ret_end"
    by (rule source_function_return[OF returns rem supported(2)])
  have body: "list_all (source_token_valid tab) body" and rest: "list_all (source_token_valid tab) rest"
    using r(4) unfolding read_empty_where_is_identity[OF wh, symmetric]
    by (simp_all add: source_token_valid_def list_all_iff)
  have nm: "printed_token_names_known tab [Atom NameTok s]"
  proof (rule source_prefix_names_known[OF source])
    show "tokens = [Atom NameTok s] @ named" unfolding name_src(1) by simp
  qed
  show thesis by (rule that[OF name_src(2,4,3) good ps(2) r(1,2) nm names r(3) body rest])
qed

lemma read_source_function_form:
  assumes read: "read_item n tab tokens = Some
        (IFn (FnDecl attrs v (FnSig i [] args returns []) body_ast),rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and parameter_forms: "list_all source_parameter_supported args"
    and ret: "all_opt source_compound_type returns"
    and body_form: "\<And>ts. read_rust_block (expression_fuel ts) tab ts = Some body_ast \<Longrightarrow>
       list_all (source_token_valid tab) ts \<Longrightarrow>
       \<exists>form. printed_block_valid tab form \<and> printed_block_ast form = body_ast \<and>
          printed_token_names_known tab (printed_block_tokens form)"
  obtains f where "item_form_valid tab f"
    "item_form_ast f = IFn (FnDecl attrs v (FnSig i [] args returns []) body_ast)"
    "printed_token_names_known tab (item_form_tokens f)" "list_all (source_token_valid tab) rest"
proof -
  obtain fuel head body header body_tokens where
    attrs: "read_attrs n tokens = Some (attrs,head)"
    and vis: "read_vis head = Some (v,Atom NameTok ''fn'' # body)"
    and sig: "read_fn_sig fuel tab body = Some (FnSig i [] args returns [],header)"
    and block: "take_block header = Some (body_tokens,rest)"
    and parsed: "read_rust_block (expression_fuel body_tokens) tab body_tokens =
         Some body_ast"
    by (rule read_source_fn_parts[OF read]; blast)
  obtain named group remainder ret_end where
    name: "take_name tab body = Some (i,named)"
    and gen: "read_generics fuel tab named = Some ([], Group Round group # remainder)"
    and parameters: "ty_map_options (read_param fuel tab) (ty_csv group) = Some args"
    and returns: "(if ty_starts (ty_sym ''->'') remainder then
       map_option (apfst Some) (read_type fuel tab (tl remainder)) else Some (None,remainder)) = Some (returns,ret_end)"
    and where_clause: "read_where fuel tab ret_end = Some ([],header)"
    by (rule read_source_plain_signature[OF sig]; blast)
  obtain s where head: "item_name_valid tab s i" "list_all attribute_valid attrs"
    "printed_token_names_known tab (named_item_tokens attrs v ''fn'' s)"
    "list_all (source_token_valid tab) named"
    by (rule read_named_item_header_source[OF source attrs vis name])
  have group_source: "list_all (source_token_valid tab) (Group Round group # remainder)"
    by (rule read_generics_remainder_has_source_tokens[OF head(4) gen])
  have more: "list_all (source_token_valid tab) remainder" using group_source by simp
  have parameter_source: "list_all (source_token_valid tab) group"
    using group_source by (simp add: source_token_valid_def list_all_iff)
  obtain ps where params: "list_all (\<lambda>p. parameter_valid tab p \<and>
    printed_token_names_known tab (parameter_tokens p)) ps" "map parameter_ast ps = args"
    using read_source_parameter_list[OF parameters parameter_source parameter_forms] by blast
  have printed_params: "printed_token_names_known tab (function_parameter_tokens ps)"
    unfolding function_parameter_tokens_def
  proof (rule parameter_list_tokens_known)
    show "list_all (printed_token_names_known tab) (map parameter_tokens ps)"
      using params(1) by (auto simp: list_all_iff)
  qed
  have valid_params: "list_all (parameter_valid tab) ps" using params(1) by (auto simp: list_all_iff)
  obtain r where r: "return_form_valid tab r" "map_option compound_type_ast r = returns"
    "printed_token_names_known tab (return_form_tokens r)" "list_all (source_token_valid tab) ret_end"
    by (rule source_function_return[OF returns more ret])
  have header_source: "list_all (source_token_valid tab) header"
    using r(4) read_empty_where_is_identity[OF where_clause] by simp
  have header: "header = Group Curly body_tokens # rest"
    using block by (cases header; auto simp: take_block_def split: lexeme.splits delim.splits)
  have group: "source_token_valid tab (Group Curly body_tokens)" and rest: "list_all (source_token_valid tab) rest"
    using header_source unfolding header by simp_all
  have body: "list_all (source_token_valid tab) body_tokens" by (rule source_valid_curly[OF group])
  obtain form where form: "printed_block_valid tab form" "printed_block_ast form = body_ast"
    "printed_token_names_known tab (printed_block_tokens form)"
    using body_form[OF parsed body] by blast
  let ?f = "FunctionForm attrs v s i ps r form"
  have valid: "item_form_valid tab ?f"
    using head(1,2) r(1) form(1) valid_params by simp
  have ast: "item_form_ast ?f = IFn (FnDecl attrs v (FnSig i [] args returns []) body_ast)"
    using r(2) form(2) params(2) by simp
  have printed: "printed_token_names_known tab (item_form_tokens ?f)"
    using head(3) r(3) form(3) printed_params
    by (simp add: qualified_printed_function_tokens_def printed_body_function_tokens_def named_item_tokens_def
         printed_token_names_known_def list_all_append)
  show ?thesis by (rule that[OF valid ast printed rest])
qed

lemma read_source_struct_form:
  assumes read: "read_item k tab tokens = Some (IStruct attrs v i [] [] fields,rest)"
    and source: "list_all (source_token_valid tab) tokens" and simple: "source_plain_fields fields"
  obtains f where "item_form_valid tab f" "item_form_ast f = IStruct attrs v i [] [] fields"
    "printed_token_names_known tab (item_form_tokens f)" "list_all (source_token_valid tab) rest"
proof -
  obtain n head body tail generics where n: "k = Suc n"
    and attrs: "read_attrs k tokens = Some (attrs,head)"
    and vis: "read_vis head = Some (v,Atom NameTok ''struct'' # body)"
    and name: "take_name tab body = Some (i,tail)"
    and gen: "read_generics n tab tail = Some ([],generics)"
    and read: "struct_tail n tab generics = Some (([],fields),rest)"
    by (rule read_source_struct_parts[OF read])
  obtain s where s: "item_name_valid tab s i" "list_all attribute_valid attrs"
    "printed_token_names_known tab (named_item_tokens attrs v ''struct'' s)"
    "list_all (source_token_valid tab) tail"
    by (rule read_named_item_header_source[OF source attrs vis name])
  have gen_source: "list_all (source_token_valid tab) generics"
    by (rule read_generics_remainder_has_source_tokens[OF s(4) gen])
  obtain end_fields where parsed: "read_fields n tab generics = Some (fields,end_fields)"
    and suffix: "(case fields of FNamed _ \<Rightarrow> end_fields = rest
      | _ \<Rightarrow> after_token (ty_sym '';'') end_fields = Some rest)"
    using read_plain_struct_tail_source[OF read] by blast
  obtain field_forms where field: "fields_form_valid tab field_forms" "fields_form_ast field_forms = fields"
    "printed_token_names_known tab (fields_form_tokens field_forms)" "list_all (source_token_valid tab) end_fields"
    using read_source_fields_form[OF parsed gen_source simple] by blast
  have rest: "list_all (source_token_valid tab) rest"
    using suffix field(4) by (cases fields; auto intro: after_token_preserves_source)
  have known: "printed_token_names_known tab (item_form_tokens (StructForm attrs v s i field_forms))"
    using s(3) field(3)
    by (cases field_forms; simp add: plain_struct_tokens_def printed_token_names_known_def ty_sym_def list_all_append)
  show ?thesis
  proof (rule that[of "StructForm attrs v s i field_forms"])
    show "item_form_valid tab (StructForm attrs v s i field_forms)" using s field by simp
    show "item_form_ast (StructForm attrs v s i field_forms) = IStruct attrs v i [] [] fields" using field by simp
  qed (fact known rest)+
qed

private lemma read_source_variant_form:
  assumes "read_variant k tab tokens = Some (i,fields)"
    and source: "list_all (source_token_valid tab) tokens" and valid: "source_plain_fields fields"
  shows "\<exists>f. (variant_form_valid tab f \<and> printed_token_names_known tab (variant_form_tokens f)) \<and>
      variant_form_ast f = (i,fields)"
proof -
  obtain tail where name: "take_name tab tokens = Some (i,tail)"
    and read: "whole (read_fields k tab) tail = Some fields"
    using assms(1) unfolding read_variant_def
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits)
  have parsed: "read_fields k tab tail = Some (fields,[])"
    using read by (auto simp: whole_def split: option.splits prod.splits list.splits)
  obtain s where s: "tokens = Atom NameTok s # tail" "printed_identifier s" "symbol tab s = Some i" "decl_name s"
    by (rule read_source_declared_name[OF name source_tokens_are_lexed[OF source]])
  have token: "source_token_valid tab (Atom NameTok s)" and tail: "list_all (source_token_valid tab) tail"
    using source unfolding s(1) by simp_all
  obtain f where f: "fields_form_valid tab f" "fields_form_ast f = fields"
    "printed_token_names_known tab (fields_form_tokens f)" "list_all (source_token_valid tab) []"
    using read_source_fields_form[OF parsed tail valid] by blast
  show ?thesis using s(2,3,4) f(1,2,3) token
    by (intro exI[of _ "(s,i,f)"]; simp add: variant_form_valid_def item_name_valid_def variant_form_ast_def
       variant_form_tokens_def printed_token_names_known_def source_token_valid_def)
qed

private lemma read_source_enum_variants:
  assumes "ty_map_options (read_variant k tab) (ty_csv ts) = Some rows"
    "list_all (source_token_valid tab) ts" "list_all (source_plain_fields \<circ> snd) rows"
  shows "\<exists>forms. list_all (variant_form_valid tab) forms \<and> map variant_form_ast forms = rows \<and>
      printed_token_names_known tab (join_tokens (ty_sym '','') (map variant_form_tokens forms))"
proof (rule read_source_fields_list[OF assms])
  fix ts row
  assume ts: "list_all (source_token_valid tab) ts" and valid: "(source_plain_fields \<circ> snd) row"
    and parsed: "read_variant k tab ts = Some row"
  obtain i fields where row: "row = (i,fields)" by (cases row)
  have fields: "source_plain_fields fields" using valid unfolding row by simp
  show "\<exists>f. (variant_form_valid tab f \<and> printed_token_names_known tab (variant_form_tokens f)) \<and>
      variant_form_ast f = row"
    unfolding row by (rule read_source_variant_form[OF parsed[unfolded row] ts fields])
qed

lemma read_source_enum_form:
  assumes read: "read_item k tab tokens = Some (IEnum attrs v i [] [] variants,rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and simple: "list_all (source_plain_fields \<circ> snd) variants"
  obtains f where "item_form_valid tab f" "item_form_ast f = IEnum attrs v i [] [] variants"
    "printed_token_names_known tab (item_form_tokens f)" "list_all (source_token_valid tab) rest"
proof -
  obtain n head body tail generics clause args where n: "k = Suc n"
    and attrs: "read_attrs k tokens = Some (attrs,head)"
    and vis: "read_vis head = Some (v,Atom NameTok ''enum'' # body)"
    and name: "take_name tab body = Some (i,tail)"
    and gen: "read_generics n tab tail = Some ([],generics)"
    and pred: "read_where n tab generics = Some ([],clause)"
    and brace: "take_block clause = Some (args,rest)"
    and variants: "ty_map_options (read_variant n tab) (ty_csv args) = Some variants"
    by (rule read_source_enum_parts[OF read])
  obtain s where s: "item_name_valid tab s i" "list_all attribute_valid attrs"
    "printed_token_names_known tab (named_item_tokens attrs v ''enum'' s)"
    "list_all (source_token_valid tab) tail"
    by (rule read_named_item_header_source[OF source attrs vis name])
  have gen_source: "list_all (source_token_valid tab) generics"
    by (rule read_generics_remainder_has_source_tokens[OF s(4) gen])
  have box: "clause = Group Curly args # rest" using brace
    by (cases clause; auto simp: take_block_def split: lexeme.splits delim.splits)
  have group: "source_token_valid tab (Group Curly args)" and rest: "list_all (source_token_valid tab) rest"
    using gen_source unfolding read_empty_where_is_identity[OF pred, symmetric] box by simp_all
  have args: "list_all (source_token_valid tab) args" by (rule source_valid_curly[OF group])
  obtain forms where forms: "list_all (variant_form_valid tab) forms" "map variant_form_ast forms = variants"
    "printed_token_names_known tab (join_tokens (ty_sym '','') (map variant_form_tokens forms))"
    using read_source_enum_variants[OF variants args simple] by blast
  have names: "printed_token_names_known tab (item_form_tokens (EnumForm attrs v s i forms))"
    using s(3) forms(3)
    by (simp add: plain_enum_tokens_def plain_enum_body_def printed_token_names_known_def list_all_append)
  show ?thesis
  proof (rule that[of "EnumForm attrs v s i forms"])
    show "item_form_valid tab (EnumForm attrs v s i forms)" using s forms by simp
    show "item_form_ast (EnumForm attrs v s i forms) = IEnum attrs v i [] [] variants" using forms by simp
  qed (fact names rest)+
qed


fun source_plain_trait_method where
  "source_plain_trait_method (FnSig i gs args ret ws) =
     (gs = [] \<and> ws = [] \<and> list_all source_parameter_supported args \<and> all_opt source_compound_type ret)"

lemma read_source_trait_method_form:
  assumes read: "read_trait_method k tab tokens = Some (sig,rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and supported: "source_plain_trait_method sig"
  obtains m where "trait_method_valid tab m" "trait_method_ast m = sig"
    "printed_token_names_known tab (trait_method_tokens m)" "list_all (source_token_valid tab) rest"
proof -
  obtain i params ret where sig: "sig = FnSig i [] params ret []"
    and params_ok: "list_all source_parameter_supported params" and ret_ok: "all_opt source_compound_type ret"
    using supported by (cases sig; auto)
  obtain head where written: "tokens = token_name ''fn'' # head"
    and parsed: "read_fn_sig k tab head = Some (sig,ty_sym '';'' # rest)"
    using source_plain_trait_method[OF read] by blast
  have head: "list_all (source_token_valid tab) head" using source unfolding written by simp
  obtain named group remainder ret_end where
    name: "take_name tab head = Some (i,named)"
    and gen: "read_generics k tab named = Some ([],Group Round group # remainder)"
    and args: "ty_map_options (read_param k tab) (ty_csv group) = Some params"
    and returns: "(if ty_starts (ty_sym ''->'') remainder then
      map_option (apfst Some) (read_type k tab (tl remainder)) else Some (None,remainder)) = Some (ret,ret_end)"
    and wh: "read_where k tab ret_end = Some ([],ty_sym '';'' # rest)"
    by (rule read_source_plain_signature[OF parsed[unfolded sig]])
  obtain s where name_src: "head = Atom NameTok s # named" "printed_identifier s"
      "symbol tab s = Some i" "decl_name s"
    by (rule read_source_declared_name[OF name source_tokens_are_lexed[OF head]])
  have named: "list_all (source_token_valid tab) named" using head unfolding name_src(1) by simp
  have group_rem: "list_all (source_token_valid tab) (Group Round group # remainder)"
    by (rule read_generics_remainder_has_source_tokens[OF named gen])
  have group: "list_all (source_token_valid tab) group" and rem: "list_all (source_token_valid tab) remainder"
    using group_rem by (simp_all add: source_token_valid_def list_all_iff)
  obtain ps where ps: "list_all (\<lambda>p. parameter_valid tab p \<and>
        printed_token_names_known tab (parameter_tokens p)) ps" "map parameter_ast ps = params"
    using read_source_parameter_list[OF args group params_ok] by blast
  have names: "printed_token_names_known tab (function_parameter_tokens ps)"
    unfolding function_parameter_tokens_def
    by (rule parameter_list_tokens_known; use ps in \<open>auto simp: list_all_iff\<close>)
  have good: "list_all (parameter_valid tab) ps" using ps by (auto simp: list_all_iff)
  obtain r where r: "return_form_valid tab r" "map_option compound_type_ast r = ret"
    "printed_token_names_known tab (return_form_tokens r)" "list_all (source_token_valid tab) ret_end"
    by (rule source_function_return[OF returns rem ret_ok])
  have rest: "list_all (source_token_valid tab) rest"
    using r(4) unfolding read_empty_where_is_identity[OF wh, symmetric] by simp
  have keyword: "printed_token_names_known tab [token_name ''fn'', Atom NameTok s]"
  proof (rule source_prefix_names_known[OF source])
    show "tokens = [token_name ''fn'', Atom NameTok s] @ named" unfolding written name_src(1) by simp
  qed
  let ?m = "\<lparr>method_name = s, method_id = i, method_params = ps, method_return = r\<rparr>"
  have valid: "trait_method_valid tab ?m"
    using name_src(2,3,4) good r(1) by (simp add: trait_method_valid_def item_name_valid_def)
  have ast: "trait_method_ast ?m = sig"
    using ps(2) r(2) by (simp add: sig trait_method_ast_def plain_trait_method_ast_def)
  have printed: "printed_token_names_known tab (trait_method_tokens ?m)"
    using keyword names r(3) by (simp add: trait_method_tokens_def plain_trait_method_tokens_def
      printed_token_names_known_def list_all_append ty_sym_def)
  show thesis by (rule that[OF valid ast printed rest])
qed

lemma read_source_trait_methods_forms:
  assumes read: "read_many n (read_trait_method k tab) tokens = Some sigs"
    and source: "list_all (source_token_valid tab) tokens"
    and supported: "list_all source_plain_trait_method sigs"
  shows "\<exists>ms. list_all (\<lambda>m. trait_method_valid tab m \<and>
     printed_token_names_known tab (trait_method_tokens m)) ms \<and> map trait_method_ast ms = sigs"
  using read source supported
proof (induction n arbitrary: tokens sigs)
  case 0
  then show ?case by (cases tokens; auto)
next
  case (Suc n)
  show ?case
  proof (cases tokens)
    case Nil
    then show ?thesis using Suc.prems by auto
  next
    case (Cons first tail)
    obtain sig rest more where next_method: "read_trait_method k tab tokens = Some (sig,rest)"
      and remaining: "read_many n (read_trait_method k tab) rest = Some more"
      and sigs: "sigs = sig # more"
      unfolding Cons using Suc.prems(1)[unfolded Cons]
      by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits if_splits)
    have sig: "source_plain_trait_method sig" and more: "list_all source_plain_trait_method more"
      using Suc.prems(3) unfolding sigs by simp_all
    obtain m where m: "trait_method_valid tab m" "trait_method_ast m = sig"
      "printed_token_names_known tab (trait_method_tokens m)" "list_all (source_token_valid tab) rest"
      by (rule read_source_trait_method_form[OF next_method Suc.prems(2) sig])
    obtain ms where ms: "list_all (\<lambda>m. trait_method_valid tab m \<and>
        printed_token_names_known tab (trait_method_tokens m)) ms" "map trait_method_ast ms = more"
      using Suc.IH[OF remaining m(4) more] by blast
    show ?thesis using m ms unfolding sigs by (intro exI[of _ "m # ms"]; simp)
  qed
qed

lemma read_source_trait_parts:
  assumes "read_item n tab tokens = Some (ITrait expected v tr [] [] [] sigs,rest)"
  obtains fuel head body named generics clause args where
    "n = Suc fuel"
    "read_attrs n tokens = Some (expected,head)"
    "read_vis head = Some (v,Atom NameTok ''trait'' # body)"
    "read_path tab body = Some (tr,named)"
    "read_generics fuel tab named = Some ([],generics)"
    "read_where fuel tab generics = Some ([],clause)"
    "take_block clause = Some (args,rest)"
    "read_many fuel (read_trait_method fuel tab) args = Some sigs"
proof -
  obtain fuel where n: "n = Suc fuel" using assms by (cases n) auto
  have result: "read_item (Suc fuel) tab tokens = Some (ITrait expected v tr [] [] [] sigs,rest)" using assms unfolding n .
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
  have tag_name: "tag = ''trait''"
  proof -
    consider (Here) "tag = ''trait''"
      | (Function) "tag = ''fn''"
      | (Sibling) "tag = ''struct''"
      | (Import) "tag = ''use''"
      | (Module) "tag = ''mod''"
      | (Alias) "tag = ''type''"
      | (Implementation) "tag = ''impl''"
      | (Trait) "tag = ''enum''"
      | (Constant) "tag = ''const''"
      | (Other) "tag \<noteq> ''trait''" "tag \<noteq> ''struct''" "tag \<noteq> ''fn''"
          "tag \<noteq> ''use''" "tag \<noteq> ''mod''" "tag \<noteq> ''type''"
          "tag \<noteq> ''impl''" "tag \<noteq> ''enum''" "tag \<noteq> ''const''"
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
  have bounds_nonempty: "read_bounds fuel tab bs \<noteq> Some []" for bs
  proof -
    have ne: "ty_split_aux (ty_sym ''+'') k acc bs \<noteq> []" for k acc
      by (induction bs arbitrary: k acc; simp split: prod.splits if_splits)
    show ?thesis unfolding read_bounds_def ty_parts_def
      using ne[of 0 "[]"] by (cases "ty_split_aux (ty_sym ''+'') 0 [] bs"; simp split: option.splits)
  qed
  let ?bounds = "\<lambda>ts. if ty_starts (ty_sym '':'') ts then
        (case split_plain (token_name ''where'') (tl ts) of (bs, suffix) \<Rightarrow>
          map_option (\<lambda>xs. (xs,dropWhile (Not \<circ> header_end) bs @ suffix))
                (read_bounds fuel tab (takeWhile (Not \<circ> header_end) bs)))
        else Some ([],ts)"
  have identity: "out = ts" if "?bounds ts = Some ([],out)" for ts out
    using that by (auto simp: Let_def map_option_eq_Some split: prod.splits if_splits
        dest: bounds_nonempty[THEN notE])
  have selected: "(read_path tab body \<bind> (\<lambda>(path,named).
      read_generics fuel tab named \<bind> (\<lambda>(gs,gen).
      ?bounds gen \<bind> (\<lambda>(bounds,after).
      read_where fuel tab after \<bind> (\<lambda>(ws,clause).
      take_block clause \<bind> (\<lambda>(args,suffix).
      read_many fuel (read_trait_method fuel tab) args \<bind> (\<lambda>methods.
      Some (ITrait attrs vis path gs bounds ws methods,suffix)))))))) =
       Some (ITrait expected v tr [] [] [] sigs,rest)"
    using raw unfolding tag_name by (simp add: Let_def cong: prod.case_cong if_cong)
  obtain path_pair where path_pair: "read_path tab body = Some path_pair"
    using selected unfolding Option.bind_eq_Some_conv by blast
  obtain tr' named where head: "read_path tab body = Some (tr',named)"
    using path_pair by (cases path_pair; simp)
  note after_path = selected[simplified head Option.bind.simps prod.case]
  obtain gen_pair where gen_pair: "read_generics fuel tab named = Some gen_pair"
    using after_path unfolding Option.bind_eq_Some_conv by blast
  obtain gs generics where gen: "read_generics fuel tab named = Some (gs,generics)"
    using gen_pair by (cases gen_pair; simp)
  note after_generics = after_path[simplified gen Option.bind.simps prod.case]
  obtain bounds_pair where bounds_pair: "?bounds generics = Some bounds_pair"
    using after_generics unfolding Option.bind_eq_Some_conv by blast
  obtain bounds after_bounds where bounds: "?bounds generics = Some (bounds,after_bounds)"
    using bounds_pair by (cases bounds_pair; simp)
  note after_constraints = after_generics[simplified bounds Option.bind.simps prod.case]
  obtain ws clause args where tail: "read_where fuel tab after_bounds = Some (ws,clause)"
    "take_block clause = Some (args,rest)" "read_many fuel (read_trait_method fuel tab) args = Some sigs"
    and fields: "attrs = expected" "vis = v" "tr' = tr" "gs = []" "bounds = []" "ws = []"
    using after_constraints by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits)
  have same: "after_bounds = generics" by (rule identity[OF bounds[unfolded fields(5)]])
  show ?thesis by (rule that[OF n]; use attrs vis tag tag_name n head gen tail fields same in simp_all)
qed

lemma source_trait_path_item:
  assumes read: "read_item n tab ts = Some (ITrait attrs v ids [] [] [] sigs,rest)"
    and source: "list_all (source_token_valid tab) ts" and sigs: "list_all source_plain_trait_method sigs"
  obtains p ms where "list_all attribute_valid attrs" "plain_path_valid tab p"
    "list_all (trait_method_valid tab) ms" "plain_type_ids p = ids" "map trait_method_ast ms = sigs"
    "printed_token_names_known tab (trait_path_item_tokens attrs v p ms)" "list_all (source_token_valid tab) rest"
proof -
  obtain fuel head body named generics clause args where parsed:
    "n = Suc fuel" "read_attrs n ts = Some (attrs,head)"
    "read_vis head = Some (v,Atom NameTok ''trait'' # body)"
    "read_path tab body = Some (ids,named)"
    "read_generics fuel tab named = Some ([],generics)"
    "read_where fuel tab generics = Some ([],clause)" "take_block clause = Some (args,rest)"
    "read_many fuel (read_trait_method fuel tab) args = Some sigs"
    by (rule read_source_trait_parts[OF read])
  have attrs: "list_all attribute_valid attrs" by (rule read_source_attrs_valid[OF source parsed(2)])
  obtain prefix where prefix: "ts = prefix @ head" using read_attrs_is_prefix[OF parsed(2)] by blast
  have head: "list_all (source_token_valid tab) head" using source unfolding prefix by (simp add: list_all_append)
  have layout: "head = visibility_tokens v @ Atom NameTok ''trait'' # body"
    by (rule read_visibility_tokens[OF parsed(3)])
  have point: "source_token_valid tab (Atom NameTok ''trait'')" and body: "list_all (source_token_valid tab) body"
    using head unfolding layout by (simp_all add: list_all_append)
  obtain p where p: "plain_path_valid tab p" "plain_type_ids p = ids"
    and written: "body = plain_type_tokens p @ named" using read_path_image[OF parsed(4) body] by blast
  have named: "list_all (source_token_valid tab) named" using body unfolding written by (simp add: list_all_append)
  have gen: "list_all (source_token_valid tab) generics"
    by (rule read_generics_remainder_has_source_tokens[OF named parsed(5)])
  have clause: "clause = Group Curly args # rest" using parsed(7)
    by (cases clause; auto simp: take_block_def split: lexeme.splits delim.splits)
  have args: "source_token_valid tab (Group Curly args)" and rest: "list_all (source_token_valid tab) rest"
    using gen unfolding read_empty_where_is_identity[OF parsed(6), symmetric] clause by simp_all
  obtain ms where methods: "list_all (\<lambda>m. trait_method_valid tab m \<and> printed_token_names_known tab (trait_method_tokens m)) ms"
    "map trait_method_ast ms = sigs"
    using read_source_trait_methods_forms[OF parsed(8) source_valid_curly[OF args] sigs] by blast
  have valid: "list_all (trait_method_valid tab) ms" using methods by (auto simp: list_all_iff)
  have attrs_known: "printed_token_names_known tab (outer_attribute_tokens attrs)"
    by (rule read_source_outer_attribute_names[OF source parsed(2)])
  have vis_known: "printed_token_names_known tab (visibility_tokens v)"
    by (rule read_visibility_names_known[OF parsed(3) head])
  have path_known: "printed_token_names_known tab (plain_type_tokens p)"
    by (rule source_prefix_names_known[OF body written])
  have methods_known: "printed_token_names_known tab (trait_body_tokens ms)"
    unfolding trait_body_tokens_def using methods(1)
    by (induction ms; simp add: printed_token_names_known_def list_all_append)
  have all: "printed_token_names_known tab (trait_path_item_tokens attrs v p ms)"
    using attrs_known vis_known point path_known methods_known unfolding trait_path_item_tokens_def trait_path_header_tokens_def
    by (simp add: printed_token_names_known_def source_token_valid_def list_all_append function_prefix_tokens_def token_name_def)
  show thesis by (rule that[OF attrs p(1) valid p(2) methods(2) all rest])
qed

end

end
