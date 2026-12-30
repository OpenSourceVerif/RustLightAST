theory Roundtrip_Items
  imports Roundtrip_Fields Roundtrip_Use Roundtrip_Compound_Types Roundtrip_Printed_Functions Roundtrip_Declaration_Header Roundtrip_Where_Type_Clauses Roundtrip_Plain_Splits
    Roundtrip_Printed_Expression_Arguments Roundtrip_Signature_Parameters
begin

record printed_trait_method =
  method_name :: string
  method_id :: sym_id
  method_generics :: "bare_generic_form list"
  method_params :: "(signature_binder \<times> compound_type_form) list"
  method_return :: "compound_type_form option"
  method_predicates :: "where_predicate_form list"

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
  assumes valid: "list_all attribute_valid attrs" and allows: "list_all is_item_attr attrs"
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
    compound_type_text t @ '' = '' @ argument_text e @ '';''"

definition constant_item_steps where
  "constant_item_steps attrs v t e =
     function_prefix_steps attrs v + (5 + (compound_type_steps t + (3 + (argument_steps e + 1))))"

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
    and type: "compound_type_valid tab t" and expr: "printed_argument_valid tab e"
  shows "lx_scan (constant_item_steps attrs v t e + n) (constant_item_text attrs v s t e @ rest) a st =
    lx_scan n rest (rev (constant_item_tokens attrs v s t (argument_tokens e)) @ a) st"
proof -
  let ?val = "argument_text e"
  let ?type = "compound_type_text t"
  let ?semi = "CHR '';'' # rest"
  obtain ec ecs where e_text: "?val = ec # ecs" and ec: "\<not> lx_space ec"
    using expr unfolding printed_argument_valid_def by (cases ?val; auto)
  have lex: "scans_as (argument_steps e) ?val (argument_tokens e)"
    using expr unfolding printed_argument_valid_def by blast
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
  have expr_scan: "lx_scan (argument_steps e + Suc n) (?val @ ?semi) acc stk =
      lx_scan (Suc n) ?semi (rev (argument_tokens e) @ acc) stk" for acc stk
    using scans[OF lex, where c="CHR '';''" and n="Suc n" and s=rest and a=acc and st=stk]
    by (simp only: simp_thms)
  let ?n1 = "argument_steps e + Suc n"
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
       lx_scan n rest (ty_sym '';'' # rev (argument_tokens e) @ ?e) st"
    by (rule trans[OF prefix trans[OF type_start trans[OF type_scan
        trans[OF expr_start trans[OF expr_scan scan_semicolon]]]]])
  show ?thesis using all
    by (simp only: fuel constant_item_text_def constant_item_tokens_def append_assoc
        rev_append rev.simps append_Cons append_Nil)

qed

definition plain_alias_tokens where
  "plain_alias_tokens attrs v s gs ws ty =
      named_item_tokens attrs v ''type'' s @ bare_generic_header_tokens gs @ where_clause_tokens ws @ ty_sym ''='' # ty @ [ty_sym '';'']"

lemma read_plain_alias:
  assumes attrs: "list_all attribute_valid attrs" "list_all is_item_attr attrs"
    and enough: "length attrs \<le> Suc k"
    and name: "symbol tab s = Some i" "decl_name s"
    and generics: "list_all (bare_generic_valid tab) gs"
    and where_types: "list_all (where_predicate_valid tab) ws"
    and where_fuel: "2 * weight (where_clause_tokens ws) \<le> Suc k"
    and read: "read_type (Suc k) tab (ts @ ty_sym '';'' # rest) = Some (t,ty_sym '';'' # rest)"
    and generic_fuel: "2 * weight (bare_generic_header_tokens gs) \<le> Suc k"
  shows "read_item (Suc (Suc k)) tab (plain_alias_tokens attrs v s gs ws ts @ rest) =
    Some (attributed_item attrs (IAlias v i (map bare_generic_ast gs) (map where_predicate_ast ws) t),rest)"
proof -
  let ?rhs = "ty_sym ''='' # ts @ ty_sym '';'' # rest"
  let ?clauses = "where_clause_tokens ws @ ?rhs"
  let ?body = "Atom NameTok s # bare_generic_header_tokens gs @ ?clauses"
  let ?after = "visibility_tokens v @ Atom NameTok ''type'' # ?body"
  have prefix: "read_attrs (Suc (Suc k)) (plain_alias_tokens attrs v s gs ws ts @ rest) = Some (attrs,?after)"
    using read_attrs_before_keyword[OF attrs(1) enough, of v "''type''" ?body]
    by (simp only: plain_alias_tokens_def named_item_tokens_def append_assoc append_Cons append_Nil)
  have vis: "read_vis ?after = Some (v,Atom NameTok ''type'' # ?body)"
    by (rule read_visibility; simp)
  have generic: "read_generics (Suc k) tab (bare_generic_header_tokens gs @ ?clauses) =
      Some (map bare_generic_ast gs,?clauses)"
    by (rule read_bare_generic_header[OF generics generic_fuel]; cases ws; simp add: where_clause_tokens_def token_name_def ty_sym_def)
  have clause: "read_where (Suc k) tab ?clauses = Some (map where_predicate_ast ws,?rhs)"
    by (rule read_where_clause[OF where_types where_fuel]; simp add: where_clause_boundary_def ty_sym_def)
  have eq: "after_token (ty_sym ''='') ?rhs = Some (ts @ ty_sym '';'' # rest)"
    and end_item: "after_token (ty_sym '';'') (ty_sym '';'' # rest) = Some rest"
    by (simp_all add: after_token_def ty_sym_def)
  show ?thesis by (subst read_item.simps(2);
     simp add: prefix vis name attrs(2) generic clause eq end_item read del: read_item.simps read_type.simps)
qed

definition plain_alias_text where
  "plain_alias_text attrs v s gs ws t = named_item_text attrs v ''type'' s @ bare_generic_header_text gs @ where_clause_text ws @ '' = '' @ t @ '';''"

lemma scan_plain_alias:
  assumes attrs: "list_all attribute_valid attrs"
    and name: "printed_identifier s"
    and gs: "list_all (bare_generic_valid tab) gs"
    and ws: "list_all (where_predicate_valid tab) ws"
    and first: "\<exists>c cs. text = c # cs \<and> \<not> lx_space c"
    and ty: "\<And>k us acc stack. lx_scan (steps+k) (text @ CHR '';'' # us) acc stack =
        lx_scan k (CHR '';'' # us) (rev ts @ acc) stack"
  shows "lx_scan (function_prefix_steps attrs v + (7 + bare_generic_header_steps gs + where_clause_steps ws + steps) + n) (plain_alias_text attrs v s gs ws text @ rest) a st =
       lx_scan n rest (rev (plain_alias_tokens attrs v s gs ws ts) @ a) st"
proof -
  let ?content = "text @ CHR '';'' # rest"
  let ?k = "steps + Suc n"
  let ?budget = "Suc (Suc (Suc ?k))"
  let ?acc = "rev (named_item_tokens attrs v ''type'' s) @ a"
  have word: "printed_identifier ''type''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  let ?gen = "bare_generic_header_text gs"
  let ?tail = "'' = '' @ ?content"
  let ?where = "where_clause_text ws"
  let ?wsteps = "where_clause_steps ws"
  let ?wtokens = "where_clause_tokens ws"
  let ?gsteps = "bare_generic_header_steps gs"
  let ?gtokens = "bare_generic_header_tokens gs"
  have space: "type_prefix_separator (CHR '' '')" "CHR '' '' \<noteq> CHR ''>''"
    by (simp_all add: type_prefix_separator_def)
  obtain suffix where leading: "?where @ ?tail = CHR '' '' # suffix"
    by (cases ws; auto simp: where_clause_text_def)
  have header: "lx_scan (function_prefix_steps attrs v + (3 + (?gsteps + (?wsteps + ?budget))))
        (named_item_text attrs v ''type'' s @ (?gen @ ?where @ ?tail)) a st =
        lx_scan (?wsteps + ?budget) (?where @ ?tail) (rev ?gtokens @ ?acc) st"
    unfolding append_assoc leading
    by (rule scan_named_generic_item[OF attrs word name gs space])
  have clause: "lx_scan (?wsteps + ?budget) (?where @ ?tail) (rev ?gtokens @ ?acc) st =
      lx_scan ?budget ?tail (rev ?wtokens @ rev ?gtokens @ ?acc) st"
    using scan_where_clause[OF ws space, of ?budget "''= '' @ ?content" "rev ?gtokens @ ?acc" st]
    by (simp only: append_Cons append_Nil append_assoc)
  obtain c cs where body: "text = c # cs" and c: "\<not> lx_space c" using first by blast
  have shape: "?content = c # (cs @ CHR '';'' # rest)" unfolding body by simp
  have sep: "lx_scan ?budget ('' = '' @ ?content) (rev ?wtokens @ rev ?gtokens @ ?acc) st =
      lx_scan ?k ?content (ty_sym ''='' # rev ?wtokens @ rev ?gtokens @ ?acc) st"
    unfolding shape by (rule scan_assignment_separator[OF c])
  have semicolon: "lx_scan (Suc n) (CHR '';'' # rest) acc st =
      lx_scan n rest (ty_sym '';'' # acc) st" for acc
    by (cases rest; subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def
        lx_punctuation_def lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)
  have fuel: "function_prefix_steps attrs v + (7 + ?gsteps + ?wsteps + steps) + n =
        function_prefix_steps attrs v + (3 + (?gsteps + (?wsteps + ?budget)))"
    by arith
  show ?thesis using trans[OF header trans[OF clause trans[OF sep trans[OF ty semicolon]]]]
    by (simp only: fuel plain_alias_text_def plain_alias_tokens_def append_assoc append_Cons append_Nil
        rev_append rev.simps)
qed

definition struct_tail_tokens where
  "struct_tail_tokens ws f =
    (case f of TupleFieldsForm _ \<Rightarrow> fields_form_tokens f @ where_clause_tokens ws
      | _ \<Rightarrow> where_clause_tokens ws @ fields_form_tokens f) @ struct_end_tokens f"

definition struct_tail_text where
  "struct_tail_text ws f =
    (case f of TupleFieldsForm _ \<Rightarrow> fields_form_text f @ where_clause_text ws
      | _ \<Rightarrow> where_clause_text ws @ fields_form_text f) @ struct_end_text f"

definition struct_tail_steps where
  "struct_tail_steps ws f = fields_form_steps f + where_clause_steps ws + length (struct_end_text f)"

lemma read_printed_struct_tail:
  assumes fields: "fields_form_valid tab f" and fuel: "2 * weight (fields_form_tokens f) \<le> Suc k"
    and predicates: "list_all (where_predicate_valid tab) ws"
    and budget: "2 * weight (where_clause_tokens ws) \<le> Suc k"
  shows "struct_tail (Suc k) tab (struct_tail_tokens ws f @ rest) =
    Some ((map where_predicate_ast ws,fields_form_ast f),rest)"
proof (cases f)
  case UnitFieldsForm
  let ?after = "ty_sym '';'' # rest"
  let ?clauses = "where_clause_tokens ws @ ?after"
  have clauses: "read_where (Suc k) tab ?clauses = Some (map where_predicate_ast ws,?after)"
    by (rule read_where_clause[OF predicates budget]; simp add: where_clause_boundary_def ty_sym_def)
  have no_tuple: "\<not> (\<exists>args tail. ?clauses = Group Round args # tail)"
    by (cases ws; simp add: where_clause_tokens_def token_name_def ty_sym_def)
  have parsed: "struct_tail (Suc k) tab ?clauses = Some ((map where_predicate_ast ws,FUnit),rest)"
    using clauses no_tuple
    by (cases ?clauses; auto simp: struct_tail_def after_token_def ty_sym_def split: lexeme.splits delim.splits)
  show ?thesis unfolding UnitFieldsForm using parsed by (simp add: struct_tail_tokens_def)
next
  case (TupleFieldsForm fs)
  let ?body = "join_tokens (ty_sym '','') (map tuple_field_form_tokens fs)"
  let ?after = "ty_sym '';'' # rest"
  let ?clauses = "where_clause_tokens ws @ ?after"
  have clauses: "read_where (Suc k) tab ?clauses = Some (map where_predicate_ast ws,?after)"
    by (rule read_where_clause[OF predicates budget]; simp add: where_clause_boundary_def ty_sym_def)
  have good: "list_all (tuple_field_form_valid tab) fs" using fields unfolding TupleFieldsForm by simp
  have bound: "2 * weight ?body \<le> Suc k"
    using fuel unfolding TupleFieldsForm by (simp only: fields_form_tokens.simps weight_nil_cons group_token_count; arith)
  have semi: "after_token (ty_sym '';'') ?after = Some rest" by (simp add: after_token_def ty_sym_def)
  show ?thesis unfolding TupleFieldsForm by (simp add: struct_tail_tokens_def struct_tail_def read_tuple_field_forms[OF good bound] clauses semi)
next
  case (NamedFieldsForm fs)
  let ?body = "join_tokens (ty_sym '','') (map named_field_form_tokens fs)"
  let ?after = "Group Curly ?body # rest"
  let ?clauses = "where_clause_tokens ws @ ?after"
  have clauses: "read_where (Suc k) tab ?clauses = Some (map where_predicate_ast ws,?after)"
    by (rule read_where_clause[OF predicates budget]; simp add: where_clause_boundary_def)
  have no_tuple: "\<not> (\<exists>args tail. ?clauses = Group Round args # tail)"
    by (cases ws; simp add: where_clause_tokens_def token_name_def)
  have good: "list_all (named_field_form_valid tab) fs" using fields unfolding NamedFieldsForm by simp
  have bound: "2 * weight ?body \<le> Suc k"
    using fuel unfolding NamedFieldsForm by (simp only: fields_form_tokens.simps weight_nil_cons group_token_count; arith)
  have parsed: "struct_tail (Suc k) tab ?clauses =
      Some ((map where_predicate_ast ws,FNamed (map named_field_form_ast fs)),rest)"
    using clauses no_tuple read_named_field_forms[OF good bound]
    by (cases ?clauses; auto simp: struct_tail_def split: lexeme.splits delim.splits)
  show ?thesis unfolding NamedFieldsForm using parsed by (simp add: struct_tail_tokens_def)
qed

lemma printed_struct_tail_boundary:
  "\<not> ty_starts (ty_sym ''<'') (struct_tail_tokens ws f @ rest)"
  by (cases f; cases ws; simp add: struct_tail_tokens_def where_clause_tokens_def ty_sym_def token_name_def)

lemma printed_struct_tail_first:
  "\<exists>c cs. struct_tail_text ws f @ rest = c # cs \<and> type_prefix_separator c \<and> c \<noteq> CHR ''>''"
  by (cases f; cases ws; auto simp: struct_tail_text_def where_clause_text_def type_prefix_separator_def parens_def enclosure_def)

lemma printed_struct_tail_width:
  assumes fields: "fields_form_valid tab f" and predicates: "list_all (where_predicate_valid tab) ws"
  shows "struct_tail_steps ws f \<le> length (struct_tail_text ws f)"
  using fields_form_fuel[OF fields] where_clause_width[OF predicates]
  by (cases f; simp add: struct_tail_steps_def struct_tail_text_def; arith)

private lemma scan_printed_struct_terminator:
  "lx_scan (length (struct_end_text f) + k) (struct_end_text f @ rest) a st =
      lx_scan k rest (rev (struct_end_tokens f) @ a) st"
proof -
  have semi: "lx_scan (Suc k) (CHR '';'' # rest) a st = lx_scan k rest (ty_sym '';'' # a) st"
    by (cases rest; subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def
        lx_digit_def lx_punctuation_def lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)
  show ?thesis using semi by (cases f; simp del: lx_scan.simps)
qed

lemma scan_printed_struct_tail:
  assumes fields: "fields_form_valid tab f" and predicates: "list_all (where_predicate_valid tab) ws"
  shows "lx_scan (struct_tail_steps ws f + n) (struct_tail_text ws f @ rest) a st =
    lx_scan n rest (rev (struct_tail_tokens ws f) @ a) st"
proof -
  let ?end = "struct_end_text f @ rest"
  let ?f = "fields_form_steps f"
  let ?w = "where_clause_steps ws"
  let ?n = "length (struct_end_text f) + n"
  let ?a = "rev (fields_form_tokens f)"
  let ?b = "rev (where_clause_tokens ws)"
  have ending: "lx_scan ?n ?end acc st = lx_scan n rest (rev (struct_end_tokens f) @ acc) st" for acc
    by (rule scan_printed_struct_terminator)
  show ?thesis
  proof (cases "\<exists>fs. f = TupleFieldsForm fs")
    case True
    have field: "lx_scan (?f + (?w + ?n)) (fields_form_text f @ where_clause_text ws @ ?end) a st =
        lx_scan (?w + ?n) (where_clause_text ws @ ?end) (?a @ a) st"
      by (rule scan_fields_form[OF fields])
    have clause: "lx_scan (?w + ?n) (where_clause_text ws @ ?end) (?a @ a) st =
        lx_scan ?n ?end (?b @ ?a @ a) st"
    proof -
      have end_chars: "?end = CHR '';'' # rest" using True by auto
      have separator: "type_prefix_separator (CHR '';'')" by (simp add: type_prefix_separator_def)
      show ?thesis unfolding end_chars by (rule scan_where_clause[OF predicates separator]; simp)
    qed
    have text_eq: "struct_tail_text ws f = fields_form_text f @ where_clause_text ws @ struct_end_text f"
      using True by (auto simp: struct_tail_text_def)
    have tokens_eq: "struct_tail_tokens ws f = fields_form_tokens f @ where_clause_tokens ws @ struct_end_tokens f"
      using True by (auto simp: struct_tail_tokens_def)
    show ?thesis using trans[OF field trans[OF clause ending]]
      by (simp only: struct_tail_steps_def text_eq tokens_eq add.assoc append_assoc rev_append)
  next
    case False
    obtain c cs where body: "fields_form_text f @ ?end = c # cs" and boundary: "type_prefix_separator c" "c \<noteq> CHR ''>''"
      using False by (cases f; auto simp: type_prefix_separator_def)
    have clause: "lx_scan (?w + (?f + ?n)) (where_clause_text ws @ fields_form_text f @ ?end) a st =
        lx_scan (?f + ?n) (fields_form_text f @ ?end) (?b @ a) st"
      unfolding body by (rule scan_where_clause[OF predicates boundary])
    have field: "lx_scan (?f + ?n) (fields_form_text f @ ?end) (?b @ a) st =
        lx_scan ?n ?end (?a @ ?b @ a) st"
      by (rule scan_fields_form[OF fields])
    have fuel: "?f + ?w + length (struct_end_text f) + n = ?w + (?f + ?n)" by arith
    have text_eq: "struct_tail_text ws f = where_clause_text ws @ fields_form_text f @ struct_end_text f"
      using False by (cases f; simp_all add: struct_tail_text_def)
    have tokens_eq: "struct_tail_tokens ws f = where_clause_tokens ws @ fields_form_tokens f @ struct_end_tokens f"
      using False by (cases f; simp_all add: struct_tail_tokens_def)
    show ?thesis using trans[OF clause trans[OF field ending]]
      by (simp only: struct_tail_steps_def text_eq tokens_eq fuel append_assoc rev_append)
  qed
qed


private lemma struct_tail_weight:
  "weight (struct_tail_tokens ws f) =
    weight (where_clause_tokens ws) + weight (fields_form_tokens f) + weight (struct_end_tokens f)"
  by (cases f; simp add: struct_tail_tokens_def weight_append add.commute add.left_commute)

definition plain_struct_tokens where
  "plain_struct_tokens attrs v s gs ws f = named_item_tokens attrs v ''struct'' s @
    bare_generic_header_tokens gs @ struct_tail_tokens ws f"

definition plain_struct_text where
  "plain_struct_text attrs v s gs ws f = named_item_text attrs v ''struct'' s @
    bare_generic_header_text gs @ struct_tail_text ws f"

definition plain_struct_steps where
  "plain_struct_steps attrs v gs ws f = function_prefix_steps attrs v + 3 + bare_generic_header_steps gs + struct_tail_steps ws f"

lemma read_plain_struct_item:
  assumes attrs: "list_all attribute_valid attrs" and fuel: "length attrs \<le> Suc k"
    and name: "symbol tab s = Some i" "decl_name s" and fields: "fields_form_valid tab f"
    and gs: "list_all (bare_generic_valid tab) gs"
    and predicates: "list_all (where_predicate_valid tab) ws"
    and budget: "2 * weight (fields_form_tokens f) \<le> Suc k" "2 * weight (where_clause_tokens ws) \<le> Suc k"
    and generic_fuel: "2 * weight (bare_generic_header_tokens gs) \<le> Suc k"
  shows "read_item (Suc (Suc k)) tab (plain_struct_tokens attrs v s gs ws f @ rest) =
      Some (IStruct attrs v i (map bare_generic_ast gs) (map where_predicate_ast ws) (fields_form_ast f),rest)"
proof -
  let ?suffix = "struct_tail_tokens ws f @ rest"
  let ?body = "Atom NameTok s # bare_generic_header_tokens gs @ ?suffix"
  let ?after = "visibility_tokens v @ Atom NameTok ''struct'' # ?body"
  have attributes: "read_attrs (Suc (Suc k)) (plain_struct_tokens attrs v s gs ws f @ rest) = Some (attrs,?after)"
    using read_attrs_before_keyword[OF attrs fuel, of v "''struct''" ?body]
    by (simp only: plain_struct_tokens_def named_item_tokens_def append_assoc append_Cons append_Nil)
  have vis: "read_vis ?after = Some (v,Atom NameTok ''struct'' # ?body)"
    by (rule read_visibility; simp)
  have parsed_generics: "read_generics (Suc k) tab (bare_generic_header_tokens gs @ ?suffix)
      = Some (map bare_generic_ast gs,?suffix)"
    by (rule read_bare_generic_header[OF gs generic_fuel printed_struct_tail_boundary])
  have rest: "struct_tail (Suc k) tab ?suffix = Some ((map where_predicate_ast ws,fields_form_ast f),rest)"
    by (rule read_printed_struct_tail[OF fields budget(1) predicates budget(2)])
  show ?thesis
    by (subst read_item.simps(2); simp add: attributes vis name parsed_generics rest del: read_item.simps)
qed

lemma print_plain_struct_item:
  assumes "symbol tab s = Some i" "fields_form_valid tab f" "list_all (bare_generic_valid tab) gs"
      "list_all (where_predicate_valid tab) ws"
  shows "item_text tab (IStruct attrs v i (map bare_generic_ast gs) (map where_predicate_ast ws) (fields_form_ast f)) =
    plain_struct_text attrs v s gs ws f"
  using print_fields_form[OF assms(2)] printed_name[OF assms(1)] print_bare_generic_header[OF assms(3)]
    print_where_clause[OF assms(4)]
  by (cases f; simp add: plain_struct_text_def struct_tail_text_def named_item_text_def function_prefix_text_def)

lemma scan_plain_struct:
  assumes attrs: "list_all attribute_valid attrs" and name: "printed_identifier s" and fields: "fields_form_valid tab f"
    and gs: "list_all (bare_generic_valid tab) gs" and predicates: "list_all (where_predicate_valid tab) ws"
  shows "lx_scan (plain_struct_steps attrs v gs ws f + n) (plain_struct_text attrs v s gs ws f @ rest) a st =
     lx_scan n rest (rev (plain_struct_tokens attrs v s gs ws f) @ a) st"
proof -
  let ?frag = "struct_tail_text ws f @ rest"
  let ?budget = "struct_tail_steps ws f + n"
  let ?p = "named_item_tokens attrs v ''struct'' s @ bare_generic_header_tokens gs"
  have word: "printed_identifier ''struct''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  obtain c cs where shape: "?frag = c # cs" and boundary: "type_prefix_separator c" "c \<noteq> CHR ''>''"
    using printed_struct_tail_first by blast
  have head: "lx_scan (function_prefix_steps attrs v + (3 + (bare_generic_header_steps gs + ?budget)))
      (named_item_text attrs v ''struct'' s @ (bare_generic_header_text gs @ ?frag)) a st =
     lx_scan ?budget ?frag (rev ?p @ a) st"
    using scan_named_generic_item[OF attrs word name gs boundary, of v ?budget cs a st]
    by (simp only: shape rev_append append_assoc)
  have tail: "lx_scan ?budget ?frag (rev ?p @ a) st =
    lx_scan n rest (rev (struct_tail_tokens ws f) @ rev ?p @ a) st"
    using scan_printed_struct_tail[OF fields predicates, of n rest "rev ?p @ a" st] by (simp only: append_assoc)
  show ?thesis using trans[OF head tail]
    by (simp only: plain_struct_steps_def plain_struct_text_def plain_struct_tokens_def add.assoc
         append_assoc rev_append)
qed

lemma plain_struct_fuel:
  assumes "list_all attribute_valid attrs" "fields_form_valid tab f" "list_all (bare_generic_valid tab) gs"
    "list_all (where_predicate_valid tab) ws"
  shows "plain_struct_steps attrs v gs ws f \<le> length (plain_struct_text attrs v s gs ws f)"
  using function_prefix_fuel[OF assms(1), of v] printed_struct_tail_width[OF assms(2,4)] bare_generic_header_width[OF assms(3)]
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
  "plain_enum_tokens attrs v s gs ws fs = named_item_tokens attrs v ''enum'' s @ bare_generic_header_tokens gs @ where_clause_tokens ws @ [Group Curly (plain_enum_body fs)]"

definition plain_enum_text where
  "plain_enum_text attrs v s gs ws fs = named_item_text attrs v ''enum'' s @ bare_generic_header_text gs @ where_clause_text ws @ '' '' @ braces (comma_join (map variant_form_text fs))"

definition plain_enum_body_steps where
  "plain_enum_body_steps fs = (if fs = [] then 3 else 5 + comma_list_steps variant_form_steps fs)"

definition plain_enum_steps where
  "plain_enum_steps attrs v gs ws fs = function_prefix_steps attrs v + 3 + bare_generic_header_steps gs + where_clause_steps ws + plain_enum_body_steps fs"

lemma read_plain_enum_item:
  assumes attrs: "list_all attribute_valid attrs" and fuel: "length attrs \<le> Suc k"
    and name: "symbol tab s = Some i" "decl_name s" and fs: "list_all (variant_form_valid tab) fs"
    and gs: "list_all (bare_generic_valid tab) gs"
    and predicates: "list_all (where_predicate_valid tab) ws"
    and predicate_budget: "2 * weight (where_clause_tokens ws) \<le> Suc k"
    and budget: "2 * weight (plain_enum_body fs) \<le> Suc k"
    and generic_fuel: "2 * weight (bare_generic_header_tokens gs) \<le> Suc k"
  shows "read_item (Suc (Suc k)) tab (plain_enum_tokens attrs v s gs ws fs @ rest) =
      Some (IEnum attrs v i (map bare_generic_ast gs) (map where_predicate_ast ws) (map variant_form_ast fs),rest)"
proof -
  let ?group = "Group Curly (plain_enum_body fs) # rest"
  let ?clauses = "where_clause_tokens ws @ ?group"
  let ?body = "Atom NameTok s # bare_generic_header_tokens gs @ ?clauses"
  let ?after = "visibility_tokens v @ Atom NameTok ''enum'' # ?body"
  have attributes: "read_attrs (Suc (Suc k)) (plain_enum_tokens attrs v s gs ws fs @ rest) = Some (attrs,?after)"
    using read_attrs_before_keyword[OF attrs fuel, of v "''enum''" ?body]
    by (simp only: plain_enum_tokens_def named_item_tokens_def append_assoc append_Cons append_Nil)
  have vis: "read_vis ?after = Some (v,Atom NameTok ''enum'' # ?body)" by (rule read_visibility; simp)
  have parsed_generics: "read_generics (Suc k) tab (bare_generic_header_tokens gs @ ?clauses)
      = Some (map bare_generic_ast gs,?clauses)"
    by (rule read_bare_generic_header[OF gs generic_fuel]; cases ws; simp add: where_clause_tokens_def token_name_def ty_sym_def)
  have clauses: "read_where (Suc k) tab ?clauses = Some (map where_predicate_ast ws,?group)"
    by (rule read_where_clause[OF predicates predicate_budget]; simp add: where_clause_boundary_def)
  have rows: "ty_map_options (read_variant (Suc k) tab) (ty_csv (plain_enum_body fs)) =
      Some (map variant_form_ast fs)"
    unfolding plain_enum_body_def by (rule read_variant_forms[OF fs budget[unfolded plain_enum_body_def]])
  show ?thesis
    by (subst read_item.simps(2); simp add: attributes vis name parsed_generics clauses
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
    and fs: "list_all (variant_form_valid tab) fs" and gs: "list_all (bare_generic_valid tab) gs"
    and predicates: "list_all (where_predicate_valid tab) ws"
  shows "lx_scan (plain_enum_steps attrs v gs ws fs + n) (plain_enum_text attrs v s gs ws fs @ rest) a st =
     lx_scan n rest (rev (plain_enum_tokens attrs v s gs ws fs) @ a) st"
proof -
  let ?remaining = "braces (comma_join (map variant_form_text fs)) @ rest"
  let ?fuel = "plain_enum_body_steps fs + n"
  let ?header = "named_item_tokens attrs v ''enum'' s @ bare_generic_header_tokens gs"
  let ?written = "where_clause_text ws @ CHR '' '' # ?remaining"
  let ?wcost = "where_clause_steps ws + ?fuel"
  let ?wacc = "rev (where_clause_tokens ws) @ rev ?header @ a"
  have enum: "printed_identifier ''enum''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have space: "type_prefix_separator (CHR '' '')" "CHR '' '' \<noteq> CHR ''>''"
    by (simp_all add: type_prefix_separator_def)
  obtain suffix where written: "?written = CHR '' '' # suffix"
    by (cases ws; auto simp: where_clause_text_def)
  have head: "lx_scan (function_prefix_steps attrs v + (3 + (bare_generic_header_steps gs + ?wcost)))
      (named_item_text attrs v ''enum'' s @ (bare_generic_header_text gs @ ?written)) a st =
     lx_scan ?wcost ?written (rev ?header @ a) st"
    unfolding written using scan_named_generic_item[OF attrs enum name gs space, of v ?wcost suffix a st]
    by (simp only: rev_append append_assoc)
  have clauses: "lx_scan ?wcost ?written (rev ?header @ a) st =
      lx_scan ?fuel (CHR '' '' # ?remaining) ?wacc st"
    by (rule scan_where_clause[OF predicates space]; simp only: append_assoc)
  have body: "lx_scan ?fuel (CHR '' '' # ?remaining) ?wacc st =
      lx_scan n rest (Group Curly (plain_enum_body fs) # ?wacc) st"
    using scan_plain_enum_body[OF fs, of n rest ?wacc st]
    by (simp only: append_Cons append_Nil)
  show ?thesis using trans[OF head trans[OF clauses body]]
    by (simp only: plain_enum_steps_def plain_enum_tokens_def plain_enum_text_def append_assoc
        add.assoc append_Cons append_Nil rev_append rev.simps)
qed

lemma print_plain_enum_item:
  assumes name: "symbol tab s = Some i" and fs: "list_all (variant_form_valid tab) fs" and gs: "list_all (bare_generic_valid tab) gs"
    and predicates: "list_all (where_predicate_valid tab) ws"
  shows "item_text tab (IEnum attrs v i (map bare_generic_ast gs) (map where_predicate_ast ws) (map variant_form_ast fs)) = plain_enum_text attrs v s gs ws fs"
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
        function_prefix_text_def list.map print_bare_generic_header[OF gs] print_where_clause[OF predicates] append_assoc append_Nil append_Cons)
qed

lemma plain_enum_fuel:
  assumes attrs: "list_all attribute_valid attrs" and fs: "list_all (variant_form_valid tab) fs" and gs: "list_all (bare_generic_valid tab) gs"
    and predicates: "list_all (where_predicate_valid tab) ws"
  shows "plain_enum_steps attrs v gs ws fs \<le> length (plain_enum_text attrs v s gs ws fs)"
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
  show ?thesis using function_prefix_fuel[OF attrs, of v] steps bare_generic_header_width[OF gs] where_clause_width[OF predicates]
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
  "plain_trait_method_tokens name gs ps ret ws =
    [token_name ''fn'', Atom NameTok name] @ bare_generic_header_tokens gs @
      Group Round (function_parameter_tokens ps) # return_form_tokens ret @ where_clause_tokens ws @ [ty_sym '';'']"

definition plain_trait_method_ast where
  "plain_trait_method_ast i gs ps ret ws =
    FnSig i (map bare_generic_ast gs) (map parameter_ast ps) (map_option compound_type_ast ret)
      (map where_predicate_ast ws)"

lemma read_plain_trait_method:
  assumes name: "symbol tab name = Some i" "decl_name name"
    and params: "list_all (parameter_valid tab) ps" and params_fuel: "2 * weight (function_parameter_tokens ps) \<le> Suc k"
    and ret: "return_form_valid tab r" and ret_fuel: "2 * weight (return_form_tokens r) \<le> Suc k"
    and generics: "list_all (bare_generic_valid tab) gs" and predicates: "list_all (where_predicate_valid tab) ws"
    and where_fuel: "2 * weight (where_clause_tokens ws) \<le> Suc k"
    and generic_fuel: "2 * weight (bare_generic_header_tokens gs) \<le> Suc k"
  shows "read_trait_method (Suc k) tab (plain_trait_method_tokens name gs ps r ws @ rest) =
      Some (plain_trait_method_ast i gs ps r ws, rest)"
proof -
  have end_token: "(\<exists>b tail. ty_sym '';'' # rest = Group Curly b # tail) \<or>
      (\<exists>tail. ty_sym '';'' # rest = ty_sym '';'' # tail)" by blast
  have signature:
    "read_fn_sig (Suc k) tab (Atom NameTok name # bare_generic_header_tokens gs @
      Group Round (function_parameter_tokens ps) # return_form_tokens r @ where_clause_tokens ws @ ty_sym '';'' # rest) =
     Some (plain_trait_method_ast i gs ps r ws, ty_sym '';'' # rest)"
    unfolding plain_trait_method_ast_def
    by (rule read_generic_signature_at_boundary[OF name ret params generics predicates where_fuel ret_fuel params_fuel generic_fuel end_token])
  show ?thesis
    unfolding read_trait_method_def plain_trait_method_tokens_def
    by (simp only: append_Cons append_Nil append_assoc signature;
      simp add: after_token_def token_name_def ty_sym_def signature[unfolded ty_sym_def] append_assoc)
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
  "plain_trait_method_text name gs ps ret ws =
    ''fn '' @ name @ bare_generic_header_text gs @ parens (comma_join (map parameter_text ps)) @
      return_form_text ret @ where_clause_text ws @ '';''"

definition plain_trait_method_steps where
  "plain_trait_method_steps gs ps ret ws =
    5 + bare_generic_header_steps gs + parameter_list_steps ps + return_form_steps ret + where_clause_steps ws + 1"

lemma print_plain_trait_method:
  assumes name: "symbol tab s = Some i" and args: "list_all (parameter_valid tab) ps"
    and ret: "return_form_valid tab r"
    and gs: "list_all (bare_generic_valid tab) gs" and ws: "list_all (where_predicate_valid tab) ws"
  shows "signature_text tab (plain_trait_method_ast i gs ps r ws) @ '';'' = plain_trait_method_text s gs ps r ws"
proof -
  have returns: "optional_text '' -> '' (type_text tab) (map_option compound_type_ast r) = return_form_text r"
    using ret unfolding return_form_text_def return_form_valid_def
    by (cases r; auto simp: optional_text_def print_compound_type)
  show ?thesis
    apply (simp only: plain_trait_method_ast_def signature_text.simps)
    apply (subst parameter_list_text_agrees[OF args])
    apply (subst returns)
    by (simp add: print_where_clause[OF ws] printed_name[OF name]
        print_bare_generic_header[OF gs, unfolded map_map] plain_trait_method_text_def)
qed

lemma scan_plain_trait_method:
  assumes name: "printed_identifier s" and params: "list_all (parameter_valid tab) ps"
    and ret: "return_form_valid tab r"
    and gs: "list_all (bare_generic_valid tab) gs" and ws: "list_all (where_predicate_valid tab) ws"
  shows "lx_scan (plain_trait_method_steps gs ps r ws + n) (plain_trait_method_text s gs ps r ws @ rest) a st =
    lx_scan n rest (rev (plain_trait_method_tokens s gs ps r ws) @ a) st"
proof -
  let ?header = "''fn '' @ s @ bare_generic_header_text gs @ parens (comma_join (map parameter_text ps))"
  let ?stack = "Group Round (function_parameter_tokens ps) # rev (bare_generic_header_tokens gs) @
            Atom NameTok s # Atom NameTok ''fn'' # a"
  let ?acc = "rev (return_form_tokens r) @ ?stack"
  let ?remaining = "where_clause_steps ws + Suc n"
  let ?semi = "CHR '';'' # rest"
  let ?clause = "where_clause_text ws @ ?semi"
  let ?prefix_fuel = "5 + bare_generic_header_steps gs + parameter_list_steps ps"
  let ?tail_fuel = "return_form_steps r + ?remaining"
  have heading: "lx_scan (?prefix_fuel + ?tail_fuel) (?header @ return_form_text r @ ?clause) a st =
      lx_scan ?tail_fuel (return_form_text r @ ?clause) ?stack st"
    by (simp only: append_assoc scan_generic_function_arguments[OF name params gs])
  obtain c cs where clause: "?clause = c # cs" and stop: "c = CHR '' '' \<or> c = CHR '';''"
    by (cases ws; auto simp: where_clause_text_def)
  have boundary: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
    using stop by blast
  have read_return: "lx_scan ?tail_fuel (return_form_text r @ ?clause) ?stack st =
      lx_scan ?remaining ?clause ?acc st"
    unfolding clause by (rule scan_return_at_separator[OF ret boundary])
  have semi: "type_prefix_separator (CHR '';'')" by (simp add: type_prefix_separator_def)
  have after_where: "lx_scan ?remaining ?clause ?acc st =
      lx_scan (Suc n) ?semi (rev (where_clause_tokens ws) @ ?acc) st"
    by (rule scan_where_clause[OF ws semi]; simp)
  have tail: "lx_scan (Suc n) ?semi (rev (where_clause_tokens ws) @ ?acc) st =
      lx_scan n rest (ty_sym '';'' # rev (where_clause_tokens ws) @ ?acc) st"
    by (rule scan_semicolon)
  have fuel: "plain_trait_method_steps gs ps r ws + n = ?prefix_fuel + ?tail_fuel"
    unfolding plain_trait_method_steps_def by arith
  show ?thesis unfolding fuel plain_trait_method_text_def plain_trait_method_tokens_def
    using trans[OF heading trans[OF read_return trans[OF after_where tail]]]
    by (simp only: rev_append rev.simps append_Cons append_Nil append_assoc token_name_def)
qed

definition trait_method_valid :: "symtab \<Rightarrow> printed_trait_method \<Rightarrow> bool" where
  "trait_method_valid tab m =
    (item_name_valid tab (method_name m) (method_id m) \<and> list_all (parameter_valid tab) (method_params m) \<and>
     return_form_valid tab (method_return m) \<and> list_all (bare_generic_valid tab) (method_generics m) \<and>
     list_all (where_predicate_valid tab) (method_predicates m))"

definition trait_method_ast where
  "trait_method_ast m = plain_trait_method_ast (method_id m) (method_generics m) (method_params m) (method_return m) (method_predicates m)"

definition trait_method_tokens where
  "trait_method_tokens m = plain_trait_method_tokens (method_name m) (method_generics m) (method_params m) (method_return m) (method_predicates m)"

definition trait_method_text where
  "trait_method_text m = plain_trait_method_text (method_name m) (method_generics m) (method_params m) (method_return m) (method_predicates m)"

definition trait_method_steps where
  "trait_method_steps m = plain_trait_method_steps (method_generics m) (method_params m) (method_return m) (method_predicates m)"

lemma read_complete_trait_method:
  assumes valid: "trait_method_valid tab m" and limit: "2 * weight (trait_method_tokens m) \<le> k"
  shows "read_trait_method k tab (trait_method_tokens m @ rest) = Some (trait_method_ast m,rest)"
proof -
  obtain fuel where k: "k = Suc fuel"
    using limit unfolding trait_method_tokens_def plain_trait_method_tokens_def token_name_def
    by (cases k; auto simp: weight_def)
  have found: "symbol tab (method_name m) = Some (method_id m)" and decl: "decl_name (method_name m)"
    and params: "list_all (parameter_valid tab) (method_params m)" and ret: "return_form_valid tab (method_return m)"
      and gs: "list_all (bare_generic_valid tab) (method_generics m)" and ws: "list_all (where_predicate_valid tab) (method_predicates m)"
    using valid by (simp_all add: trait_method_valid_def item_name_valid_def)
  have size: "weight (trait_method_tokens m) =
      4 + weight (bare_generic_header_tokens (method_generics m)) +
      weight (function_parameter_tokens (method_params m)) + weight (return_form_tokens (method_return m)) +
      weight (where_clause_tokens (method_predicates m))"
    unfolding trait_method_tokens_def plain_trait_method_tokens_def
    by (simp only: weight_nil_cons group_token_count weight_append ty_node_count.simps(1)
        token_name_def ty_sym_def append_Cons append_Nil; arith)
  have params_fuel: "2 * weight (function_parameter_tokens (method_params m)) \<le> Suc fuel"
    and ret_fuel: "2 * weight (return_form_tokens (method_return m)) \<le> Suc fuel"
    and generic_fuel: "2 * weight (bare_generic_header_tokens (method_generics m)) \<le> Suc fuel"
    and where_fuel: "2 * weight (where_clause_tokens (method_predicates m)) \<le> Suc fuel"
    using limit unfolding k size by (simp only: add_mult_distrib2; arith)+
  show ?thesis unfolding k trait_method_tokens_def trait_method_ast_def
    by (rule read_plain_trait_method[OF found decl params params_fuel ret ret_fuel gs ws where_fuel generic_fuel])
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
      "list_all (bare_generic_valid tab) (method_generics m)" "list_all (where_predicate_valid tab) (method_predicates m)"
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

definition trait_bound_tokens where
  "trait_bound_tokens bs =
    (if bs = [] then [] else ty_sym '':'' # written_bound_list_tokens bs)"

definition trait_bound_text where
  "trait_bound_text bs =
    (if bs = [] then [] else '': '' @ written_bound_list_text bs)"

definition trait_bound_steps where
  "trait_bound_steps bs = (if bs = [] then 0 else 2 + written_bound_list_steps bs)"

definition read_trait_bounds where
  "read_trait_bounds fuel tab ts =
    (if ty_starts (ty_sym '':'') ts then
       (let (bs, suffix) = split_plain (token_name ''where'') (tl ts);
            (bs', suite) = (takeWhile (Not \<circ> header_end) bs, dropWhile (Not \<circ> header_end) bs)
        in map_option (\<lambda>xs. (xs,suite @ suffix)) (read_bounds fuel tab bs'))
     else Some ([],ts))"

lemma trait_bound_tokens_names:
  assumes "list_all (written_bound_valid tab) bs"
  shows "printed_token_names_known tab (trait_bound_tokens bs)"
  using written_bound_list_names[OF assms] by (simp add: trait_bound_tokens_def printed_token_names_known_def ty_sym_def)

lemma print_trait_bounds:
  assumes "list_all (written_bound_valid tab) bs"
  shows "(if map written_bound_ast bs = [] then [] else '': '' @ bounds_text tab (map written_bound_ast bs)) =
    trait_bound_text bs"
  by (simp add: trait_bound_text_def print_written_bound_list[OF assms])

lemma trait_bound_width:
  assumes "list_all (written_bound_valid tab) bs"
  shows "trait_bound_steps bs \<le> length (trait_bound_text bs)"
  using written_bound_list_width[OF assms] by (simp add: trait_bound_steps_def trait_bound_text_def)

lemma scan_trait_bounds:
  assumes valid: "list_all (written_bound_valid tab) bs" and ending: "type_prefix_separator c" "c \<noteq> CHR ''>''"
  shows "lx_scan (trait_bound_steps bs + n) (trait_bound_text bs @ c # rest) a st =
    lx_scan n (c # rest) (rev (trait_bound_tokens bs) @ a) st"
proof (cases "bs = []")
  case True
  then show ?thesis by (simp add: trait_bound_steps_def trait_bound_text_def trait_bound_tokens_def del: lx_scan.simps)
next
  case False
  let ?text = "written_bound_list_text bs"
  let ?fuel = "written_bound_list_steps bs + n"
  obtain d ds where front: "?text = d # ds" "\<not> lx_space d"
    by (rule written_bound_list_start[OF valid False])
  have punctuation: "lx_scan (Suc (Suc ?fuel)) ('': '' @ ?text @ c # rest) a st =
    lx_scan ?fuel (?text @ c # rest) (ty_sym '':'' # a) st"
    unfolding front(1) using scan_generic_parameter_colon[OF front(2), of ?fuel "ds @ c # rest" a st]
    by (simp only: append_Cons append_Nil)
  have rhs: "lx_scan ?fuel (?text @ c # rest) (ty_sym '':'' # a) st =
    lx_scan n (c # rest) (rev (written_bound_list_tokens bs) @ ty_sym '':'' # a) st"
    by (rule scan_written_bound_list[OF valid ending])
  have fuel: "2 + written_bound_list_steps bs + n = Suc (Suc ?fuel)" by simp
  show ?thesis using trans[OF punctuation rhs]
    by (simp only: trait_bound_steps_def trait_bound_text_def trait_bound_tokens_def
        if_not_P[OF False] fuel append_Cons append_Nil rev.simps append_assoc)
qed

private lemma bound_tokens_before_header:
  assumes "list_all (written_bound_valid tab) bs"
  shows "list_all (Not \<circ> header_end) (written_bound_list_tokens bs)"
    "token_name ''where'' \<notin> set (written_bound_list_tokens bs)"
proof -
  have blocked: "\<not> ty_ident ''where''" by (simp add: ty_ident_def)
  have excludes: "token_name ''where'' \<notin> set (written_bound_tokens b)" if "written_bound_valid tab b" for b
    using that
  proof (cases b)
    case (WrittenTraitBound p)
    have path: "plain_path_valid tab p" using that unfolding WrittenTraitBound by simp
    show ?thesis
    proof (cases p)
      case (PlainRelative ns)
      have names: "written_path_names tab ns" using path unfolding PlainRelative by simp
      show ?thesis unfolding WrittenTraitBound PlainRelative written_bound_tokens.simps plain_type_tokens.simps
        by (rule written_path_excludes_kw[OF names blocked])
    next
      case (PlainAbsolute root ns)
      have names: "written_path_names tab ns" using path unfolding PlainAbsolute by simp
      show ?thesis using written_path_excludes_kw[OF names blocked]
        unfolding WrittenTraitBound PlainAbsolute by (simp add: token_name_def ty_sym_def)
    qed
  next
    case (WrittenAppliedBound p fs ts)
    have tree: "type_path_tree_valid tab (TypePathTree p fs)" using that unfolding WrittenAppliedBound by simp
    show ?thesis unfolding WrittenAppliedBound written_bound_tokens.simps
      by (rule complete_tree_excludes_kw[OF tree blocked]; simp)
  next
    case (WrittenLifetimeBound s l)
    then show ?thesis by (simp add: token_name_def)
  qed
  show "list_all (Not \<circ> header_end) (written_bound_list_tokens bs)"
    by (rule bound_list_tokens_are_header)
  show "token_name ''where'' \<notin> set (written_bound_list_tokens bs)"
    using assms unfolding written_bound_list_tokens_def
    by (induction bs; simp add: excludes[unfolded token_name_def] token_name_def ty_sym_def)
qed

lemma read_printed_trait_bounds:
  assumes valid: "list_all (written_bound_valid tab) bs"
    and budget: "2 * weight (trait_bound_tokens bs) \<le> n"
  shows "read_trait_bounds n tab (trait_bound_tokens bs @ where_clause_tokens ws @ Group Curly body # rest) =
     Some (map written_bound_ast bs,where_clause_tokens ws @ Group Curly body # rest)"
proof (cases "bs = []")
  case True
  then show ?thesis by (cases ws; simp add: read_trait_bounds_def trait_bound_tokens_def where_clause_tokens_def token_name_def ty_sym_def)
next
  case False
  let ?prefix = "written_bound_list_tokens bs"
  let ?boundary = "Group Curly body # rest"
  let ?tail = "where_clause_tokens ws @ ?boundary"
  have tokens: "trait_bound_tokens bs @ ?tail = ty_sym '':'' # ?prefix @ ?tail"
    using False by (simp add: trait_bound_tokens_def)
  have source: "list_all (Not \<circ> header_end) ?prefix" "token_name ''where'' \<notin> set ?prefix"
    by (rule bound_tokens_before_header[OF valid])+
  have split: "\<exists>before remaining. split_plain (token_name ''where'') (?prefix @ ?tail) = (before,remaining) \<and>
     takeWhile (Not \<circ> header_end) before = ?prefix \<and> dropWhile (Not \<circ> header_end) before @ remaining = ?tail"
  proof (cases ws)
    case Nil
    obtain pre after where suffix: "split_plain (token_name ''where'') ?boundary = (pre,after)" by (cases "split_plain (token_name ''where'') ?boundary")
    have append: "split_plain (token_name ''where'') (ts @ ?boundary) = (ts @ pre,after)"
      if absent: "token_name ''where'' \<notin> set ts" for ts
      using absent
    proof (induction ts)
      case Nil
      then show ?case using suffix by simp
    next
      case (Cons t ts)
      have "\<not> ty_same_atom (token_name ''where'') t" using Cons.prems by (cases t; simp add: token_name_def)
      with Cons show ?case by simp
    qed
    have split: "split_plain (token_name ''where'') (?prefix @ ?boundary) = (?prefix @ pre,after)"
      by (rule append[OF source(2)])
    have pre: "\<exists>xs. pre = Group Curly body # xs" using suffix by (cases "split_plain (token_name ''where'') rest"; auto simp: token_name_def)
    have join: "pre @ after = ?boundary" by (rule split_plain_reassembles[OF suffix, symmetric])
    show ?thesis using source(1) pre join unfolding Nil empty_printed_where_clause(1) append_Nil
      by (intro exI[of _ "?prefix @ pre"] exI[of _ after]; auto simp: split takeWhile_append dropWhile_append list_all_iff comp_def)
  next
    case (Cons w ws')
    have head: "?tail = token_name ''where'' # where_body_tokens ws @ ?boundary"
      using Cons by (simp add: where_clause_tokens_def)
    have split: "split_plain (token_name ''where'') (?prefix @ ?tail) = (?prefix,?tail)"
      unfolding head by (rule split_plain_before_separator[OF _ source(2)]; simp add: token_name_def)
    show ?thesis using source(1)
      by (intro exI[of _ ?prefix] exI[of _ ?tail]; auto simp: split list_all_iff comp_def)
  qed
  obtain before after where split: "split_plain (token_name ''where'') (?prefix @ ?tail) = (before,after)"
    and bounds: "takeWhile (Not \<circ> header_end) before = ?prefix"
    and stop: "dropWhile (Not \<circ> header_end) before @ after = ?tail"
    using split by blast
  have fuel: "2 * weight ?prefix \<le> n"
    using budget False by (simp add: trait_bound_tokens_def weight_nil_cons; arith)
  show ?thesis using read_written_bound_list[OF valid False fuel]
    unfolding append_assoc tokens read_trait_bounds_def
    by (simp add: ty_sym_def split bounds stop Let_def)
qed

lemma read_source_trait_bounds:
  assumes read: "read_trait_bounds n tab ts = Some (bs,rest)"
    and input: "list_all (source_token_valid tab) ts"
  shows "\<exists>forms. list_all (written_bound_valid tab) forms \<and> map written_bound_ast forms = bs \<and>
     list_all (source_token_valid tab) rest"
proof (cases "ty_starts (ty_sym '':'') ts")
  case False
  then show ?thesis using read input by (intro exI[of _ "[]"]; simp add: read_trait_bounds_def)
next
  case True
  obtain prefix suffix where split: "split_plain (token_name ''where'') (tl ts) = (prefix,suffix)"
    by (cases "split_plain (token_name ''where'') (tl ts)")
  let ?body = "takeWhile (Not \<circ> header_end) prefix"
  let ?rest = "dropWhile (Not \<circ> header_end) prefix @ suffix"
  have bounds: "read_bounds n tab ?body = Some bs" and rest: "rest = ?rest"
    using read True unfolding read_trait_bounds_def split by (auto simp: Let_def map_option_eq_Some)
  have source: "list_all (source_token_valid tab) (tl ts)" using input by (cases ts; simp)
  have tokens: "list_all (source_token_valid tab) prefix" "list_all (source_token_valid tab) suffix"
    using split_plain_source_tokens[OF split source] by simp_all
  have body: "list_all (source_token_valid tab) ?body" and rest: "list_all (source_token_valid tab) rest"
    using tokens unfolding rest by (auto simp: list_all_iff dest: set_takeWhileD set_dropWhileD)
  show ?thesis using read_source_written_bound_list[OF bounds body] rest by blast
qed


definition trait_path_header_tokens where
  "trait_path_header_tokens attrs v p gs = function_prefix_tokens attrs v @ token_name ''trait'' # plain_type_tokens p @ bare_generic_header_tokens gs"

definition trait_path_item_tokens where
  "trait_path_item_tokens attrs v p gs bs ws ms = trait_path_header_tokens attrs v p gs @ trait_bound_tokens bs @ where_clause_tokens ws @ [Group Curly (trait_body_tokens ms)]"

definition trait_path_header_text where
  "trait_path_header_text attrs v p gs = function_prefix_text attrs v @ ''trait '' @ plain_type_text p @ bare_generic_header_text gs"

definition trait_path_item_text where
  "trait_path_item_text attrs v p gs bs ws ms = trait_path_header_text attrs v p gs @ trait_bound_text bs @ where_clause_text ws @ '' '' @ braces (trait_body_text ms)"

definition trait_path_item_steps where
  "trait_path_item_steps attrs v p gs bs ws ms =
      function_prefix_steps attrs v + (3 + plain_type_steps p + bare_generic_header_steps gs + trait_bound_steps bs + where_clause_steps ws + trait_body_steps ms)"

lemma read_trait_path_item:
  assumes attrs: "list_all attribute_valid attrs" and attr_count: "length attrs \<le> Suc k"
    and path: "plain_path_valid tab p"
    and body_count: "length ms \<le> Suc k" and body_budget: "2 * weight (trait_body_tokens ms) \<le> Suc k"
    and methods: "list_all (trait_method_valid tab) ms"
    and generics: "list_all (bare_generic_valid tab) gs" and bounds: "list_all (written_bound_valid tab) bs"
    and predicates: "list_all (where_predicate_valid tab) ws"
    and where_fuel: "2 * weight (where_clause_tokens ws) \<le> Suc k"
    and generic_fuel: "2 * weight (bare_generic_header_tokens gs) \<le> Suc k"
    and bounds_fuel: "2 * weight (trait_bound_tokens bs) \<le> Suc k"
  shows "read_item (Suc (Suc k)) tab (trait_path_item_tokens attrs v p gs bs ws ms @ rest) =
     Some (ITrait attrs v (plain_type_ids p) (map bare_generic_ast gs) (map written_bound_ast bs) (map where_predicate_ast ws) (map trait_method_ast ms),rest)"
proof -
  let ?group = "Group Curly (trait_body_tokens ms)"
  let ?upper = "where_clause_tokens ws @ ?group # rest"
  let ?bound = "trait_bound_tokens bs @ ?upper"
  let ?suffix = "bare_generic_header_tokens gs @ ?bound"
  let ?header = "plain_type_tokens p @ ?suffix"
  let ?after = "visibility_tokens v @ Atom NameTok ''trait'' # ?header"
  have attributes: "read_attrs (Suc (Suc k)) (trait_path_item_tokens attrs v p gs bs ws ms @ rest) = Some (attrs,?after)"
    using read_attrs_before_keyword[OF attrs attr_count, of v "''trait''" ?header]
    by (simp only: trait_path_item_tokens_def trait_path_header_tokens_def function_prefix_tokens_def
        token_name_def append_assoc append_Cons append_Nil)
  have vis: "read_vis ?after = Some (v,Atom NameTok ''trait'' # ?header)"
    by (rule read_visibility; simp)
  have punct: "path_end (ty_sym sep # ts)" if "sep \<noteq> ''::''" for sep ts
  proof (cases ts)
    case Nil
    then show ?thesis by (simp add: ty_sym_def)
  next
    case (Cons first tail)
    have "path_end (ty_sym sep # first # tail)"
    proof (cases first)
      case (Atom kind word)
      then show ?thesis using that by (cases kind; simp add: ty_sym_def)
    next
      case Group
      then show ?thesis by (simp add: ty_sym_def)
    qed
    then show ?thesis unfolding Cons .
  qed
  have boundary: "path_end ?suffix"
    by (cases gs; cases bs; cases ws; simp add: where_clause_tokens_def bare_generic_header_tokens_def Let_def
        trait_bound_tokens_def punct token_name_def)
  have path: "read_path tab ?header = Some (plain_type_ids p,?suffix)"
    by (rule read_printed_item_path[OF path boundary])
  have gen: "read_generics (Suc k) tab ?suffix = Some (map bare_generic_ast gs,?bound)"
    by (rule read_bare_generic_header[OF generics generic_fuel]; cases bs; cases ws; simp add: trait_bound_tokens_def where_clause_tokens_def token_name_def ty_sym_def)
  have predicates: "read_where (Suc k) tab ?upper = Some (map where_predicate_ast ws,?group # rest)"
    by (rule read_where_clause[OF predicates where_fuel]; simp add: where_clause_boundary_def)
  have super_traits: "read_trait_bounds (Suc k) tab ?bound = Some (map written_bound_ast bs,?upper)"
    by (rule read_printed_trait_bounds[OF bounds bounds_fuel])
  have body: "read_many (Suc k) (read_trait_method (Suc k) tab) (trait_body_tokens ms) = Some (map trait_method_ast ms)"
    using read_trait_methods[OF methods body_count body_budget[unfolded trait_body_tokens_def]]
    unfolding trait_body_tokens_def .
  show ?thesis
    apply (subst read_item.simps(2))
    apply (fold read_trait_bounds_def)
    by (simp add: attributes vis path body gen predicates super_traits
        token_name_def take_block_def Let_def del: read_item.simps read_many.simps read_path.simps)
qed

lemma print_trait_path_item:
  assumes path: "plain_path_valid tab p" and methods: "list_all (trait_method_valid tab) ms"
    and generics: "list_all (bare_generic_valid tab) gs" and bounds: "list_all (written_bound_valid tab) bs"
    and predicates: "list_all (where_predicate_valid tab) ws"
  shows "item_text tab (ITrait attrs v (plain_type_ids p) (map bare_generic_ast gs) (map written_bound_ast bs) (map where_predicate_ast ws) (map trait_method_ast ms)) =
      trait_path_item_text attrs v p gs bs ws ms"
proof -
  have contents: "map (\<lambda>s. signature_text tab s @ '';'') (map trait_method_ast ms) = map trait_method_text ms"
    unfolding map_map
  proof (rule map_cong[OF refl])
    fix x assume x: "x \<in> set ms"
    have pre: "trait_method_valid tab x" using methods x unfolding list_all_iff by blast
    have ready: "symbol tab (method_name x) = Some (method_id x)"
      "list_all (parameter_valid tab) (method_params x)" "return_form_valid tab (method_return x)"
      "list_all (bare_generic_valid tab) (method_generics x)" "list_all (where_predicate_valid tab) (method_predicates x)"
      using pre by (simp_all add: trait_method_valid_def item_name_valid_def)
    show "((\<lambda>s. signature_text tab s @ '';'') \<circ> trait_method_ast) x = trait_method_text x"
      unfolding comp_def trait_method_ast_def trait_method_text_def by (rule print_plain_trait_method[OF ready])
  qed
  show ?thesis by (simp only: item_text.simps contents print_bare_generic_header[OF generics] print_where_clause[OF predicates] print_trait_bounds[OF bounds, unfolded append_Cons append_Nil] print_item_path[OF path]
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
    and generics: "list_all (bare_generic_valid tab) gs" and bounds: "list_all (written_bound_valid tab) bs"
    and predicates: "list_all (where_predicate_valid tab) ws"
  shows "lx_scan (trait_path_item_steps attrs v p gs bs ws ms + n) (trait_path_item_text attrs v p gs bs ws ms @ rest) a st =
      lx_scan n rest (rev (trait_path_item_tokens attrs v p gs bs ws ms) @ a) st"
proof -
  let ?head = "rev (function_prefix_tokens attrs v) @ a"
  let ?keyword = "token_name ''trait''"
  let ?path_text = "plain_type_text p"
  let ?path_acc = "rev (plain_type_tokens p) @ ?keyword # ?head"
  let ?brace_text = "braces (trait_body_text ms)"
  let ?brace_fuel = "trait_body_steps ms + n"
  let ?suffix = "CHR '' '' # ?brace_text @ rest"
  let ?clause = "where_clause_text ws @ ?suffix"
  let ?bounds = "trait_bound_text bs @ ?clause"
  let ?generics = "bare_generic_header_text gs @ ?bounds"
  let ?w = "where_clause_steps ws + Suc ?brace_fuel"
  let ?b = "trait_bound_steps bs + ?w"
  let ?g = "bare_generic_header_steps gs + ?b"
  let ?path_fuel = "plain_type_steps p + ?g"
  let ?gen_acc = "rev (bare_generic_header_tokens gs) @ ?path_acc"
  let ?bound_acc = "rev (trait_bound_tokens bs) @ ?gen_acc"
  let ?clause_acc = "rev (where_clause_tokens ws) @ ?bound_acc"
  let ?end = "?path_text @ ?generics"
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
  obtain after where clause: "?clause = CHR '' '' # after" by (cases ws; auto simp: where_clause_text_def)
  obtain b bs' where bound: "?bounds = b # bs'"
    and b: "type_prefix_separator b" "b \<noteq> CHR ''>''"
    unfolding clause by (cases bs; auto simp: trait_bound_text_def type_prefix_separator_def)
  obtain h hs where gen: "?generics = h # hs" and edge: "type_prefix_separator h"
    unfolding bound using b(1) by (cases gs; auto simp: bare_generic_header_text_def angles_def enclosure_def type_prefix_separator_def)
  have p: "type_prefix_lexes (type_path_prefix p)" by (rule type_path_prefix_lexes[OF path])
  have name: "lx_scan ?path_fuel ?end (?keyword # ?head) st =
      lx_scan ?g ?generics ?path_acc st"
    unfolding gen using p[unfolded type_prefix_lexes_def type_path_prefix_def printed_type_prefix.select_convs,
        rule_format, OF edge, of ?g hs "?keyword # ?head" st] .
  have sep: "type_prefix_separator (CHR '' '')" "CHR '' '' \<noteq> CHR ''>''"
    by (simp_all add: type_prefix_separator_def)
  have gps: "lx_scan ?g ?generics ?path_acc st = lx_scan ?b ?bounds ?gen_acc st"
    unfolding bound by (rule scan_bare_generic_header[OF generics b])
  have super_traits: "lx_scan ?b ?bounds ?gen_acc st = lx_scan ?w ?clause ?bound_acc st"
    unfolding clause by (rule scan_trait_bounds[OF bounds sep])
  have bounds: "lx_scan ?w ?clause ?bound_acc st = lx_scan (Suc ?brace_fuel) ?suffix ?clause_acc st"
    by (rule scan_where_clause[OF predicates sep])
  obtain text_tail where brace: "?brace_text = CHR ''{'' # text_tail"
    by (cases "trait_body_text ms = []"; auto simp: braces_def)
  have gap: "lx_scan (Suc ?brace_fuel) ?suffix ?clause_acc st =
      lx_scan ?brace_fuel (?brace_text @ rest) ?clause_acc st"
    unfolding brace by (simp only: append_Cons scan_space[OF start(2)])
  have block: "lx_scan ?brace_fuel (?brace_text @ rest) ?clause_acc st =
       lx_scan n rest (Group Curly (trait_body_tokens ms) # ?clause_acc) st"
    by (rule scan_trait_body[OF methods])
  have fuel: "trait_path_item_steps attrs v p gs bs ws ms + n = function_prefix_steps attrs v + Suc (Suc ?path_fuel)"
    unfolding trait_path_item_steps_def by arith
  show ?thesis using trans[OF prefix trans[OF kw trans[OF space trans[OF name trans[OF gps trans[OF super_traits trans[OF bounds trans[OF gap block]]]]]]]]
    by (simp only: fuel trait_path_item_text_def trait_path_header_text_def trait_path_item_tokens_def
          trait_path_header_tokens_def append_assoc append_Cons append_Nil rev_append rev.simps)
qed

private lemma trait_method_fuel:
  assumes valid: "trait_method_valid tab m"
  shows "trait_method_steps m \<le> length (trait_method_text m)"
proof -
  obtain s i gs ps r ws where form: "m = \<lparr>method_name = s, method_id = i, method_generics = gs, method_params = ps, method_return = r, method_predicates = ws\<rparr>"
    by (cases m; auto)
  have name: "printed_identifier s" and params: "list_all (parameter_valid tab) ps" and ret: "return_form_valid tab r"
      and gs: "list_all (bare_generic_valid tab) gs" and ws: "list_all (where_predicate_valid tab) ws"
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
  show ?thesis using bound parameter_list_steps_bound[OF params] bare_generic_header_width[OF gs] where_clause_width[OF ws]
    unfolding form trait_method_steps_def trait_method_text_def
    by (simp add: plain_trait_method_steps_def plain_trait_method_text_def parens_def enclosure_def; arith)
qed

lemma trait_path_item_fuel:
  assumes attrs: "list_all attribute_valid attrs" and path: "plain_path_valid tab p"
    and methods: "list_all (trait_method_valid tab) ms"
    and generics: "list_all (bare_generic_valid tab) gs" and bounds: "list_all (written_bound_valid tab) bs"
    and predicates: "list_all (where_predicate_valid tab) ws"
  shows "trait_path_item_steps attrs v p gs bs ws ms \<le> length (trait_path_item_text attrs v p gs bs ws ms)"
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
  show ?thesis using body printed_item_path_steps[OF path] function_prefix_fuel[OF attrs, of v] bare_generic_header_width[OF generics] where_clause_width[OF predicates] trait_bound_width[OF bounds]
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
    FunctionForm "attr list" vis string sym_id "bare_generic_form list" "(signature_binder \<times> compound_type_form) list"
      "compound_type_form option" "where_predicate_form list" printed_block_form
  | ConstantForm "attr list" vis string sym_id compound_type_form printed_argument
  | AliasForm "attr list" vis string sym_id "bare_generic_form list" "where_predicate_form list" compound_type_form
  | UseForm "attr list" vis use_form
  | StructForm "attr list" vis string sym_id "bare_generic_form list" "where_predicate_form list" fields_form
  | EnumForm "attr list" vis string sym_id "bare_generic_form list" "where_predicate_form list" "(string \<times> sym_id \<times> fields_form) list"
  | TraitForm "attr list" vis plain_type_path "bare_generic_form list" "written_bound_form list" "where_predicate_form list" "printed_trait_method list"

fun form_attrs where
  "form_attrs (FunctionForm attrs v s i gs ps r ws form_body) = attrs"
| "form_attrs (ConstantForm attrs v s i t e) = attrs"
| "form_attrs (AliasForm attrs v s i gs ws t) = attrs"
| "form_attrs (UseForm attrs v t) = attrs"
| "form_attrs (StructForm attrs v s i gs ws f) = attrs"
| "form_attrs (EnumForm attrs v s i gs ws fs) = attrs"
| "form_attrs (TraitForm attrs v p gs bs ws ms) = attrs"

fun item_form_valid where
  "item_form_valid tab (FunctionForm attrs v s i gs ps r ws form_body) =
    (list_all attribute_valid attrs \<and> item_name_valid tab s i \<and> return_form_valid tab r
     \<and> printed_block_valid tab form_body \<and> list_all (parameter_valid tab) ps \<and> list_all (bare_generic_valid tab) gs
     \<and> list_all (where_predicate_valid tab) ws)"
| "item_form_valid tab (ConstantForm attrs v s i t e) =
    (list_all attribute_valid attrs \<and> list_all is_item_attr attrs \<and> item_name_valid tab s i
     \<and> compound_type_valid tab t \<and> printed_argument_valid tab e)"
| "item_form_valid tab (AliasForm attrs v s i gs ws t) =
    (list_all attribute_valid attrs \<and> list_all is_item_attr attrs \<and> item_name_valid tab s i
      \<and> list_all (bare_generic_valid tab) gs \<and> list_all (where_predicate_valid tab) ws \<and> compound_type_valid tab t)"
| "item_form_valid tab (UseForm attrs v t) = (list_all attribute_valid attrs \<and> list_all is_item_attr attrs \<and> use_valid tab t)"
| "item_form_valid tab (StructForm attrs v s i gs ws f) =
    (list_all attribute_valid attrs \<and> item_name_valid tab s i \<and> list_all (bare_generic_valid tab) gs \<and> list_all (where_predicate_valid tab) ws \<and> fields_form_valid tab f)"
| "item_form_valid tab (EnumForm attrs v s i gs ws fs) =
    (list_all attribute_valid attrs \<and> item_name_valid tab s i \<and> list_all (bare_generic_valid tab) gs \<and> list_all (where_predicate_valid tab) ws \<and> list_all (variant_form_valid tab) fs)"
| "item_form_valid tab (TraitForm attrs v p gs bs ws ms) =
    (list_all attribute_valid attrs \<and> plain_path_valid tab p \<and> list_all (trait_method_valid tab) ms
     \<and> list_all (bare_generic_valid tab) gs \<and> list_all (written_bound_valid tab) bs \<and> list_all (where_predicate_valid tab) ws)"

fun item_form_ast where
  "item_form_ast (FunctionForm attrs v s i gs ps r ws form_body) =
     IFn (FnDecl attrs v (FnSig i (map bare_generic_ast gs) (map parameter_ast ps) (map_option compound_type_ast r) (map where_predicate_ast ws)) (printed_block_ast form_body))"
| "item_form_ast (ConstantForm attrs v s i t e) = attributed_item attrs (IConst v i (compound_type_ast t) (argument_ast e))"
| "item_form_ast (AliasForm attrs v s i gs ws t) = attributed_item attrs (IAlias v i (map bare_generic_ast gs) (map where_predicate_ast ws) (compound_type_ast t))"
| "item_form_ast (UseForm attrs v t) = attributed_item attrs (IUse v (use_form_ast t))"
| "item_form_ast (StructForm attrs v s i gs ws f) = IStruct attrs v i (map bare_generic_ast gs) (map where_predicate_ast ws) (fields_form_ast f)"
| "item_form_ast (EnumForm attrs v s i gs ws fs) = IEnum attrs v i (map bare_generic_ast gs) (map where_predicate_ast ws) (map variant_form_ast fs)"
| "item_form_ast (TraitForm attrs v p gs bs ws ms) = ITrait attrs v (plain_type_ids p) (map bare_generic_ast gs) (map written_bound_ast bs) (map where_predicate_ast ws) (map trait_method_ast ms)"

fun item_form_text where
  "item_form_text (FunctionForm attrs v s i gs ps r ws form_body) = generic_qualified_printed_function_text attrs v s gs ps r ws form_body"
| "item_form_text (ConstantForm attrs v s i t e) = constant_item_text attrs v s t e"
| "item_form_text (AliasForm attrs v s i gs ws t) = plain_alias_text attrs v s gs ws (compound_type_text t)"
| "item_form_text (UseForm attrs v t) = use_item_text attrs v t"
| "item_form_text (StructForm attrs v s i gs ws f) = plain_struct_text attrs v s gs ws f"
| "item_form_text (EnumForm attrs v s i gs ws fs) = plain_enum_text attrs v s gs ws fs"
| "item_form_text (TraitForm attrs v p gs bs ws ms) = trait_path_item_text attrs v p gs bs ws ms"

fun item_form_tokens where
  "item_form_tokens (FunctionForm attrs v s i gs ps r ws form_body) = generic_qualified_printed_function_tokens attrs v s gs ps r ws form_body"
| "item_form_tokens (ConstantForm attrs v s i t e) = constant_item_tokens attrs v s t (argument_tokens e)"
| "item_form_tokens (AliasForm attrs v s i gs ws t) = plain_alias_tokens attrs v s gs ws (compound_type_tokens t)"
| "item_form_tokens (UseForm attrs v t) = use_item_tokens attrs v t"
| "item_form_tokens (StructForm attrs v s i gs ws f) = plain_struct_tokens attrs v s gs ws f"
| "item_form_tokens (EnumForm attrs v s i gs ws fs) = plain_enum_tokens attrs v s gs ws fs"
| "item_form_tokens (TraitForm attrs v p gs bs ws ms) = trait_path_item_tokens attrs v p gs bs ws ms"

fun item_form_steps where
  "item_form_steps (FunctionForm attrs v s i gs ps r ws form_body) = generic_qualified_printed_function_steps attrs v gs ps r ws form_body"
| "item_form_steps (ConstantForm attrs v s i t e) = constant_item_steps attrs v t e"
| "item_form_steps (AliasForm attrs v s i gs ws t) = function_prefix_steps attrs v + (7 + bare_generic_header_steps gs + where_clause_steps ws + compound_type_steps t)"
| "item_form_steps (UseForm attrs v t) = use_item_steps attrs v t"
| "item_form_steps (StructForm attrs v s i gs ws f) = plain_struct_steps attrs v gs ws f"
| "item_form_steps (EnumForm attrs v s i gs ws fs) = plain_enum_steps attrs v gs ws fs"
| "item_form_steps (TraitForm attrs v p gs bs ws ms) = trait_path_item_steps attrs v p gs bs ws ms"

lemma read_item_form:
  assumes valid: "item_form_valid tab form" and enough: "length (form_attrs form) \<le> Suc k"
        "2 * weight (item_form_tokens form) \<le> Suc k"
  shows "read_item (Suc (Suc k)) tab (item_form_tokens form @ rest) = Some (item_form_ast form, rest)"
proof (cases form)
  case (FunctionForm attrs v s i gs ps r ws form_body)
  then have attrs: "list_all attribute_valid attrs" and fuel: "length attrs \<le> Suc k"
    and lookup: "symbol tab s = Some i" and name: "decl_name s" and r: "return_form_valid tab r"
    and body: "printed_block_valid tab form_body" and params: "list_all (parameter_valid tab) ps"
    and gs: "list_all (bare_generic_valid tab) gs" and ws: "list_all (where_predicate_valid tab) ws"
    using valid enough by (simp_all add: item_name_valid_def)
  have ret_fuel: "2 * weight (return_form_tokens r) \<le> Suc k"
    using enough(2) unfolding FunctionForm
    by (simp add: generic_qualified_printed_function_tokens_def generic_printed_body_function_tokens_def weight_append; arith)
  have params_fuel: "2 * weight (function_parameter_tokens ps) \<le> Suc k"
    using enough(2) unfolding FunctionForm item_form_tokens.simps
    by (simp only: generic_qualified_printed_function_tokens_def generic_printed_body_function_tokens_def weight_append weight_nil_cons group_token_count; arith)
  have where_fuel: "2 * weight (where_clause_tokens ws) \<le> Suc k"
    and generic_fuel: "2 * weight (bare_generic_header_tokens gs) \<le> Suc k"
    using enough(2) unfolding FunctionForm item_form_tokens.simps
    by (simp only: generic_qualified_printed_function_tokens_def generic_printed_body_function_tokens_def weight_append; arith)+
  show ?thesis using read_generic_qualified_printed_function[OF attrs fuel lookup name r body params gs ws where_fuel ret_fuel params_fuel generic_fuel, of v rest]
    by (simp only: FunctionForm item_form_tokens.simps item_form_ast.simps)
next
  case (ConstantForm attrs v s i t e)
  then have attrs: "list_all attribute_valid attrs" "list_all is_item_attr attrs"
    and fuel: "length attrs \<le> Suc k" and lookup: "symbol tab s = Some i" and name: "decl_name s"
    and t: "compound_type_valid tab t" and e: "printed_argument_valid tab e"
    using valid enough by (simp_all add: item_name_valid_def)
  let ?rest = "ty_sym '';'' # rest"
  let ?ts = "argument_tokens e @ ?rest"
  have size: "4 * weight (argument_tokens e) + 2 \<le> expression_fuel ?ts"
    unfolding expression_fuel_def ty_fuel_def weight_def[symmetric]
    using weight_append[of "argument_tokens e" ?rest] by (simp add: ty_sym_def add.assoc)
  have boundary: "operator_boundary 0 ?rest" by (simp add: ty_sym_def)
  have operand: "parses_operand tab 0 (argument_tokens e) (argument_ast e)"
    using e unfolding printed_argument_valid_def by blast
  have parsed: "read_expr (expression_fuel ?ts) tab True 0 ?ts = Some (argument_ast e, ?rest)"
    by (rule operand[unfolded parses_operand_def, rule_format, OF size boundary])
  have type_fuel: "2 * weight (compound_type_tokens t) \<le> Suc k"
    using enough(2) unfolding ConstantForm item_form_tokens.simps constant_item_tokens_def by (simp; arith)
  show ?thesis using read_constant_item[OF attrs fuel lookup name t type_fuel parsed, of v]
    by (simp only: ConstantForm item_form_tokens.simps item_form_ast.simps)
next
  case (AliasForm attrs v s i gs ws t)
  then have attrs: "list_all attribute_valid attrs" "list_all is_item_attr attrs"
    and fuel: "length attrs \<le> Suc k" and name: "symbol tab s = Some i" "decl_name s"
    and ty: "compound_type_valid tab t" and gs: "list_all (bare_generic_valid tab) gs"
    and ws: "list_all (where_predicate_valid tab) ws"
    using valid enough by (simp_all add: item_name_valid_def)
  have bound: "2 * weight (compound_type_tokens t) \<le> Suc k"
    using enough(2) unfolding AliasForm item_form_tokens.simps plain_alias_tokens_def
    by (simp add: add.assoc; arith)
  have clauses: "2 * weight (where_clause_tokens ws) \<le> Suc k"
    and generic_fuel: "2 * weight (bare_generic_header_tokens gs) \<le> Suc k"
    using enough(2) unfolding AliasForm item_form_tokens.simps plain_alias_tokens_def
    by (simp add: add.assoc; arith)+
  show ?thesis unfolding AliasForm item_form_tokens.simps item_form_ast.simps
    by (rule read_plain_alias[OF attrs fuel name gs ws clauses read_compound_type_before_semicolon[OF ty bound] generic_fuel])
next
  case (UseForm attrs v t)
  have attrs: "list_all attribute_valid attrs" "list_all is_item_attr attrs"
    and good: "use_valid tab t" using valid unfolding UseForm by simp_all
  have enough_attrs: "length attrs \<le> Suc k" using enough(1) unfolding UseForm by simp
  have enough_tree: "weight (use_form_tokens t) \<le> Suc k"
    using enough(2) unfolding UseForm item_form_tokens.simps use_item_tokens_def
    by (simp add: add.assoc; arith)
  show ?thesis unfolding UseForm item_form_tokens.simps item_form_ast.simps
    by (rule read_use_item[OF attrs enough_attrs enough_tree good])
next
  case (StructForm attrs v s i gs ws f)
  then have attrs: "list_all attribute_valid attrs" and fuel: "length attrs \<le> Suc k"
    and name: "symbol tab s = Some i" "decl_name s" and fields: "fields_form_valid tab f" and gs: "list_all (bare_generic_valid tab) gs" and ws: "list_all (where_predicate_valid tab) ws"
    using valid enough by (simp_all add: item_name_valid_def)
  have budget: "2 * weight (fields_form_tokens f) \<le> Suc k" "2 * weight (where_clause_tokens ws) \<le> Suc k"
    and generic_fuel: "2 * weight (bare_generic_header_tokens gs) \<le> Suc k"
    using enough(2) unfolding StructForm item_form_tokens.simps plain_struct_tokens_def by (simp only: weight_append struct_tail_weight; arith)+
  show ?thesis unfolding StructForm item_form_tokens.simps item_form_ast.simps
    by (rule read_plain_struct_item[OF attrs fuel name fields gs ws budget generic_fuel])
next
  case (EnumForm attrs v s i gs ws fs)
  then have attrs: "list_all attribute_valid attrs" and fuel: "length attrs \<le> Suc k"
    and name: "symbol tab s = Some i" "decl_name s" and variants: "list_all (variant_form_valid tab) fs"
    and gs: "list_all (bare_generic_valid tab) gs" and ws: "list_all (where_predicate_valid tab) ws"
    using valid enough by (simp_all add: item_name_valid_def)
  have budget: "2 * weight (plain_enum_body fs) \<le> Suc k"
    using enough(2) unfolding EnumForm item_form_tokens.simps plain_enum_tokens_def
    by (simp only: append_assoc weight_append weight_nil_cons group_token_count; arith)
  have predicate_budget: "2 * weight (where_clause_tokens ws) \<le> Suc k"
    and generic_fuel: "2 * weight (bare_generic_header_tokens gs) \<le> Suc k"
    using enough(2) unfolding EnumForm item_form_tokens.simps plain_enum_tokens_def
    by (simp only: weight_append; arith)+
  show ?thesis unfolding EnumForm item_form_tokens.simps item_form_ast.simps
    by (rule read_plain_enum_item[OF attrs fuel name variants gs ws predicate_budget budget generic_fuel])
next
  case (TraitForm attrs v p gs bs ws ms)
  then have attrs: "list_all attribute_valid attrs" and count: "length attrs \<le> Suc k"
    and path: "plain_path_valid tab p" and methods: "list_all (trait_method_valid tab) ms"
    "list_all (bare_generic_valid tab) gs" "list_all (written_bound_valid tab) bs" "list_all (where_predicate_valid tab) ws"
    using valid enough by simp_all
  have budget: "2 * weight (trait_body_tokens ms) \<le> Suc k"
    using enough(2) unfolding TraitForm item_form_tokens.simps trait_path_item_tokens_def
    by (simp only: weight_append weight_nil_cons group_token_count; arith)
  have bodies: "length ms \<le> Suc k" using method_count_within_weight[of ms] budget by arith
  have predicate_budget: "2 * weight (where_clause_tokens ws) \<le> Suc k"
    and generic_fuel: "2 * weight (bare_generic_header_tokens gs) \<le> Suc k"
    and bounds_fuel: "2 * weight (trait_bound_tokens bs) \<le> Suc k"
    using enough(2) unfolding TraitForm item_form_tokens.simps trait_path_item_tokens_def trait_path_header_tokens_def
    by (simp only: weight_append weight_nil_cons; arith)+
  show ?thesis unfolding TraitForm item_form_tokens.simps item_form_ast.simps
    by (rule read_trait_path_item[OF attrs count path bodies budget methods(1-4) predicate_budget generic_fuel bounds_fuel])
qed

lemma scan_item_form:
  assumes valid: "item_form_valid tab form"
  shows "lx_scan (item_form_steps form + n) (item_form_text form @ rest) a st =
    lx_scan n rest (rev (item_form_tokens form) @ a) st"
proof (cases form)
  case (FunctionForm attrs v s i gs ps r ws form_body)
  then have attrs: "list_all attribute_valid attrs" and name: "printed_identifier s" and r: "return_form_valid tab r"
    and body: "printed_block_valid tab form_body" and params: "list_all (parameter_valid tab) ps"
    and gs: "list_all (bare_generic_valid tab) gs" and ws: "list_all (where_predicate_valid tab) ws"
    using valid by (simp_all add: item_name_valid_def)
  show ?thesis unfolding FunctionForm item_form_steps.simps item_form_text.simps item_form_tokens.simps
    by (rule scan_generic_qualified_printed_function[OF attrs name r body params gs ws])
next
  case (ConstantForm attrs v s i t e)
  then have attrs: "list_all attribute_valid attrs" and name: "printed_identifier s"
    and t: "compound_type_valid tab t" and e: "printed_argument_valid tab e"
    using valid by (simp_all add: item_name_valid_def)
  show ?thesis unfolding ConstantForm item_form_steps.simps item_form_text.simps item_form_tokens.simps
    by (rule scan_constant_item[OF attrs name t e])
next
  case (AliasForm attrs v s i gs ws t)
  then have attrs: "list_all attribute_valid attrs" and name: "printed_identifier s"
    and ty: "compound_type_valid tab t" and gs: "list_all (bare_generic_valid tab) gs"
    and ws: "list_all (where_predicate_valid tab) ws" using valid by (simp_all add: item_name_valid_def)
  have scan_type: "\<And>k us acc stack.
      lx_scan (compound_type_steps t + k) (compound_type_text t @ CHR '';'' # us) acc stack =
      lx_scan k (CHR '';'' # us) (rev (compound_type_tokens t) @ acc) stack"
    by (rule scans[OF compound_type_lexes[OF ty]]; simp)
  show ?thesis unfolding AliasForm item_form_steps.simps item_form_text.simps item_form_tokens.simps
    by (rule scan_plain_alias[OF attrs name gs ws compound_type_start[OF ty] scan_type])
next
  case (UseForm attrs v t)
  then have "list_all attribute_valid attrs" "use_valid tab t" using valid by simp_all
  then show ?thesis unfolding UseForm item_form_steps.simps item_form_text.simps item_form_tokens.simps
    by (rule scan_use_item)
next
  case (StructForm attrs v s i gs ws f)
  then have "list_all attribute_valid attrs" "printed_identifier s" "fields_form_valid tab f" "list_all (bare_generic_valid tab) gs" "list_all (where_predicate_valid tab) ws"
    using valid by (simp_all add: item_name_valid_def)
  then show ?thesis unfolding StructForm item_form_steps.simps item_form_text.simps item_form_tokens.simps
    by (rule scan_plain_struct)
next
  case (EnumForm attrs v s i gs ws fs)
  then have "list_all attribute_valid attrs" "printed_identifier s" "list_all (variant_form_valid tab) fs" "list_all (bare_generic_valid tab) gs" "list_all (where_predicate_valid tab) ws"
    using valid by (simp_all add: item_name_valid_def)
  then show ?thesis unfolding EnumForm item_form_steps.simps item_form_text.simps item_form_tokens.simps
    by (rule scan_plain_enum)
next
  case (TraitForm attrs v p gs bs ws ms)
  then have "list_all attribute_valid attrs" "plain_path_valid tab p" "list_all (trait_method_valid tab) ms"
    "list_all (bare_generic_valid tab) gs" "list_all (written_bound_valid tab) bs" "list_all (where_predicate_valid tab) ws"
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
  case (FunctionForm attrs v s i gs ps r ws form_body)
  have c: "\<not> lx_space (CHR ''f'')" "CHR ''f'' \<noteq> CHR 0xEF" by (simp_all add: lx_space_def)
  show ?thesis
    unfolding FunctionForm item_form_text.simps generic_qualified_printed_function_text_def generic_printed_body_function_text_def
    using prefix_start[OF c, of attrs v "''n '' @ s @ bare_generic_header_text gs @ parens (comma_join (map parameter_text ps))
      @ return_form_text r @ where_clause_text ws @ '' '' @ braces (printed_block_content form_body)"]
    by (simp only: append_Cons append_assoc)
next
  case (ConstantForm attrs v s i t e)
  have c: "\<not> lx_space (CHR ''c'')" "CHR ''c'' \<noteq> CHR 0xEF" by (simp_all add: lx_space_def)
  show ?thesis
    unfolding ConstantForm item_form_text.simps constant_item_text_def
    using prefix_start[OF c, of attrs v "''onst '' @ s @ '': '' @ compound_type_text t
       @ '' = '' @ argument_text e @ '';''"]
    by (simp only: append_Cons append_assoc)
next
  case (AliasForm attrs v s i gs ws t)
  have c: "\<not> lx_space (CHR ''t'')" "CHR ''t'' \<noteq> CHR 0xEF" by (simp_all add: lx_space_def)
  show ?thesis unfolding AliasForm item_form_text.simps plain_alias_text_def named_item_text_def
    using prefix_start[OF c, of attrs v "''ype '' @ s @ bare_generic_header_text gs @ where_clause_text ws @ '' = '' @ compound_type_text t @ '';''"]
    by (simp only: append_Cons append_assoc append_Nil)
next
  case (UseForm attrs v t)
  have c: "\<not> lx_space (CHR ''u'')" "CHR ''u'' \<noteq> CHR 0xEF" by (simp_all add: lx_space_def)
  show ?thesis unfolding UseForm item_form_text.simps use_item_text_def
    using prefix_start[OF c, of attrs v "''se '' @ use_form_text t @ '';''"]
    by (simp only: append_Cons append_assoc append_Nil)
next
  case (StructForm attrs v s i gs ws f)
  have ch: "\<not> lx_space (CHR ''s'')" "CHR ''s'' \<noteq> CHR 0xEF" by (simp_all add: lx_space_def)
  show ?thesis unfolding StructForm item_form_text.simps plain_struct_text_def named_item_text_def
    using prefix_start[OF ch, of attrs v "''truct '' @ s @ bare_generic_header_text gs @ struct_tail_text ws f"]
    by (simp only: append_Cons append_assoc append_Nil)
next
  case (EnumForm attrs v s i gs ws fs)
  have ch: "\<not> lx_space (CHR ''e'')" "CHR ''e'' \<noteq> CHR 0xEF" by (simp_all add: lx_space_def)
  show ?thesis unfolding EnumForm item_form_text.simps plain_enum_text_def named_item_text_def
    using prefix_start[OF ch, of attrs v "''num '' @ s @ bare_generic_header_text gs @ where_clause_text ws @ '' '' @ braces (comma_join (map variant_form_text fs))"]
    by (simp only: append_Cons append_assoc append_Nil)
next
  case (TraitForm attrs v p gs bs ws ms)
  have ch: "\<not> lx_space (CHR ''t'')" "CHR ''t'' \<noteq> CHR 0xEF" by (simp_all add: lx_space_def)
  show ?thesis unfolding TraitForm item_form_text.simps trait_path_item_text_def trait_path_header_text_def
    using prefix_start[OF ch, of attrs v "''rait '' @ plain_type_text p @ bare_generic_header_text gs @ trait_bound_text bs @ where_clause_text ws @ '' '' @ braces (trait_body_text ms)"]
    by (simp only: append_Cons append_assoc append_Nil)
qed

lemma item_form_nonempty_tokens: "item_form_tokens form \<noteq> []"
  by (cases form; simp add: generic_qualified_printed_function_tokens_def generic_printed_body_function_tokens_def constant_item_tokens_def plain_alias_tokens_def plain_struct_tokens_def plain_enum_tokens_def named_item_tokens_def use_item_tokens_def
      trait_path_item_tokens_def trait_path_header_tokens_def)

lemma item_form_attribute_count:
  "length (form_attrs form) \<le> length (item_form_tokens form)"
proof -
  have count: "length (outer_attribute_tokens attrs) = 2 * length attrs" for attrs
    by (induction attrs) (simp_all add: outer_attribute_tokens_def)
  show ?thesis by (cases form; simp add: generic_qualified_printed_function_tokens_def constant_item_tokens_def plain_alias_tokens_def plain_struct_tokens_def plain_enum_tokens_def named_item_tokens_def use_item_tokens_def
      trait_path_item_tokens_def trait_path_header_tokens_def
      function_prefix_tokens_def count)
qed

lemma print_item_form:
  assumes valid: "item_form_valid tab form"
  shows "item_text tab (item_form_ast form) = item_form_text form"
proof (cases form)
  case (FunctionForm attrs v s i gs ps r ws form_body)
  then have name: "symbol tab s = Some i" and ret: "return_form_valid tab r"
    and block: "printed_block_valid tab form_body" and params: "list_all (parameter_valid tab) ps"
    and gs: "list_all (bare_generic_valid tab) gs" and ws: "list_all (where_predicate_valid tab) ws"
    using valid by (simp_all add: item_name_valid_def)
  have ret_text: "optional_text '' -> '' (type_text tab) (map_option compound_type_ast r) = return_form_text r"
    using ret unfolding return_form_text_def return_form_valid_def
    by (cases r; auto simp: optional_text_def print_compound_type)
  have unprefixed: "function_text tab (FnDecl [] Priv (FnSig i (map bare_generic_ast gs) (map parameter_ast ps) (map_option compound_type_ast r) (map where_predicate_ast ws)) (printed_block_ast form_body)) =
      generic_printed_body_function_text s gs ps r ws form_body"
    apply (simp only: function_text.simps signature_text.simps)
    apply (subst parameter_list_text_agrees[OF params])
    apply (subst ret_text)
    by (simp add: print_where_clause[OF ws] printed_name[OF name] print_printed_block[OF block]
        print_bare_generic_header[OF gs, unfolded map_map] generic_printed_body_function_text_def)
  show ?thesis
    unfolding FunctionForm item_form_ast.simps item_form_text.simps item_text.simps
    by (simp only: function_text_with_prefix[of tab attrs v] unprefixed generic_qualified_printed_function_text_def)
next
  case (ConstantForm attrs v s i t e)
  then have name: "symbol tab s = Some i" and t: "compound_type_valid tab t" and e: "printed_argument_valid tab e"
    using valid by (simp_all add: item_name_valid_def)
  have rendered: "expression_text tab 0 (argument_ast e) = argument_text e"
    using e unfolding printed_argument_valid_def by blast
  show ?thesis using print_compound_type[OF t]
    by (simp add: ConstantForm constant_item_text_def rendered function_prefix_text_def
        attributed_item_def printed_name[OF name])
next
  case (AliasForm attrs v s i gs ws t)
  then have name: "symbol tab s = Some i" and ty: "compound_type_valid tab t" and gs: "list_all (bare_generic_valid tab) gs"
    and ws: "list_all (where_predicate_valid tab) ws"
    using valid by (simp_all add: item_name_valid_def)
  show ?thesis unfolding AliasForm item_form_ast.simps item_form_text.simps
    using print_compound_type[OF ty] printed_name[OF name] print_bare_generic_header[OF gs] print_where_clause[OF ws]
    by (cases attrs; simp add: attributed_item_def plain_alias_text_def named_item_text_def
        function_prefix_text_def)
next
  case (UseForm attrs v t)
  then have "use_valid tab t" using valid by simp
  then show ?thesis unfolding UseForm item_form_ast.simps item_form_text.simps
    by (rule print_use_item)
next
  case (StructForm attrs v s i gs ws f)
  then have "symbol tab s = Some i" "fields_form_valid tab f" "list_all (bare_generic_valid tab) gs" "list_all (where_predicate_valid tab) ws" using valid by (simp_all add: item_name_valid_def)
  then show ?thesis unfolding StructForm item_form_ast.simps item_form_text.simps
    by (rule print_plain_struct_item)
next
  case (EnumForm attrs v s i gs ws fs)
  then have "symbol tab s = Some i" "list_all (variant_form_valid tab) fs" "list_all (bare_generic_valid tab) gs" "list_all (where_predicate_valid tab) ws" using valid by (simp_all add: item_name_valid_def)
  then show ?thesis unfolding EnumForm item_form_ast.simps item_form_text.simps
    by (rule print_plain_enum_item)
next
  case (TraitForm attrs v p gs bs ws ms)
  then have "plain_path_valid tab p" "list_all (trait_method_valid tab) ms"
    "list_all (bare_generic_valid tab) gs" "list_all (written_bound_valid tab) bs" "list_all (where_predicate_valid tab) ws" using valid by simp_all
  then show ?thesis unfolding TraitForm item_form_ast.simps item_form_text.simps
    by (rule print_trait_path_item)
qed

lemma item_form_fuel:
  assumes valid: "item_form_valid tab form"
  shows "item_form_steps form \<le> length (item_form_text form)"
proof (cases form)
  case (FunctionForm attrs v s i gs ps r ws form_body)
  then have attrs: "list_all attribute_valid attrs" and ret: "return_form_valid tab r"
    and block: "printed_block_valid tab form_body" and params: "list_all (parameter_valid tab) ps"
    and gs: "list_all (bare_generic_valid tab) gs" and ws: "list_all (where_predicate_valid tab) ws"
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
  have body: "generic_printed_body_function_steps gs ps r ws form_body \<le>
      length (generic_printed_body_function_text s gs ps r ws form_body)"
    using return parameter_list_steps_bound[OF params] printed_block_fuel[OF block] bare_generic_header_width[OF gs] where_clause_width[OF ws]
    unfolding generic_printed_body_function_steps_def generic_printed_body_function_text_def
    by (cases "printed_block_content form_body = []";
      simp add: braces_def parens_def enclosure_def; arith)
  show ?thesis using function_prefix_fuel[OF attrs, of v] body
    unfolding FunctionForm item_form_steps.simps item_form_text.simps generic_qualified_printed_function_steps_def generic_qualified_printed_function_text_def
    by (simp add: add_le_mono)
next
  case (ConstantForm attrs v s i t e)
  then have attrs: "list_all attribute_valid attrs" and t: "compound_type_valid tab t" and e: "printed_argument_valid tab e"
    using valid by simp_all
  have width: "argument_steps e \<le> length (argument_text e)"
    using e unfolding printed_argument_valid_def by blast
  show ?thesis using function_prefix_fuel[OF attrs, of v] compound_type_text_fuel[OF t] width
    unfolding ConstantForm item_form_steps.simps item_form_text.simps constant_item_steps_def constant_item_text_def
    by (simp; arith)
next
  case (AliasForm attrs v s i gs ws t)
  then have attrs: "list_all attribute_valid attrs" and ty: "compound_type_valid tab t" and gs: "list_all (bare_generic_valid tab) gs"
    and ws: "list_all (where_predicate_valid tab) ws"
    using valid by simp_all
  show ?thesis using function_prefix_fuel[OF attrs, of v] compound_type_text_fuel[OF ty] bare_generic_header_width[OF gs] where_clause_width[OF ws]
    unfolding AliasForm item_form_steps.simps item_form_text.simps plain_alias_text_def named_item_text_def
    by (simp; arith)
next
  case (UseForm attrs v t)
  then have "list_all attribute_valid attrs" "use_valid tab t" using valid by simp_all
  then show ?thesis unfolding UseForm item_form_steps.simps item_form_text.simps
    by (rule use_item_fuel)
next
  case (StructForm attrs v s i gs ws f)
  then have "list_all attribute_valid attrs" "fields_form_valid tab f" "list_all (bare_generic_valid tab) gs" "list_all (where_predicate_valid tab) ws" using valid by simp_all
  then show ?thesis unfolding StructForm item_form_steps.simps item_form_text.simps
    by (rule plain_struct_fuel)
next
  case (EnumForm attrs v s i gs ws fs)
  then have "list_all attribute_valid attrs" "list_all (variant_form_valid tab) fs" "list_all (bare_generic_valid tab) gs" "list_all (where_predicate_valid tab) ws" using valid by simp_all
  then show ?thesis unfolding EnumForm item_form_steps.simps item_form_text.simps
    by (rule plain_enum_fuel)
next
  case (TraitForm attrs v p gs bs ws ms)
  then have "list_all attribute_valid attrs" "plain_path_valid tab p" "list_all (trait_method_valid tab) ms"
    "list_all (bare_generic_valid tab) gs" "list_all (written_bound_valid tab) bs" "list_all (where_predicate_valid tab) ws"
    using valid by simp_all
  then show ?thesis unfolding TraitForm item_form_steps.simps item_form_text.simps
    by (rule trait_path_item_fuel)
qed

lemma read_source_alias_parts:
  assumes "read_item n tab tokens = Some (attributed_item expected (IAlias v i gs ws ty), rest)"
  obtains fuel head body named generics clause rhs after where
    "n = Suc fuel"
    "read_attrs n tokens = Some (expected,head)"
    "read_vis head = Some (v,Atom NameTok ''type'' # body)"
    "take_name tab body = Some (i,named)"
    "read_generics fuel tab named = Some (gs,generics)"
    "read_where fuel tab generics = Some (ws,clause)"
    "after_token (ty_sym ''='') clause = Some rhs"
    "read_type fuel tab rhs = Some (ty,after)"
    "after_token (ty_sym '';'') after = Some rest"
    "list_all is_item_attr expected"
proof -
  obtain fuel where n: "n = Suc fuel" using assms by (cases n) auto
  have result: "read_item (Suc fuel) tab tokens = Some (attributed_item expected (IAlias v i gs ws ty),rest)" using assms unfolding n .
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
  have supported: "tag = ''type'' \<and> list_all is_item_attr attrs"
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
  have typename: "tag = ''type''" and allow: "list_all is_item_attr attrs" using supported by blast+
  note alias_result = raw[simplified typename allow]
  obtain named generics clause rhs after where original: "attrs = expected" "tag = ''type''" "vis = v"
    "take_name tab body = Some (i,named)"
    "read_generics fuel tab named = Some (gs,generics)"
    "read_where fuel tab generics = Some (ws,clause)"
    "after_token (ty_sym ''='') clause = Some rhs"
    "read_type fuel tab rhs = Some (ty,after)"
    "after_token (ty_sym '';'') after = Some rest"
    "list_all is_item_attr expected"
    using alias_result typename allow
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some attributed_item_def
        split: if_splits prod.splits)
  show ?thesis by (rule that[OF n]; use attrs vis tag original n in simp_all)
qed

lemma read_source_alias:
  assumes read: "read_item n tab tokens = Some (attributed_item attrs (IAlias v i gs ws ty),rest)"
    and source: "list_all (source_token_valid tab) tokens"
  obtains f where "item_form_valid tab f"
    "item_form_ast f = attributed_item attrs (IAlias v i gs ws ty)"
    "printed_token_names_known tab (item_form_tokens f)"
    "list_all (source_token_valid tab) rest"
proof -
  obtain fuel head body named generics clause rhs after where
    fuel: "n = Suc fuel" and outer: "read_attrs n tokens = Some (attrs,head)"
    and vis: "read_vis head = Some (v,Atom NameTok ''type'' # body)"
    and name: "take_name tab body = Some (i,named)"
    and generics: "read_generics fuel tab named = Some (gs,generics)"
    and clause: "read_where fuel tab generics = Some (ws,clause)"
    and equals: "after_token (ty_sym ''='') clause = Some rhs"
    and parsed: "read_type fuel tab rhs = Some (ty,after)"
    and semi: "after_token (ty_sym '';'') after = Some rest" and allow: "list_all is_item_attr attrs"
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
  obtain params where params: "list_all (bare_generic_valid tab) params" "map bare_generic_ast params = gs"
    and gen_valid: "list_all (source_token_valid tab) generics"
    using read_source_generic_parameter_header[OF generics name_tail] by blast
  obtain clauses where clauses: "list_all (where_predicate_valid tab) clauses"
    "map where_predicate_ast clauses = ws"
    "printed_token_names_known tab (where_clause_tokens clauses)"
    "list_all (source_token_valid tab) clause"
    using read_source_where_clause[OF clause gen_valid] by blast
  have rhs_valid: "list_all (source_token_valid tab) rhs"
    by (rule after_token_preserves_source[OF clauses(4) equals])
  obtain t where form: "compound_type_valid tab t" "compound_type_ast t = ty"
    "list_all (source_token_valid tab) after"
    using read_source_compound_type[OF parsed rhs_valid] by blast
  have type_names: "printed_token_names_known tab (compound_type_tokens t)"
    by (rule compound_type_names_known[OF form(1)])
  have rest_valid: "list_all (source_token_valid tab) rest" by (rule after_token_preserves_source[OF form(3) semi])
  have attrs: "list_all attribute_valid attrs" by (rule read_source_attrs_valid[OF source outer])
  have attr_names: "printed_token_names_known tab (outer_attribute_tokens attrs)"
    by (rule read_source_outer_attribute_names[OF source outer])
  have vis_names: "printed_token_names_known tab (visibility_tokens v)"
    by (rule read_visibility_names_known[OF vis valid_head])
  let ?f = "AliasForm attrs v s i params clauses t"
  have safe: "item_form_valid tab ?f" using attrs allow name_print lookup decl params(1) clauses(1) form(1)
    by (simp add: item_name_valid_def)
  have tree: "item_form_ast ?f = attributed_item attrs (IAlias v i gs ws ty)"
    using form(2) params(2) clauses(2) by simp
  have names: "printed_token_names_known tab (item_form_tokens ?f)"
    using attr_names vis_names type_names kw name_valid bare_generic_header_names[OF params(1)] clauses(3) unfolding source_token_valid_def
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

lemma read_source_struct_tail:
  assumes read: "struct_tail k tab ts = Some ((preds,fields),rest)"
    and source: "list_all (source_token_valid tab) ts"
  shows "\<exists>f ws. fields_form_valid tab f \<and> fields_form_ast f = fields \<and>
    printed_token_names_known tab (fields_form_tokens f) \<and>
    list_all (where_predicate_valid tab) ws \<and> map where_predicate_ast ws = preds \<and>
    printed_token_names_known tab (where_clause_tokens ws) \<and> list_all (source_token_valid tab) rest"
proof (cases "\<exists>args tail. ts = Group Round args # tail")
  case True
  obtain args tail where tokens: "ts = Group Round args # tail" using True by blast
  obtain items after where items: "ty_map_options (tuple_field k tab) (ty_csv args) = Some items"
    and clause: "read_where k tab tail = Some (preds,after)"
    and semi: "after_token (ty_sym '';'') after = Some rest"
    and shape: "fields = FTuple items"
    using read unfolding tokens struct_tail_def
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits)
  have field_read: "read_fields k tab ts = Some (fields,tail)" unfolding tokens shape using items by simp
  obtain f where f: "fields_form_valid tab f" "fields_form_ast f = fields"
    "printed_token_names_known tab (fields_form_tokens f)" "list_all (source_token_valid tab) tail"
    using read_source_fields_form[OF field_read source] by blast
  obtain ws where ws: "list_all (where_predicate_valid tab) ws" "map where_predicate_ast ws = preds"
    "printed_token_names_known tab (where_clause_tokens ws)" "list_all (source_token_valid tab) after"
    using read_source_where_clause[OF clause f(4)] by blast
  have rest: "list_all (source_token_valid tab) rest" by (rule after_token_preserves_source[OF ws(4) semi])
  show ?thesis using f(1-3) ws(1-3) rest by blast
next
  case False
  note dispatch = read[unfolded struct_tail_before_non_tuple[OF False]]
  obtain actual after where clause: "read_where k tab ts = Some (actual,after)"
    using dispatch unfolding Option.bind_eq_Some_conv by (metis prod.collapse)
  note body = dispatch[simplified clause Option.bind.simps prod.case]
  have fields: "actual = preds \<and>
        (\<exists>tail. read_fields k tab after = Some (fields,tail) \<and>
          (case fields of FNamed _ \<Rightarrow> tail = rest | _ \<Rightarrow> after_token (ty_sym '';'') tail = Some rest))"
  proof (cases after)
    case Nil
    then show ?thesis using body by (simp add: after_token_def)
  next
    case (Cons first tail)
    show ?thesis
    proof (cases first)
      case (Atom kind word)
      with Cons body show ?thesis by (cases kind; auto simp: map_option_eq_Some)
    next
      case (Group d ts)
      with Cons body show ?thesis
        by (cases d; auto simp: after_token_def map_option_eq_Some)
    qed
  qed
  obtain tail where same: "actual = preds" and field_read: "read_fields k tab after = Some (fields,tail)"
    and end_fields: "(case fields of FNamed _ \<Rightarrow> tail = rest
                     | _ \<Rightarrow> after_token (ty_sym '';'') tail = Some rest)"
    using fields by blast
  obtain ws where ws: "list_all (where_predicate_valid tab) ws" "map where_predicate_ast ws = preds"
    "printed_token_names_known tab (where_clause_tokens ws)" "list_all (source_token_valid tab) after"
    using read_source_where_clause[OF clause[unfolded same] source] by blast
  obtain f where f: "fields_form_valid tab f" "fields_form_ast f = fields"
    "printed_token_names_known tab (fields_form_tokens f)" "list_all (source_token_valid tab) tail"
    using read_source_fields_form[OF field_read ws(4)] by blast
  have rest: "list_all (source_token_valid tab) rest"
    using end_fields f(4) by (cases fields; auto intro: after_token_preserves_source)
  show ?thesis using f(1-3) ws(1-3) rest by blast
qed


lemma read_source_struct_parts:
  assumes "read_item n tab tokens = Some (IStruct expected v i gs preds fields,rest)"
  obtains fuel head body named generics where
    "n = Suc fuel"
    "read_attrs n tokens = Some (expected,head)"
    "read_vis head = Some (v,Atom NameTok ''struct'' # body)"
    "take_name tab body = Some (i,named)"
    "read_generics fuel tab named = Some (gs,generics)"
    "struct_tail fuel tab generics = Some ((preds,fields),rest)"
proof -
  obtain fuel where n: "n = Suc fuel" using assms by (cases n) auto
  have result: "read_item (Suc fuel) tab tokens = Some (IStruct expected v i gs preds fields,rest)" using assms unfolding n .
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
    "read_generics fuel tab named = Some (gs,generics)"
    "struct_tail fuel tab generics = Some ((preds,fields),rest)"
    using selected by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits)
  show ?thesis by (rule that[OF n]; use attrs vis tag tag_name n original in simp_all)
qed

lemma read_source_enum_parts:
  assumes "read_item n tab tokens = Some (IEnum expected v i gs preds variants,rest)"
  obtains fuel head body named generics clause args where
    "n = Suc fuel"
    "read_attrs n tokens = Some (expected,head)"
    "read_vis head = Some (v,Atom NameTok ''enum'' # body)"
    "take_name tab body = Some (i,named)"
    "read_generics fuel tab named = Some (gs,generics)"
    "read_where fuel tab generics = Some (preds,clause)"
    "take_block clause = Some (args,rest)"
    "ty_map_options (read_variant fuel tab) (ty_csv args) = Some variants"
proof -
  obtain fuel where n: "n = Suc fuel" using assms by (cases n) auto
  have result: "read_item (Suc fuel) tab tokens = Some (IEnum expected v i gs preds variants,rest)" using assms unfolding n .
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
    "read_generics fuel tab named = Some (gs,generics)"
    "read_where fuel tab generics = Some (preds,clause)"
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
    "list_all is_item_attr expected"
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
  have supported: "tag = ''const'' \<and> list_all is_item_attr attrs"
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
  have typename: "tag = ''const''" and allow: "list_all is_item_attr attrs" using supported by blast+
  note const_result = raw[simplified typename allow]
  obtain named ty after rhs tail where original: "attrs = expected" "tag = ''const''" "vis = v"
    "take_name tab body = Some (i,named)"
    "after_token (ty_sym '':'') named = Some ty"
    "read_type fuel tab ty = Some (t,after)"
    "after_token (ty_sym ''='') after = Some rhs"
    "read_expr (expression_fuel rhs) tab True 0 rhs = Some (e,tail)"
    "after_token (ty_sym '';'') tail = Some rest"
    "list_all is_item_attr expected"
    using const_result typename allow
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some attributed_item_def
        split: if_splits prod.splits)
  show ?thesis by (rule that[OF n]; use attrs vis tag original n in simp_all)
qed

lemma read_source_constant_form:
  assumes read: "read_item n tab tokens = Some (attributed_item attrs (IConst v i t e),rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and initializer:
      "\<And>rhs tail. read_expr (expression_fuel rhs) tab True 0 rhs = Some (e,tail) \<Longrightarrow>
       list_all (source_token_valid tab) rhs \<Longrightarrow>
       \<exists>f. printed_argument_valid tab f \<and> argument_ast f = e \<and>
         printed_token_names_known tab (argument_tokens f) \<and> list_all (source_token_valid tab) tail"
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
    and allowed: "list_all is_item_attr attrs"
    by (rule read_source_constant_parts[OF read]; blast)
  obtain s where head: "item_name_valid tab s i" "list_all attribute_valid attrs"
    "printed_token_names_known tab (named_item_tokens attrs v ''const'' s)"
    "list_all (source_token_valid tab) named"
    by (rule read_named_item_header_source[OF source attrs vis name])
  have ty: "list_all (source_token_valid tab) ty" by (rule after_token_preserves_source[OF head(4) colon])
  obtain t_form where type: "compound_type_valid tab t_form" "compound_type_ast t_form = t"
    "list_all (source_token_valid tab) after"
    using read_source_compound_type[OF read_type ty] by blast
  have rhs: "list_all (source_token_valid tab) rhs" by (rule after_token_preserves_source[OF type(3) equals])
  obtain f where f: "printed_argument_valid tab f" "argument_ast f = e"
    "printed_token_names_known tab (argument_tokens f)" "list_all (source_token_valid tab) tail"
    using initializer[OF init rhs] by blast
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
  assumes read: "read_fn_sig n tab ts = Some (FnSig i gs args returns preds,after)"
  obtains named group remainder ret_end where
    "take_name tab ts = Some (i,named)"
    "read_generics n tab named = Some (gs, Group Round group # remainder)"
    "ty_map_options (read_param n tab) (ty_csv group) = Some args"
    "(if ty_starts (ty_sym ''->'') remainder then
       map_option (apfst Some) (read_type n tab (tl remainder)) else Some (None,remainder)) = Some (returns,ret_end)"
    "read_where n tab ret_end = Some (preds,after)"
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
    and sig: "FnSig nm gg parameters target constraints = FnSig i gs args returns preds"
    using parsed by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  from sig have eq: "nm = i" "gg = gs" "parameters = args" "target = returns" "constraints = preds" by simp_all
  show ?thesis by (rule that[OF name[unfolded eq] generics[unfolded eq group] actual[unfolded eq]])
qed

private lemma source_function_return:
  assumes read: "(if ty_starts (ty_sym ''->'') remainder then
       map_option (apfst Some) (read_type n tab (tl remainder)) else Some (None,remainder)) = Some (returns,after)"
    and source: "list_all (source_token_valid tab) remainder"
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
  obtain f where f: "compound_type_valid tab f" "compound_type_ast f = t"
    "list_all (source_token_valid tab) after"
    using read_source_compound_type[OF parse input] by blast
  show ?thesis using that[of "Some f"] f compound_type_names_known[OF f(1)] unfolding shape
    by (simp add: return_form_valid_def return_form_tokens_def printed_token_names_known_def ty_sym_def)
qed

lemma read_source_signature_header:
  assumes parsed: "read_fn_sig k tab tokens = Some (FnSig i gs params ret preds,suffix)"
    and source: "list_all (source_token_valid tab) tokens"
  obtains s g ps r ws where "printed_identifier s" "decl_name s" "symbol tab s = Some i"
    "list_all (parameter_valid tab) ps" "map parameter_ast ps = params"
    "return_form_valid tab r" "map_option compound_type_ast r = ret"
    "printed_token_names_known tab [Atom NameTok s]"
    "printed_token_names_known tab (function_parameter_tokens ps)"
    "printed_token_names_known tab (return_form_tokens r)"
    "list_all (source_token_valid tab) suffix"
    "list_all (bare_generic_valid tab) g" "map bare_generic_ast g = gs"
    "list_all (where_predicate_valid tab) ws" "map where_predicate_ast ws = preds"
    "printed_token_names_known tab (bare_generic_header_tokens g)"
    "printed_token_names_known tab (where_clause_tokens ws)"
proof -
  obtain named group remainder ret_end where
    name: "take_name tab tokens = Some (i,named)"
    and gen: "read_generics k tab named = Some (gs,Group Round group # remainder)"
    and args: "ty_map_options (read_param k tab) (ty_csv group) = Some params"
    and returns: "(if ty_starts (ty_sym ''->'') remainder then
      map_option (apfst Some) (read_type k tab (tl remainder)) else Some (None,remainder)) = Some (ret,ret_end)"
    and wh: "read_where k tab ret_end = Some (preds,suffix)"
    by (rule read_source_plain_signature[OF parsed])
  obtain s where name_src: "tokens = Atom NameTok s # named" "printed_identifier s"
      "symbol tab s = Some i" "decl_name s"
    by (rule read_source_declared_name[OF name source_tokens_are_lexed[OF source]])
  have named: "list_all (source_token_valid tab) named" using source unfolding name_src(1) by simp
  obtain g where g: "list_all (bare_generic_valid tab) g" "map bare_generic_ast g = gs"
    and group_rem: "list_all (source_token_valid tab) (Group Round group # remainder)"
    using read_source_generic_parameter_header[OF gen named] by blast
  have group: "list_all (source_token_valid tab) group" and rem: "list_all (source_token_valid tab) remainder"
    using group_rem by (simp_all add: source_token_valid_def list_all_iff)
  obtain ps where ps: "list_all (\<lambda>p. parameter_valid tab p \<and>
        printed_token_names_known tab (parameter_tokens p)) ps" "map parameter_ast ps = params"
    using read_source_parameter_list[OF args group] by blast
  have names: "printed_token_names_known tab (function_parameter_tokens ps)"
    unfolding function_parameter_tokens_def
    by (rule parameter_list_tokens_known; use ps in \<open>auto simp: list_all_iff\<close>)
  have good: "list_all (parameter_valid tab) ps" using ps by (auto simp: list_all_iff)
  obtain r where r: "return_form_valid tab r" "map_option compound_type_ast r = ret"
    "printed_token_names_known tab (return_form_tokens r)" "list_all (source_token_valid tab) ret_end"
    by (rule source_function_return[OF returns rem])
  obtain ws where ws: "list_all (where_predicate_valid tab) ws" "map where_predicate_ast ws = preds"
    "printed_token_names_known tab (where_clause_tokens ws)"
    and after: "list_all (source_token_valid tab) (suffix)"
    using read_source_where_clause[OF wh r(4)] by blast
  have nm: "printed_token_names_known tab [Atom NameTok s]"
  proof (rule source_prefix_names_known[OF source])
    show "tokens = [Atom NameTok s] @ named" unfolding name_src(1) by simp
  qed
  show thesis by (rule that[OF name_src(2,4,3) good ps(2) r(1,2) nm names r(3) after g ws(1,2) bare_generic_header_names[OF g(1)] ws(3)])
qed

lemma read_source_local_function_header:
  assumes parsed: "read_fn_sig k tab tokens = Some (FnSig i gs params ret preds,Group Curly body # rest)"
    and source: "list_all (source_token_valid tab) tokens"
  obtains s g ps r ws where "printed_identifier s" "decl_name s" "symbol tab s = Some i"
    "list_all (parameter_valid tab) ps" "map parameter_ast ps = params"
    "return_form_valid tab r" "map_option compound_type_ast r = ret"
    "printed_token_names_known tab [Atom NameTok s]"
    "printed_token_names_known tab (function_parameter_tokens ps)"
    "printed_token_names_known tab (return_form_tokens r)"
    "list_all (source_token_valid tab) body" "list_all (source_token_valid tab) rest"
    "list_all (bare_generic_valid tab) g" "map bare_generic_ast g = gs"
    "list_all (where_predicate_valid tab) ws" "map where_predicate_ast ws = preds"
    "printed_token_names_known tab (bare_generic_header_tokens g)"
    "printed_token_names_known tab (where_clause_tokens ws)"
proof -
  obtain s g ps r ws where forms: "printed_identifier s" "decl_name s" "symbol tab s = Some i"
    "list_all (parameter_valid tab) ps" "map parameter_ast ps = params"
    "return_form_valid tab r" "map_option compound_type_ast r = ret"
    "printed_token_names_known tab [Atom NameTok s]"
    "printed_token_names_known tab (function_parameter_tokens ps)"
    "printed_token_names_known tab (return_form_tokens r)"
    "list_all (source_token_valid tab) (Group Curly body # rest)"
    "list_all (bare_generic_valid tab) g" "map bare_generic_ast g = gs"
    "list_all (where_predicate_valid tab) ws" "map where_predicate_ast ws = preds"
    "printed_token_names_known tab (bare_generic_header_tokens g)"
    "printed_token_names_known tab (where_clause_tokens ws)"
    by (rule read_source_signature_header[OF parsed source])
  have valid: "list_all (source_token_valid tab) body" "list_all (source_token_valid tab) rest"
    using forms(11) by (simp_all add: source_token_valid_def list_all_iff)
  show thesis by (rule that[OF forms(1-10) valid forms(12-17)])
qed

lemma read_source_function_form:
  assumes read: "read_item n tab tokens = Some
        (IFn (FnDecl attrs v (FnSig i gs args returns preds) body_ast),rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and body_form: "\<And>ts. read_rust_block (expression_fuel ts) tab ts = Some body_ast \<Longrightarrow>
       list_all (source_token_valid tab) ts \<Longrightarrow>
       \<exists>form. printed_block_valid tab form \<and> printed_block_ast form = body_ast \<and>
          printed_token_names_known tab (printed_block_tokens form)"
  obtains f where "item_form_valid tab f"
    "item_form_ast f = IFn (FnDecl attrs v (FnSig i gs args returns preds) body_ast)"
    "printed_token_names_known tab (item_form_tokens f)" "list_all (source_token_valid tab) rest"
proof -
  obtain fuel head body header body_tokens where
    attrs: "read_attrs n tokens = Some (attrs,head)"
    and vis: "read_vis head = Some (v,Atom NameTok ''fn'' # body)"
    and sig: "read_fn_sig fuel tab body = Some (FnSig i gs args returns preds,header)"
    and block: "take_block header = Some (body_tokens,rest)"
    and parsed: "read_rust_block (expression_fuel body_tokens) tab body_tokens =
         Some body_ast"
    by (rule read_source_fn_parts[OF read]; blast)
  obtain named group remainder ret_end where
    name: "take_name tab body = Some (i,named)"
    and gen: "read_generics fuel tab named = Some (gs, Group Round group # remainder)"
    and parameters: "ty_map_options (read_param fuel tab) (ty_csv group) = Some args"
    and returns: "(if ty_starts (ty_sym ''->'') remainder then
       map_option (apfst Some) (read_type fuel tab (tl remainder)) else Some (None,remainder)) = Some (returns,ret_end)"
    and where_clause: "read_where fuel tab ret_end = Some (preds,header)"
    by (rule read_source_plain_signature[OF sig]; blast)
  obtain s where head: "item_name_valid tab s i" "list_all attribute_valid attrs"
    "printed_token_names_known tab (named_item_tokens attrs v ''fn'' s)"
    "list_all (source_token_valid tab) named"
    by (rule read_named_item_header_source[OF source attrs vis name])
  obtain generics where generics: "list_all (bare_generic_valid tab) generics"
    "map bare_generic_ast generics = gs"
    and group_source: "list_all (source_token_valid tab) (Group Round group # remainder)"
    using read_source_generic_parameter_header[OF gen head(4)] by blast
  have more: "list_all (source_token_valid tab) remainder" using group_source by simp
  have parameter_source: "list_all (source_token_valid tab) group"
    using group_source by (simp add: source_token_valid_def list_all_iff)
  obtain ps where params: "list_all (\<lambda>p. parameter_valid tab p \<and>
    printed_token_names_known tab (parameter_tokens p)) ps" "map parameter_ast ps = args"
    using read_source_parameter_list[OF parameters parameter_source] by blast
  have printed_params: "printed_token_names_known tab (function_parameter_tokens ps)"
    unfolding function_parameter_tokens_def
  proof (rule parameter_list_tokens_known)
    show "list_all (printed_token_names_known tab) (map parameter_tokens ps)"
      using params(1) by (auto simp: list_all_iff)
  qed
  have valid_params: "list_all (parameter_valid tab) ps" using params(1) by (auto simp: list_all_iff)
  obtain r where r: "return_form_valid tab r" "map_option compound_type_ast r = returns"
    "printed_token_names_known tab (return_form_tokens r)" "list_all (source_token_valid tab) ret_end"
    by (rule source_function_return[OF returns more])
  obtain ws where ws: "list_all (where_predicate_valid tab) ws"
    "map where_predicate_ast ws = preds"
    "printed_token_names_known tab (where_clause_tokens ws)"
    and header_source: "list_all (source_token_valid tab) header"
    using read_source_where_clause[OF where_clause r(4)] by blast
  have header: "header = Group Curly body_tokens # rest"
    using block by (cases header; auto simp: take_block_def split: lexeme.splits delim.splits)
  have group: "source_token_valid tab (Group Curly body_tokens)" and rest: "list_all (source_token_valid tab) rest"
    using header_source unfolding header by simp_all
  have body: "list_all (source_token_valid tab) body_tokens" by (rule source_valid_curly[OF group])
  obtain form where form: "printed_block_valid tab form" "printed_block_ast form = body_ast"
    "printed_token_names_known tab (printed_block_tokens form)"
    using body_form[OF parsed body] by blast
  let ?f = "FunctionForm attrs v s i generics ps r ws form"
  have valid: "item_form_valid tab ?f"
    using head(1,2) r(1) form(1) valid_params generics(1) ws(1) by simp
  have ast: "item_form_ast ?f = IFn (FnDecl attrs v (FnSig i gs args returns preds) body_ast)"
    using r(2) form(2) params(2) generics(2) ws(2) by simp
  have printed: "printed_token_names_known tab (item_form_tokens ?f)"
    using head(3) r(3) form(3) ws(3) printed_params bare_generic_header_names[OF generics(1)]
    by (simp add: generic_qualified_printed_function_tokens_def generic_printed_body_function_tokens_def named_item_tokens_def
         printed_token_names_known_def list_all_append)
  show ?thesis by (rule that[OF valid ast printed rest])
qed

lemma read_source_struct_form:
  assumes read: "read_item k tab tokens = Some (IStruct attrs v i gs preds fields,rest)"
    and source: "list_all (source_token_valid tab) tokens"
  obtains f where "item_form_valid tab f" "item_form_ast f = IStruct attrs v i gs preds fields"
    "printed_token_names_known tab (item_form_tokens f)" "list_all (source_token_valid tab) rest"
proof -
  obtain n head body tail generics where n: "k = Suc n"
    and attrs: "read_attrs k tokens = Some (attrs,head)"
    and vis: "read_vis head = Some (v,Atom NameTok ''struct'' # body)"
    and name: "take_name tab body = Some (i,tail)"
    and gen: "read_generics n tab tail = Some (gs,generics)"
    and read: "struct_tail n tab generics = Some ((preds,fields),rest)"
    by (rule read_source_struct_parts[OF read])
  obtain s where s: "item_name_valid tab s i" "list_all attribute_valid attrs"
    "printed_token_names_known tab (named_item_tokens attrs v ''struct'' s)"
    "list_all (source_token_valid tab) tail"
    by (rule read_named_item_header_source[OF source attrs vis name])
  obtain params where params: "list_all (bare_generic_valid tab) params" "map bare_generic_ast params = gs"
    and gen_source: "list_all (source_token_valid tab) generics"
    using read_source_generic_parameter_header[OF gen s(4)] by blast
  obtain field_forms ws where field: "fields_form_valid tab field_forms" "fields_form_ast field_forms = fields"
    "printed_token_names_known tab (fields_form_tokens field_forms)"
    and ws: "list_all (where_predicate_valid tab) ws" "map where_predicate_ast ws = preds"
    "printed_token_names_known tab (where_clause_tokens ws)"
    and rest: "list_all (source_token_valid tab) rest"
    using read_source_struct_tail[OF read gen_source] by blast
  have known: "printed_token_names_known tab (item_form_tokens (StructForm attrs v s i params ws field_forms))"
    using s(3) field(3) ws(3) bare_generic_header_names[OF params(1)]
    by (cases field_forms; simp add: plain_struct_tokens_def struct_tail_tokens_def printed_token_names_known_def ty_sym_def list_all_append)
  show ?thesis
  proof (rule that[of "StructForm attrs v s i params ws field_forms"])
    show "item_form_valid tab (StructForm attrs v s i params ws field_forms)" using s field params(1) ws(1) by simp
    show "item_form_ast (StructForm attrs v s i params ws field_forms) = IStruct attrs v i gs preds fields" using field params(2) ws(2) by simp
  qed (fact known rest)+
qed

private lemma read_source_variant_form:
  assumes "read_variant k tab tokens = Some (i,fields)"
    and source: "list_all (source_token_valid tab) tokens"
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
    using read_source_fields_form[OF parsed tail] by blast
  show ?thesis using s(2,3,4) f(1,2,3) token
    by (intro exI[of _ "(s,i,f)"]; simp add: variant_form_valid_def item_name_valid_def variant_form_ast_def
       variant_form_tokens_def printed_token_names_known_def source_token_valid_def)
qed

private lemma read_source_enum_variants:
  assumes "ty_map_options (read_variant k tab) (ty_csv ts) = Some rows"
    "list_all (source_token_valid tab) ts"
  shows "\<exists>forms. list_all (variant_form_valid tab) forms \<and> map variant_form_ast forms = rows \<and>
      printed_token_names_known tab (join_tokens (ty_sym '','') (map variant_form_tokens forms))"
proof (rule read_source_fields_list[OF assms])
  fix ts row
  assume ts: "list_all (source_token_valid tab) ts"
    and parsed: "read_variant k tab ts = Some row"
  obtain i fields where row: "row = (i,fields)" by (cases row)
  show "\<exists>f. (variant_form_valid tab f \<and> printed_token_names_known tab (variant_form_tokens f)) \<and>
      variant_form_ast f = row"
    unfolding row by (rule read_source_variant_form[OF parsed[unfolded row] ts])
qed

lemma read_source_enum_form:
  assumes read: "read_item k tab tokens = Some (IEnum attrs v i gs preds variants,rest)"
    and source: "list_all (source_token_valid tab) tokens"
  obtains f where "item_form_valid tab f" "item_form_ast f = IEnum attrs v i gs preds variants"
    "printed_token_names_known tab (item_form_tokens f)" "list_all (source_token_valid tab) rest"
proof -
  obtain n head body tail generics clause args where n: "k = Suc n"
    and attrs: "read_attrs k tokens = Some (attrs,head)"
    and vis: "read_vis head = Some (v,Atom NameTok ''enum'' # body)"
    and name: "take_name tab body = Some (i,tail)"
    and gen: "read_generics n tab tail = Some (gs,generics)"
    and pred: "read_where n tab generics = Some (preds,clause)"
    and brace: "take_block clause = Some (args,rest)"
    and variants: "ty_map_options (read_variant n tab) (ty_csv args) = Some variants"
    by (rule read_source_enum_parts[OF read])
  obtain s where s: "item_name_valid tab s i" "list_all attribute_valid attrs"
    "printed_token_names_known tab (named_item_tokens attrs v ''enum'' s)"
    "list_all (source_token_valid tab) tail"
    by (rule read_named_item_header_source[OF source attrs vis name])
  obtain params where params: "list_all (bare_generic_valid tab) params" "map bare_generic_ast params = gs"
    and gen_source: "list_all (source_token_valid tab) generics"
    using read_source_generic_parameter_header[OF gen s(4)] by blast
  obtain ws where ws: "list_all (where_predicate_valid tab) ws"
    "map where_predicate_ast ws = preds"
    "printed_token_names_known tab (where_clause_tokens ws)"
    and clause: "list_all (source_token_valid tab) clause"
    using read_source_where_clause[OF pred gen_source] by blast
  have box: "clause = Group Curly args # rest" using brace
    by (cases clause; auto simp: take_block_def split: lexeme.splits delim.splits)
  have group: "source_token_valid tab (Group Curly args)" and rest: "list_all (source_token_valid tab) rest"
    using clause unfolding box by simp_all
  have args: "list_all (source_token_valid tab) args" by (rule source_valid_curly[OF group])
  obtain forms where forms: "list_all (variant_form_valid tab) forms" "map variant_form_ast forms = variants"
    "printed_token_names_known tab (join_tokens (ty_sym '','') (map variant_form_tokens forms))"
    using read_source_enum_variants[OF variants args] by blast
  have names: "printed_token_names_known tab (item_form_tokens (EnumForm attrs v s i params ws forms))"
    using s(3) forms(3) ws(3) bare_generic_header_names[OF params(1)]
    by (simp add: plain_enum_tokens_def plain_enum_body_def printed_token_names_known_def list_all_append)
  show ?thesis
  proof (rule that[of "EnumForm attrs v s i params ws forms"])
    show "item_form_valid tab (EnumForm attrs v s i params ws forms)" using s forms params(1) ws(1) by simp
    show "item_form_ast (EnumForm attrs v s i params ws forms) = IEnum attrs v i gs preds variants" using forms params(2) ws(2) by simp
  qed (fact names rest)+
qed


lemma read_source_trait_method_form:
  assumes read: "read_trait_method k tab tokens = Some (sig,rest)"
    and source: "list_all (source_token_valid tab) tokens"
  obtains m where "trait_method_valid tab m" "trait_method_ast m = sig"
    "printed_token_names_known tab (trait_method_tokens m)" "list_all (source_token_valid tab) rest"
proof -
  obtain i gs params ret ws where sig: "sig = FnSig i gs params ret ws"
    by (cases sig; auto)
  obtain head where written: "tokens = token_name ''fn'' # head"
    and parsed: "read_fn_sig k tab head = Some (sig,ty_sym '';'' # rest)"
    using source_plain_trait_method[OF read] by blast
  have head: "list_all (source_token_valid tab) head" using source unfolding written by simp
  obtain s g ps r w where forms: "printed_identifier s" "decl_name s" "symbol tab s = Some i"
    "list_all (parameter_valid tab) ps" "map parameter_ast ps = params"
    "return_form_valid tab r" "map_option compound_type_ast r = ret"
    "printed_token_names_known tab [Atom NameTok s]"
    "printed_token_names_known tab (function_parameter_tokens ps)"
    "printed_token_names_known tab (return_form_tokens r)"
    "list_all (source_token_valid tab) (ty_sym '';'' # rest)"
    "list_all (bare_generic_valid tab) g" "map bare_generic_ast g = gs"
    "list_all (where_predicate_valid tab) w" "map where_predicate_ast w = ws"
    "printed_token_names_known tab (bare_generic_header_tokens g)"
    "printed_token_names_known tab (where_clause_tokens w)"
    by (rule read_source_signature_header[OF parsed[unfolded sig] head])
  have rest: "list_all (source_token_valid tab) rest" using forms(11) by simp
  have keyword: "printed_token_names_known tab [token_name ''fn'']"
  proof (rule source_prefix_names_known[OF source])
    show "tokens = [token_name ''fn''] @ head" unfolding written by simp
  qed
  let ?m = "\<lparr>method_name = s, method_id = i, method_generics = g, method_params = ps,
      method_return = r, method_predicates = w\<rparr>"
  have valid: "trait_method_valid tab ?m"
    using forms(1-4,6,12,14) by (simp add: trait_method_valid_def item_name_valid_def)
  have ast: "trait_method_ast ?m = sig"
    using forms(5,7,13,15) by (simp add: sig trait_method_ast_def plain_trait_method_ast_def)
  have printed: "printed_token_names_known tab (trait_method_tokens ?m)"
    using keyword forms(8-10,16-17) by (simp add: trait_method_tokens_def plain_trait_method_tokens_def
      printed_token_names_known_def list_all_append ty_sym_def)
  show thesis by (rule that[OF valid ast printed rest])
qed

lemma read_source_trait_methods_forms:
  assumes read: "read_many n (read_trait_method k tab) tokens = Some sigs"
    and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>ms. list_all (\<lambda>m. trait_method_valid tab m \<and>
     printed_token_names_known tab (trait_method_tokens m)) ms \<and> map trait_method_ast ms = sigs"
  using read source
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
    obtain m where m: "trait_method_valid tab m" "trait_method_ast m = sig"
      "printed_token_names_known tab (trait_method_tokens m)" "list_all (source_token_valid tab) rest"
      by (rule read_source_trait_method_form[OF next_method Suc.prems(2)])
    obtain ms where ms: "list_all (\<lambda>m. trait_method_valid tab m \<and>
        printed_token_names_known tab (trait_method_tokens m)) ms" "map trait_method_ast ms = more"
      using Suc.IH[OF remaining m(4)] by blast
    show ?thesis using m ms unfolding sigs by (intro exI[of _ "m # ms"]; simp)
  qed
qed

lemma read_source_trait_parts:
  assumes "read_item n tab tokens = Some (ITrait expected v tr params supers preds sigs,rest)"
  obtains fuel head body named generics after_bounds clause args where
    "n = Suc fuel"
    "read_attrs n tokens = Some (expected,head)"
    "read_vis head = Some (v,Atom NameTok ''trait'' # body)"
    "read_path tab body = Some (tr,named)"
    "read_generics fuel tab named = Some (params,generics)"
    "read_trait_bounds fuel tab generics = Some (supers,after_bounds)"
    "read_where fuel tab after_bounds = Some (preds,clause)"
    "take_block clause = Some (args,rest)"
    "read_many fuel (read_trait_method fuel tab) args = Some sigs"
proof -
  obtain fuel where n: "n = Suc fuel" using assms by (cases n) auto
  have result: "read_item (Suc fuel) tab tokens = Some (ITrait expected v tr params supers preds sigs,rest)" using assms unfolding n .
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
  have selected: "(read_path tab body \<bind> (\<lambda>(path,named).
      read_generics fuel tab named \<bind> (\<lambda>(gs,gen).
      read_trait_bounds fuel tab gen \<bind> (\<lambda>(bounds,after).
      read_where fuel tab after \<bind> (\<lambda>(ws,clause).
      take_block clause \<bind> (\<lambda>(args,suffix).
      read_many fuel (read_trait_method fuel tab) args \<bind> (\<lambda>methods.
      Some (ITrait attrs vis path gs bounds ws methods,suffix)))))))) =
       Some (ITrait expected v tr params supers preds sigs,rest)"
    using raw unfolding tag_name read_trait_bounds_def by (simp add: Let_def cong: prod.case_cong if_cong)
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
  obtain bounds_pair where bounds_pair: "read_trait_bounds fuel tab generics = Some bounds_pair"
    using after_generics unfolding Option.bind_eq_Some_conv by blast
  obtain bounds after_bounds where bounds: "read_trait_bounds fuel tab generics = Some (bounds,after_bounds)"
    using bounds_pair by (cases bounds_pair; simp)
  note after_constraints = after_generics[simplified bounds Option.bind.simps prod.case]
  obtain ws clause args where tail: "read_where fuel tab after_bounds = Some (ws,clause)"
    "take_block clause = Some (args,rest)" "read_many fuel (read_trait_method fuel tab) args = Some sigs"
    and fields: "attrs = expected" "vis = v" "tr' = tr" "gs = params" "bounds = supers" "ws = preds"
    using after_constraints by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits)
  show ?thesis by (rule that[OF n]; use attrs vis tag tag_name n head gen bounds tail fields in simp_all)
qed

lemma source_trait_path_item:
  assumes read: "read_item n tab ts = Some (ITrait attrs v ids params supers preds sigs,rest)"
    and source: "list_all (source_token_valid tab) ts"
  obtains p gs bs ws ms where "list_all attribute_valid attrs" "plain_path_valid tab p"
        "list_all (trait_method_valid tab) ms" "plain_type_ids p = ids" "map trait_method_ast ms = sigs"
    "list_all (bare_generic_valid tab) gs" "map bare_generic_ast gs = params"
    "list_all (written_bound_valid tab) bs" "map written_bound_ast bs = supers"
    "list_all (where_predicate_valid tab) ws" "map where_predicate_ast ws = preds"
    "printed_token_names_known tab (trait_path_item_tokens attrs v p gs bs ws ms)" "list_all (source_token_valid tab) rest"
proof -
  obtain fuel head body named generics after_bounds clause args where parsed:
    "n = Suc fuel" "read_attrs n ts = Some (attrs,head)"
    "read_vis head = Some (v,Atom NameTok ''trait'' # body)"
    "read_path tab body = Some (ids,named)"
    "read_generics fuel tab named = Some (params,generics)"
    "read_trait_bounds fuel tab generics = Some (supers,after_bounds)"
    "read_where fuel tab after_bounds = Some (preds,clause)" "take_block clause = Some (args,rest)"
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
  obtain gs where gs: "list_all (bare_generic_valid tab) gs" "map bare_generic_ast gs = params"
    and gen: "list_all (source_token_valid tab) generics"
    using read_source_generic_parameter_header[OF parsed(5) named] by blast
  obtain bs where bs: "list_all (written_bound_valid tab) bs" "map written_bound_ast bs = supers"
    and bounds_source: "list_all (source_token_valid tab) after_bounds"
    using read_source_trait_bounds[OF parsed(6) gen] by blast
  obtain ws where ws: "list_all (where_predicate_valid tab) ws" "map where_predicate_ast ws = preds"
    "printed_token_names_known tab (where_clause_tokens ws)"
    and clause_source: "list_all (source_token_valid tab) clause"
    using read_source_where_clause[OF parsed(7) bounds_source] by blast
  have clause: "clause = Group Curly args # rest" using parsed(8)
    by (cases clause; auto simp: take_block_def split: lexeme.splits delim.splits)
  have args: "source_token_valid tab (Group Curly args)" and rest: "list_all (source_token_valid tab) rest"
    using clause_source unfolding clause by simp_all
  obtain ms where methods: "list_all (\<lambda>m. trait_method_valid tab m \<and> printed_token_names_known tab (trait_method_tokens m)) ms"
    "map trait_method_ast ms = sigs"
    using read_source_trait_methods_forms[OF parsed(9) source_valid_curly[OF args]] by blast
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
  have all: "printed_token_names_known tab (trait_path_item_tokens attrs v p gs bs ws ms)"
    using attrs_known vis_known point path_known bare_generic_header_names[OF gs(1)] trait_bound_tokens_names[OF bs(1)] ws(3) methods_known unfolding trait_path_item_tokens_def trait_path_header_tokens_def
    by (simp add: printed_token_names_known_def source_token_valid_def list_all_append function_prefix_tokens_def token_name_def)
  show thesis by (rule that[OF attrs p(1) valid p(2) methods(2) gs bs ws(1,2) all rest])
qed

end

end
