theory Roundtrip_Printed_Struct_Expr
  imports Roundtrip_Record_Patterns Roundtrip_Projection_Statements Roundtrip_Items Roundtrip_Expression_Path_Images
begin

context begin

datatype printed_struct_field = StructField string sym_id printed_argument

fun struct_field_text where
  "struct_field_text (StructField s i e) = s @ '': '' @ argument_text e"

fun struct_field_tokens where
  "struct_field_tokens (StructField s i e) = Atom NameTok s # ty_sym '':'' # argument_tokens e"

fun struct_field_steps where
  "struct_field_steps (StructField s i e) = 3 + argument_steps e"

fun struct_field_valid where
  "struct_field_valid tab (StructField s i e) =
    (printed_identifier s \<and> decl_name s \<and> symbol tab s = Some i \<and> printed_argument_valid tab e)"

fun struct_field_ast where
  "struct_field_ast (StructField s i e) = (i,argument_ast e)"

lemma struct_field_names:
  assumes "struct_field_valid tab f"
    "case f of StructField s i e \<Rightarrow> printed_token_names_known tab (argument_tokens e)"
  shows "printed_token_names_known tab (struct_field_tokens f)"
  using assms by (cases f; simp add: printed_token_names_known_def ty_sym_def decl_name_def ty_ident_def)

lemma struct_field_text_first:
  assumes "struct_field_valid tab f"
  shows "\<exists>c cs. struct_field_text f = c # cs \<and> \<not> lx_space c"
proof (cases f)
  case (StructField s i e)
  have "printed_identifier s" using assms unfolding StructField by simp
  then obtain c cs where head: "s = c # cs" "\<not> lx_space c"
    by (cases s; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)
  show ?thesis unfolding StructField struct_field_text.simps head(1) using head(2) by auto
qed

private lemma read_printed_struct_field:
  assumes valid: "struct_field_valid tab f" and fuel: "4 * weight (struct_field_tokens f) + 2 \<le> k"
    and boundary: "rest = [] \<or> ty_starts (ty_sym '','') rest"
  shows "field_expr tab (read_expr k tab True 0) (struct_field_tokens f @ rest) = Some (struct_field_ast f,rest)"
proof (cases f)
  case (StructField s i e)
  have good: "decl_name s" "symbol tab s = Some i" "printed_argument_valid tab e" using valid unfolding StructField by simp_all
  have enough: "4 * weight (argument_tokens e) + 2 \<le> k"
    using fuel unfolding StructField struct_field_tokens.simps by (simp add: weight_nil_cons; arith)
  have edge: "operator_boundary 0 rest"
    using boundary by (cases rest; auto simp: ty_sym_def split: lexeme.splits lex_kind.splits)
  have ready: "parses_operand tab 0 (argument_tokens e) (argument_ast e)"
    using good(3) unfolding printed_argument_valid_def by blast
  have expression: "read_expr k tab True 0 (argument_tokens e @ rest) = Some (argument_ast e,rest)"
    by (rule ready[unfolded parses_operand_def, rule_format, OF enough edge])
  show ?thesis unfolding StructField
    by (simp add: field_expr_def good(1,2) expression ty_sym_def del: read_expr.simps)
qed

definition struct_expr_inner where
  "struct_expr_inner fs = delimited_expr_tokens struct_field_tokens fs False"

definition struct_expr_tokens where
  "struct_expr_tokens p fs = plain_type_tokens p @ [Group Curly (struct_expr_inner fs)]"

definition struct_expr_text where
  "struct_expr_text p fs = plain_type_text p @ '' '' @ braces (comma_join (map struct_field_text fs))"

definition struct_expr_steps where
  "struct_expr_steps p fs =
    plain_type_steps p + (if fs = [] then 3 else 5 + comma_list_steps struct_field_steps fs)"

definition struct_expr_ast where
  "struct_expr_ast p fs = expr_node (EStruct (source_path (plain_type_ids p)) [] (map struct_field_ast fs))"

private lemma read_printed_struct_fields:
  assumes fields: "list_all (struct_field_valid tab) fs" and budget: "4 * weight (struct_expr_inner fs) + 2 \<le> k"
  shows "whole (delimited_list (Suc (length (struct_expr_inner fs))) (field_expr tab (read_expr k tab True 0)))
    (struct_expr_inner fs) = Some (map struct_field_ast fs)"
proof -
  have present: "length fs \<le> length (struct_expr_inner fs)"
    unfolding struct_expr_inner_def delimited_expr_tokens_def
  proof (induction fs)
    case Nil
    show ?case by simp
  next
    case (Cons f fs)
    then show ?case by (cases f; cases fs; simp)
  qed
  have count: "length fs \<le> Suc (length (struct_expr_inner fs))" using present by simp
  have nonempty: "struct_field_tokens f \<noteq> []" for f by (cases f; simp)
  have entry: "field_expr tab (read_expr k tab True 0) (struct_field_tokens f @ rest) =
    Some (struct_field_ast f,rest)" if member: "f \<in> set fs" and edge: "rest = [] \<or> ty_starts (ty_sym '','') rest"
    for f rest
  proof -
    have f: "struct_field_valid tab f" using member fields by (simp add: list_all_iff)
    have tok: "struct_field_tokens f \<in> set (map struct_field_tokens fs)" using member by simp
    have sized: "weight (struct_field_tokens f) \<le> weight (struct_expr_inner fs)"
      using weight_join_contains[OF tok, of "ty_sym '',''"] by (simp add: struct_expr_inner_def delimited_expr_tokens_def)
    show ?thesis by (rule read_printed_struct_field[OF f _ edge]; use budget sized in arith)
  qed
  have parse: "delimited_list (Suc (length (struct_expr_inner fs))) (field_expr tab (read_expr k tab True 0))
    (struct_expr_inner fs) = Some (map struct_field_ast fs,[])"
    unfolding struct_expr_inner_def
    by (rule parse_delimited_expr_tokens[OF count[unfolded struct_expr_inner_def] nonempty entry])
  show ?thesis unfolding whole_def by (simp only: parse option.case prod.case list.case)
qed

definition typed_struct_tokens where
  "typed_struct_tokens p gs fs = plain_type_tokens p @ method_type_tokens gs @ [Group Curly (struct_expr_inner fs)]"

definition typed_struct_text where
  "typed_struct_text p gs fs = plain_type_text p @ method_type_text gs @ '' '' @ braces (comma_join (map struct_field_text fs))"

definition typed_struct_steps where
  "typed_struct_steps p gs fs =
    plain_type_steps p + method_type_steps gs + (if fs = [] then 3 else 5 + comma_list_steps struct_field_steps fs)"

definition typed_struct_ast where
  "typed_struct_ast tab p gs fs = expr_node (EStruct (source_path (plain_type_ids p)) (map (type_path_tree_ast tab) gs) (map struct_field_ast fs))"

lemma read_typed_struct_prefix:
  assumes path: "plain_path_valid tab p" and types: "list_all (type_path_tree_valid tab) gs"
    and fields: "list_all (struct_field_valid tab) fs" and budget: "4 * weight (struct_expr_inner fs) + 2 \<le> k"
  shows "read_prefix (Suc k) tab True (typed_struct_tokens p gs fs @ rest) =
    Some (typed_struct_ast tab p gs fs,rest)"
proof -
  let ?input = "typed_struct_tokens p gs fs @ rest"
  let ?stop = "Group Curly (struct_expr_inner fs) # rest"
  let ?args = "method_type_tokens gs @ ?stop"
  have layout: "?args = ?stop \<or> (\<exists>ts. ?args = ty_sym ''::'' # ty_sym ''<'' # ts)"
    by (cases gs; simp add: method_type_tokens_def complete_type_prefix_tokens_def turbofish_prefix_def Let_def)
  have stop: "path_end ?args" and no_panic: "\<not> ty_starts (ty_sym ''!'') ?args"
    using layout by (auto simp: ty_sym_def)
  have parsed: "read_path tab ?input = Some (plain_type_ids p,?args)"
    unfolding typed_struct_tokens_def append_assoc append_Cons append_Nil by (rule read_printed_item_path[OF path stop])
  have fields: "whole (delimited_list (Suc (length (struct_expr_inner fs))) (field_expr tab (read_expr k tab True 0)))
    (struct_expr_inner fs) = Some (map struct_field_ast fs)"
    by (rule read_printed_struct_fields[OF fields budget])
  have budget: "2 * weight (method_type_tokens gs) \<le> ty_fuel ?input"
  proof -
    have "ty_fuel ?input = 2 * Suc (weight ?input)" by (simp add: weight_def ty_fuel_def)
    then show ?thesis by (simp add: typed_struct_tokens_def; arith)
  qed
  have ready: "generic_args (ty_fuel ?input) tab ?args = Some (map (type_path_tree_ast tab) gs,?stop)"
    by (rule read_group_type_arguments[OF types budget, where d=Curly]; blast)
  have succeeds: "source_path_expression_reader (ty_fuel ?input) tab True (read_expr k tab True 0) ?input =
      Some (typed_struct_ast tab p gs fs,rest)"
    by (simp add: source_path_expression_reader_def parsed ready fields typed_struct_ast_def)
  show ?thesis
  proof (cases p)
    case (PlainRelative ns)
    obtain s i more where ns: "ns = (s,i) # more" using path unfolding PlainRelative by (cases ns; auto)
    have ident: "ty_ident s" using path unfolding PlainRelative ns by (simp add: written_path_names_def)
    let ?tail = "(if more = [] then [] else ty_sym ''::'' # written_path_tokens more) @ ?args"
    have input: "?input = Atom NameTok s # ?tail" by (simp add: PlainRelative ns typed_struct_tokens_def)
    have safe: "\<not> ty_starts (ty_sym ''!'') ?tail" using no_panic by (cases more; simp add: ty_sym_def)
    show ?thesis unfolding input
      by (rule generic_path_prefix_atom[OF succeeds[unfolded input]]; simp add: ident safe)
  next
    case (PlainAbsolute i ns)
    have input: "?input = Atom PunctTok ''::'' # written_path_tokens ns @ ?args"
      unfolding PlainAbsolute typed_struct_tokens_def by (simp add: ty_sym_def)
    show ?thesis unfolding input
      by (rule generic_path_prefix_atom[OF succeeds[unfolded input]]; simp)
  qed
qed

lemma read_printed_struct_prefix:
  assumes path: "plain_path_valid tab p" and fields: "list_all (struct_field_valid tab) fs"
    and budget: "4 * weight (struct_expr_inner fs) + 2 \<le> k"
  shows "read_prefix (Suc k) tab True (struct_expr_tokens p fs @ rest) =
    Some (struct_expr_ast p fs,rest)"
  using read_typed_struct_prefix[OF path _ fields budget, where gs="[]" and rest=rest]
  by (simp add: typed_struct_tokens_def struct_expr_tokens_def method_type_tokens_def
       typed_struct_ast_def struct_expr_ast_def)

private lemma struct_field_piece:
  assumes "struct_field_valid tab f"
  shows "piece_valid_before (CHR '' '') struct_field_steps struct_field_text struct_field_tokens f"
proof (cases f)
  case (StructField s i e)
  have name: "printed_identifier s" and e: "printed_argument_valid tab e" using assms unfolding StructField by simp_all
  obtain c cs where start: "argument_text e = c # cs" "\<not> lx_space c"
    using e unfolding printed_argument_valid_def by (cases "argument_text e"; auto)
  have lex: "scans_as (argument_steps e) (argument_text e) (argument_tokens e)"
    using e unfolding printed_argument_valid_def by blast
  have scan: "scans_as (struct_field_steps f) (struct_field_text f) (struct_field_tokens f)"
    unfolding StructField struct_field_steps.simps struct_field_text.simps struct_field_tokens.simps
    by (rule scan_printed_pattern_field[OF name start lex])
  have lex: "lexes_piece_before (CHR '' '') (struct_field_steps f) (struct_field_text f) (struct_field_tokens f)"
    unfolding lexes_piece_before_def by (intro allI impI; rule scans[OF scan]; blast)
  show ?thesis using lex struct_field_text_first[OF assms] unfolding piece_valid_before_def by blast
qed

private lemma struct_expr_content_start:
  assumes fields: "list_all (struct_field_valid tab) fs" and nonempty: "fs \<noteq> []"
  shows "\<exists>c cs. comma_join (map struct_field_text fs) = c # cs \<and> \<not> lx_space c"
proof -
  obtain f more where fs: "fs = f # more" using nonempty by (cases fs; auto)
  have f: "struct_field_valid tab f" using fields unfolding fs by simp
  obtain h hs where field_front: "struct_field_text f = h # hs" "\<not> lx_space h"
    using struct_field_text_first[OF f] by blast
  show ?thesis using field_front(2) unfolding fs by (cases more; auto simp: field_front(1) comma_join_def)
qed

lemma scan_typed_struct_expr:
  assumes path: "plain_path_valid tab p" and types: "list_all (type_path_tree_valid tab) gs"
    and fields: "list_all (struct_field_valid tab) fs"
  shows "scans_as (typed_struct_steps p gs fs) (typed_struct_text p gs fs) (typed_struct_tokens p gs fs)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n :: nat and c :: char and rest :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
  assume "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  let ?content = "comma_join (map struct_field_text fs)"
  let ?cost = "if fs = [] then 2 else comma_list_steps struct_field_steps fs + 4"
  let ?stack = "rev (method_type_tokens gs) @ rev (plain_type_tokens p) @ a"
  let ?tail = "braces ?content @ c # rest"
  let ?k = "Suc (?cost + n)"
  have head: "lx_scan (plain_type_steps p + method_type_steps gs + ?k)
      ((plain_type_text p @ method_type_text gs) @ CHR '' '' # ?tail) a st =
      lx_scan ?k (CHR '' '' # ?tail) ?stack st"
  proof (cases "gs = []")
    case True
    show ?thesis using scan_printed_item_path[OF path, of "CHR '' ''" ?k ?tail a st]
      by (simp add: True method_type_text_def method_type_tokens_def method_type_steps_def)
  next
    case False
    have m: "generic_path_member_valid tab None" by (simp add: generic_path_member_valid_def)
    have sep: "postfix_end_char (CHR '' '')" by (simp add: postfix_end_char_def)
    show ?thesis using scan_generic_path_at[OF path types False m sep, of ?k ?tail a st]
      by (simp add: generic_path_value_steps_def generic_path_value_text_def generic_path_value_tokens_def
          generic_path_member_steps_def generic_path_member_text_def generic_path_member_tokens_def
          method_type_text_def method_type_steps_def method_type_tokens_def False)
  qed
  have start: "fs \<noteq> [] \<Longrightarrow> \<exists>c cs. ?content = c # cs \<and> \<not> lx_space c"
    by (rule struct_expr_content_start[OF fields])
  have content_empty: "(?content = []) = (fs = [])"
    using start by (cases fs; auto simp: comma_join_def)
  obtain x xs where braces: "braces ?content = x # xs" "\<not> lx_space x"
    by (cases "?content = []"; simp add: braces_def lx_space_def)
  have gap: "lx_scan (Suc (?cost + n)) (CHR '' '' # ?tail) ?stack st =
      lx_scan (?cost + n) ?tail ?stack st"
    unfolding braces(1) by (simp only: append_Cons scan_space[OF braces(2)])
  have pieces: "list_all (piece_valid_before (CHR '' '') struct_field_steps struct_field_text struct_field_tokens) fs"
    using fields by (auto simp: list_all_iff intro: struct_field_piece)
  have group: "lx_scan (?cost + n) ?tail ?stack st =
      lx_scan n (c # rest) (Group Curly (struct_expr_inner fs) # ?stack) st"
    unfolding content_empty[symmetric]
  proof (rule scan_braced_items)
    show "?content = [] \<Longrightarrow> struct_expr_inner fs = []"
      by (simp add: content_empty struct_expr_inner_def delimited_expr_tokens_def)
    show "?content \<noteq> [] \<Longrightarrow> \<exists>c cs. ?content = c # cs \<and> \<not> lx_space c"
      using start content_empty by blast
    show "lx_scan (comma_list_steps struct_field_steps fs + q) (?content @ CHR '' '' # s) b stack =
        lx_scan q (CHR '' '' # s) (rev (struct_expr_inner fs) @ b) stack" for q s b stack
      using scan_comma_list_before[OF pieces, of q s b stack]
      unfolding struct_expr_inner_def delimited_expr_tokens_def by (simp only: simp_thms if_False append_Nil2)
  qed
  have fuel: "typed_struct_steps p gs fs + n = plain_type_steps p + method_type_steps gs + Suc (?cost + n)"
    unfolding typed_struct_steps_def by (cases fs; simp)
  show "lx_scan (typed_struct_steps p gs fs + n) (typed_struct_text p gs fs @ c # rest) a st =
      lx_scan n (c # rest) (rev (typed_struct_tokens p gs fs) @ a) st"
    using trans[OF head trans[OF gap group]]
    by (simp only: fuel typed_struct_text_def typed_struct_tokens_def append_assoc append_Cons append_Nil rev_append rev.simps)
qed

lemma scan_printed_struct_expr:
  assumes path: "plain_path_valid tab p" and fields: "list_all (struct_field_valid tab) fs"
  shows "scans_as (struct_expr_steps p fs) (struct_expr_text p fs) (struct_expr_tokens p fs)"
  using scan_typed_struct_expr[OF path _ fields, where gs="[]"]
  by (simp add: typed_struct_steps_def typed_struct_text_def typed_struct_tokens_def
        struct_expr_steps_def struct_expr_text_def struct_expr_tokens_def
        method_type_steps_def method_type_text_def method_type_tokens_def)

lemma print_typed_struct_expr:
  assumes path: "plain_path_valid tab p" and types: "list_all (type_path_tree_valid tab) gs"
    and fields: "list_all (struct_field_valid tab) fs"
  shows "expression_text tab q (typed_struct_ast tab p gs fs) = parenthesize q 0 (typed_struct_text p gs fs)"
proof -
  have path_text: "path_text tab (plain_type_ids p) = plain_type_text p"
    by (rule print_item_path[OF path])
  have field: "(\<lambda>(n,e). name_text tab n @ '': '' @ expression_text tab 0 e) (struct_field_ast f) = struct_field_text f"
    if member: "f \<in> set fs" for f
  proof (cases f)
    case (StructField s i e)
    have "struct_field_valid tab f" using fields member by (simp add: list_all_iff)
    then have name: "symbol tab s = Some i" and e: "printed_argument_valid tab e" unfolding StructField by simp_all
    have print: "expression_text tab 0 (argument_ast e) = argument_text e"
      using e unfolding printed_argument_valid_def by blast
    show ?thesis unfolding StructField by (simp add: printed_name[OF name] print)
  qed
  have fields: "map (\<lambda>(n,s). name_text tab n @ '': '' @ s)
       (map (map_prod id (expression_text tab 0)) (map struct_field_ast fs)) = map struct_field_text fs"
    unfolding map_map
  proof (rule map_cong[OF refl])
    fix f assume member: "f \<in> set fs"
    show "((\<lambda>(n,s). name_text tab n @ '': '' @ s) \<circ>
        (map_prod id (expression_text tab 0) \<circ> struct_field_ast)) f = struct_field_text f"
      using field[OF member] by (cases "struct_field_ast f"; simp add: comp_def)
  qed
  show ?thesis
    by (simp only: typed_struct_ast_def typed_struct_text_def expr_node_def expression_text.simps expression_kind_text.simps
        path_ref.sel path_text print_method_types[OF types] fields)
qed

lemma print_struct_expr:
  assumes path: "plain_path_valid tab p" and fields: "list_all (struct_field_valid tab) fs"
  shows "expression_text tab 0 (struct_expr_ast p fs) = struct_expr_text p fs"
  using print_typed_struct_expr[OF path _ fields, where gs="[]" and q=0]
  by (simp add: typed_struct_ast_def struct_expr_ast_def typed_struct_text_def struct_expr_text_def
       method_type_text_def parenthesize_def)

lemma struct_expr_width:
  assumes path: "plain_path_valid tab p" and fields: "list_all (struct_field_valid tab) fs"
  shows "struct_expr_steps p fs \<le> length (struct_expr_text p fs)"
proof -
  have path_width: "plain_type_steps p \<le> length (plain_type_text p)"
    by (rule printed_item_path_steps[OF path])
  have pieces: "list_all (\<lambda>x. struct_field_steps x \<le> length (struct_field_text x)) fs"
    unfolding list_all_iff
  proof (intro ballI)
    fix f assume "f \<in> set fs"
    then have f: "struct_field_valid tab f" using fields by (simp add: list_all_iff)
    show "struct_field_steps f \<le> length (struct_field_text f)"
    proof (cases f)
      case (StructField s i e)
      have e: "printed_argument_valid tab e" and name: "printed_identifier s" using f unfolding StructField by simp_all
      have s: "1 \<le> length s" using name by (cases s; simp add: printed_identifier_def simple_identifier_def)
      have width: "argument_steps e \<le> length (argument_text e)"
        using e unfolding printed_argument_valid_def by blast
      show ?thesis using s width unfolding StructField struct_field_steps.simps struct_field_text.simps
        by (simp; arith)
    qed
  qed
  have count: "comma_list_steps struct_field_steps fs \<le> length (comma_join (map struct_field_text fs))"
    by (rule comma_list_fuel[OF pieces])
  have nonempty: "comma_join (map struct_field_text fs) \<noteq> []" if nonempty_fields: "fs \<noteq> []"
  proof -
    obtain c cs where "comma_join (map struct_field_text fs) = c # cs"
      using struct_expr_content_start[OF fields nonempty_fields] by blast
    then show ?thesis by simp
  qed
  show ?thesis using path_width count nonempty
    by (cases fs; simp add: struct_expr_steps_def struct_expr_text_def braces_def comma_join_def; arith)
qed

lemma typed_struct_width:
  assumes path: "plain_path_valid tab p" and types: "list_all (type_path_tree_valid tab) gs"
    and fields: "list_all (struct_field_valid tab) fs"
  shows "typed_struct_steps p gs fs \<le> length (typed_struct_text p gs fs)"
  using struct_expr_width[OF path fields] method_type_width[OF types]
  unfolding typed_struct_steps_def typed_struct_text_def struct_expr_steps_def struct_expr_text_def
    length_append by arith

private lemma struct_expr_token_front:
  assumes "plain_path_valid tab p"
  obtains t more where "struct_expr_tokens p fs = t # more"
    "t = ty_sym ''::'' \<or> (\<exists>s. t = Atom NameTok s \<and> ty_ident s)"
proof (cases p)
  case (PlainRelative ns)
  then obtain s i rest where ns: "ns = (s,i) # rest" using assms by (cases ns; auto)
  have word: "ty_ident s" using assms unfolding PlainRelative ns by (simp add: written_path_names_def)
  show thesis by (rule that[of "Atom NameTok s"]; use word in \<open>simp_all add: struct_expr_tokens_def PlainRelative ns\<close>)
next
  case (PlainAbsolute root ns)
  show thesis by (rule that[of "ty_sym ''::''"]; simp_all add: struct_expr_tokens_def PlainAbsolute)
qed

lemma struct_expr_statement_tokens:
  assumes "plain_path_valid tab p"
  shows "expression_tail_tokens (struct_expr_tokens p fs)"
proof -
  obtain t more where front: "struct_expr_tokens p fs = t # more"
    "t = ty_sym ''::'' \<or> (\<exists>s. t = Atom NameTok s \<and> ty_ident s)"
    by (rule struct_expr_token_front[OF assms])
  show ?thesis using front by (auto simp: expression_tail_tokens_def ty_sym_def ty_ident_def)
qed

lemma read_printed_struct_statement_before:
  assumes path: "plain_path_valid tab p" and fields: "list_all (struct_field_valid tab) fs"
    and fuel: "4 * weight (struct_expr_tokens p fs) + 2 \<le> n"
    and boundary: "stopped_suffix 0 rest"
  shows "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) (struct_expr_tokens p fs @ rest) =
    Some (struct_expr_ast p fs,rest)"
proof -
  obtain k where n: "n = Suc k" using fuel by (cases n; auto)
  have mass: "weight (struct_expr_tokens p fs) = weight (plain_type_tokens p) + (1 + weight (struct_expr_inner fs))"
    unfolding struct_expr_tokens_def
    by (simp only: weight_append weight_nil_cons group_token_count)
  have cost: "4 * weight (struct_expr_inner fs) + 2 \<le> k"
    using fuel unfolding n mass by arith
  have prefix: "read_prefix n tab True (struct_expr_tokens p fs @ rest) =
      Some (struct_expr_ast p fs,rest)"
    unfolding n by (rule read_printed_struct_prefix[OF path fields cost])
  obtain t more where front: "struct_expr_tokens p fs = t # more"
    "t = ty_sym ''::'' \<or> (\<exists>s. t = Atom NameTok s \<and> ty_ident s)"
    by (rule struct_expr_token_front[OF path])
  have head: "\<not> starts_block_expression (struct_expr_tokens p fs @ rest)"
    using front by (auto simp: ty_sym_def ty_ident_def)
  have ending: "read_suffix n tab True 0 (struct_expr_ast p fs) rest = Some (struct_expr_ast p fs,rest)"
    unfolding n by (rule stopped_read_suffix[OF boundary])
  show ?thesis unfolding read_statement_expr_def
    by (simp only: prefix Option.bind.simps prod.case head simp_thms if_False ending)
qed

lemma struct_expr_text_first:
  assumes "plain_path_valid tab p"
  shows "struct_expr_text p fs \<noteq> []" "\<not> lx_space (hd (struct_expr_text p fs))"
proof -
  obtain c cs where form: "plain_type_text p = c # cs" "\<not> lx_space c"
    using printed_item_path_starts[OF assms] by blast
  show "struct_expr_text p fs \<noteq> []" "\<not> lx_space (hd (struct_expr_text p fs))"
    using form by (simp_all add: struct_expr_text_def)
qed

lemma printed_struct_expr_tail_valid:
  assumes path: "plain_path_valid tab p" and fields: "list_all (struct_field_valid tab) fs"
  shows "printed_block_valid tab (printed_expression_tail (struct_expr_ast p fs)
    (struct_expr_text p fs) (struct_expr_tokens p fs) (struct_expr_steps p fs))"
proof -
  let ?ts = "struct_expr_tokens p fs"
  have start: "struct_expr_text p fs \<noteq> []" "\<not> lx_space (hd (struct_expr_text p fs))"
    by (rule struct_expr_text_first[OF path])+
  have read: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ?ts =
      Some (struct_expr_ast p fs,[])" if limit: "4 * weight ?ts + 2 \<le> n" for n
  proof -
    have stop: "stopped_suffix 0 []" by simp
    show ?thesis using read_printed_struct_statement_before[OF path fields limit stop] by simp
  qed
  show ?thesis
    by (rule printed_expression_tail_valid[OF print_struct_expr[OF path fields] scan_printed_struct_expr[OF path fields]
         struct_expr_width[OF path fields] start struct_expr_statement_tokens[OF path] read])
qed


lemma prepend_printed_struct_statement:
  assumes path: "plain_path_valid tab p" and fields: "list_all (struct_field_valid tab) fs"
    and following: "printed_block_valid tab f"
  shows "printed_block_valid tab (prepend_statement_fragment (SExpr (struct_expr_ast p fs) True)
    (struct_expr_text p fs) (struct_expr_tokens p fs) (struct_expr_steps p fs) f)"
proof -
  let ?e = "struct_expr_ast p fs"
  let ?ts = "struct_expr_tokens p fs"
  have print: "statement_text tab (SExpr ?e True) = struct_expr_text p fs @ '';''"
    using print_struct_expr[OF path fields] by simp
  have replay: "read_rust_block (Suc n) tab (?ts @ ty_sym '';'' # after) =
      Some (Body (SExpr ?e True # ss) tail)"
    if fuel: "4 * weight ?ts + 2 \<le> n"
      and after: "read_rust_block n tab after = Some (Body ss tail)" for n after ss tail
  proof -
    have boundary: "stopped_suffix 0 (ty_sym '';'' # after)"
      by (simp add: ty_sym_def assignment_tokens_def read_operator_def operators_code)
    show ?thesis
      by (rule read_expression_statement_at_semicolon[OF
          read_printed_struct_statement_before[OF path fields fuel boundary] struct_expr_statement_tokens[OF path] after])
  qed
  have start: "struct_expr_text p fs \<noteq> []" "\<not> lx_space (hd (struct_expr_text p fs))"
    by (rule struct_expr_text_first[OF path])+
  show ?thesis by (rule prepend_statement_fragment_valid[OF print start
        struct_expr_width[OF path fields] scan_printed_struct_expr[OF path fields] replay following])
qed

end
end
