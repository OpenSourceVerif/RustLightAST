theory Roundtrip_Printed_Generic_Path_Values
  imports Roundtrip_Printed_Expression_Arguments Roundtrip_Type_Arguments Roundtrip_Items Roundtrip_Postfix_Programs
begin

context begin

definition generic_path_member_tokens where
  "generic_path_member_tokens m =
     (case m of None \<Rightarrow> [] | Some (s,i) \<Rightarrow> [ty_sym ''::'', Atom NameTok s])"

definition generic_path_member_text where
  "generic_path_member_text m =
     (case m of None \<Rightarrow> [] | Some (s,i) \<Rightarrow> ''::'' @ s)"

definition generic_path_member_steps :: "(string \<times> sym_id) option \<Rightarrow> nat" where
  "generic_path_member_steps m = (if m = None then 0 else 2)"

definition generic_path_value_tokens where
  "generic_path_value_tokens p fs member =
    plain_type_tokens p @ complete_type_prefix_tokens (path_type_arguments fs) @ generic_path_member_tokens member"

definition generic_path_value_text where
  "generic_path_value_text p fs member =
    plain_type_text p @ complete_type_prefix_text (path_type_arguments fs) @ generic_path_member_text member"

definition generic_path_value_steps where
  "generic_path_value_steps p fs member =
    plain_type_steps p + complete_type_prefix_steps (path_type_arguments fs) + generic_path_member_steps member"

definition generic_path_value_ast where
  "generic_path_value_ast tab p fs member =
    (let rf = source_path (plain_type_ids p); ts = map (type_path_tree_ast tab) fs in
      expr_node (case member of None \<Rightarrow> EPath rf ts | Some (s,i) \<Rightarrow> EAssocPath rf ts i))"

definition generic_path_member_valid where
  "generic_path_member_valid tab m = (case m of None \<Rightarrow> True | Some (s,i) \<Rightarrow> item_name_valid tab s i)"

lemma generic_path_value_print:
  assumes p: "plain_path_valid tab p" and fs: "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
    and member: "generic_path_member_valid tab m"
  shows "expression_text tab context (generic_path_value_ast tab p fs m) = generic_path_value_text p fs m"
proof -
  have printed: "map (type_text tab) (map (type_path_tree_ast tab) fs) =
      map complete_type_prefix_text (map type_path_tree_prefix fs)"
    using fs(1) by (auto simp: list_all_iff map_map intro!: map_cong print_type_path_tree)
  have turbofish: "turbofish tab (map (type_path_tree_ast tab) fs) =
      complete_type_prefix_text (path_type_arguments fs)"
    unfolding turbofish_def using fs(2)
    by (simp add: printed[unfolded map_map] print_turbofish_prefix)
  show ?thesis using member
    unfolding generic_path_value_ast_def generic_path_value_text_def generic_path_member_valid_def
      generic_path_member_text_def
    by (cases m; auto simp: expr_node_def assoc_path_text_def print_item_path[OF p] turbofish
        item_name_valid_def printed_name split: prod.splits)
qed

lemma generic_path_prefix_atom:
  assumes read: "source_path_expression_reader (ty_fuel (Atom k s # ts)) tab True (read_expr n tab True 0)
      (Atom k s # ts) = Some (e,rest)"
    and head: "(k = NameTok \<and> ty_ident s \<and> \<not> ty_starts (ty_sym ''!'') ts) \<or> (k = PunctTok \<and> s = ''::'')"
  shows "read_prefix (Suc n) tab True (Atom k s # ts) = Some (e,rest)"
  using head
  apply (subst read_prefix.simps(2))
  apply (simp only: Let_def list.case lexeme.case)
  apply (fold source_path_expression_reader_def)
  using read by (cases k; auto simp: read_lit_def ty_ident_def del: read_prefix.simps read_expr.simps)

lemma read_generic_path_value_at:
  assumes p: "plain_path_valid tab p" and args: "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
    and m: "generic_path_member_valid tab m"
    and edge: "atomic_prefix_boundary rest"
  shows "read_prefix (Suc n) tab True (generic_path_value_tokens p fs m @ rest) =
    Some (generic_path_value_ast tab p fs m,rest)"
proof -
  let ?args = "path_type_arguments fs"
  let ?generic = "complete_type_prefix_tokens ?args"
  let ?member = "generic_path_member_tokens m"
  let ?tail = "?member @ rest"
  let ?input = "generic_path_value_tokens p fs m @ rest"
  have shape: "\<exists>ts. ?generic = ty_sym ''::'' # ty_sym ''<'' # ts"
    by (simp add: complete_type_prefix_tokens_def turbofish_prefix_def Let_def)
  then obtain ts where layout: "?generic = ty_sym ''::'' # ty_sym ''<'' # ts" by blast
  have stop: "path_end (?generic @ ?tail)" unfolding layout by (simp add: ty_sym_def)
  have path: "read_path tab ?input = Some (plain_type_ids p, ?generic @ ?tail)"
    unfolding generic_path_value_tokens_def append_assoc by (rule read_printed_item_path[OF p stop])
  have fuel: "list_all (\<lambda>f. type_path_tree_depth f \<le> ty_fuel ?input) fs"
  proof (unfold list_all_iff, intro ballI)
    fix f assume f: "f \<in> set fs"
    have valid: "type_path_tree_valid tab f" using args(1) f unfolding list_all_iff by blast
    have depth: "type_path_tree_depth f \<le> 2 * weight ?generic"
      by (rule turbofish_argument_depth[OF f valid])
    have bound: "2 * weight ?generic \<le> ty_fuel ?input"
    proof -
      have "ty_fuel ?input = 2 * Suc (weight ?input)" unfolding weight_def ty_fuel_def by simp
      then show ?thesis by (simp add: generic_path_value_tokens_def weight_append; arith)
    qed
    show "type_path_tree_depth f \<le> ty_fuel ?input" by (rule order_trans[OF depth bound])
  qed
  have generic: "generic_args (ty_fuel ?input) tab (?generic @ ?tail) =
      Some (map (type_path_tree_ast tab) fs,?tail)"
    by (rule read_printed_turbofish[OF args(1) fuel])
  have stop: "\<not> ty_starts (ty_sym ''::'') rest"
      "\<And>inside tail. rest \<noteq> Group Curly inside # tail"
    using atomic_prefix_boundary_cases[OF edge]
    by (auto simp: ty_sym_def assignment_tokens_def read_operator_def operators_code)+
  have succeeds: "source_path_expression_reader (ty_fuel ?input) tab True (read_expr n tab True 0) ?input =
      Some (generic_path_value_ast tab p fs m,rest)"
    unfolding source_path_expression_reader_def path generic Option.bind.simps prod.case
    using stop args(2) m
    by (cases m; auto simp: generic_path_member_tokens_def generic_path_value_ast_def ty_sym_def
      generic_path_member_valid_def item_name_valid_def make_path_expr_def split: prod.splits list.splits lexeme.splits delim.splits)
  show ?thesis
  proof (cases p)
    case (PlainRelative ns)
    obtain s i tail where ns: "ns = (s,i) # tail" using p unfolding PlainRelative by (cases ns; auto)
    have s: "ty_ident s" using p unfolding PlainRelative ns by (simp add: written_path_names_def)
    have head: "written_path_tokens ns @ ?generic @ ?tail =
        Atom NameTok s # (if tail = [] then ?generic @ ?tail else ty_sym ''::'' # written_path_tokens tail @ ?generic @ ?tail)"
      by (simp add: ns)
    have lack: "\<not> ty_starts (ty_sym ''!'')
        (if tail = [] then ?generic @ ?tail else ty_sym ''::'' # written_path_tokens tail @ ?generic @ ?tail)"
      by (simp add: ty_sym_def layout)
    show ?thesis
      using generic_path_prefix_atom[OF succeeds[unfolded generic_path_value_tokens_def append_assoc PlainRelative plain_type_tokens.simps head]] lack s
      unfolding generic_path_value_tokens_def append_assoc PlainRelative plain_type_tokens.simps head by blast
  next
    case (PlainAbsolute r ns)
    then show ?thesis
      using generic_path_prefix_atom[OF succeeds[unfolded generic_path_value_tokens_def PlainAbsolute plain_type_tokens.simps append_Cons ty_sym_def]]
      unfolding generic_path_value_tokens_def PlainAbsolute plain_type_tokens.simps append_Cons ty_sym_def by simp
  qed
qed


lemma read_generic_path_value_prefix:
  assumes p: "plain_path_valid tab p" and args: "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
    and m: "generic_path_member_valid tab m"
    and edge: "rest = [] \<or> (\<exists>after. rest = ty_sym '';'' # after \<or> rest = ty_sym '','' # after)"
  shows "read_prefix (Suc n) tab True (generic_path_value_tokens p fs m @ rest) =
    Some (generic_path_value_ast tab p fs m,rest)"
  by (rule read_generic_path_value_at[OF p args m]; use edge in
    \<open>auto simp: atomic_prefix_boundary_def operand_prefix_boundary_def ty_sym_def\<close>)

private lemma scan_generic_path_member:
  assumes valid: "generic_path_member_valid tab m"
    and edge: "postfix_end_char c"
  shows "lx_scan (generic_path_member_steps m + n) (generic_path_member_text m @ c # rest) a st =
      lx_scan n (c # rest) (rev (generic_path_member_tokens m) @ a) st"
proof (cases m)
  case None
  then show ?thesis
    by (simp add: generic_path_member_steps_def generic_path_member_text_def generic_path_member_tokens_def del: lx_scan.simps)
next
  case (Some member)
  obtain s i where member: "member = (s,i)" by (cases member; blast)
  have ident: "printed_identifier s" using valid unfolding Some member generic_path_member_valid_def item_name_valid_def by simp
  have punctuation: "lx_scan (Suc k) (''::'' @ ts) acc frames = lx_scan k ts (ty_sym ''::'' # acc) frames" for k ts acc frames
    by (cases ts; subst lx_scan.simps;
        simp add: lx_space_def lx_next_def lx_name_start_def lx_digit_def lx_punctuation_def lx_delim_def
          spelling_view_def Let_def ty_sym_def del: lx_scan.simps)
  have ident_scan: "lx_scan (Suc n) (s @ c # rest) (ty_sym ''::'' # a) st =
      lx_scan n (c # rest) (Atom NameTok s # ty_sym ''::'' # a) st"
    using scan_identifier_before_postfix[OF ident, of c n rest "ty_sym ''::'' # a" st] edge unfolding postfix_end_char_def by blast
  have fuel: "2 + n = Suc (Suc n)" by simp
  show ?thesis using trans[OF punctuation ident_scan]
    unfolding Some member generic_path_member_steps_def generic_path_member_text_def generic_path_member_tokens_def
    by (simp only: option.simps prod.case option.distinct if_False fuel rev.simps append_Cons append_Nil)
qed

lemma scan_generic_path_at:
  assumes p: "plain_path_valid tab p" and fs: "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
    and m: "generic_path_member_valid tab m"
    and edge: "postfix_end_char c"
  shows "lx_scan (generic_path_value_steps p fs m + n) (generic_path_value_text p fs m @ c # rest) a st =
      lx_scan n (c # rest) (rev (generic_path_value_tokens p fs m) @ a) st"
proof -
  let ?f = "path_type_arguments fs"
  let ?tail = "generic_path_member_text m @ c # rest"
  let ?cost = "generic_path_member_steps m + n"
  let ?k = "complete_type_prefix_steps ?f + ?cost"
  let ?after = "rev (plain_type_tokens p) @ a"
  let ?acc = "rev (complete_type_prefix_tokens ?f) @ ?after"
  obtain t ts where tube: "complete_type_prefix_text ?f @ ?tail = t # ts" and t: "t = CHR '':''"
    unfolding complete_type_prefix_text_def turbofish_prefix_def Let_def
    by (auto intro: exI)
  have first: "lx_scan (plain_type_steps p + ?k) (plain_type_text p @ complete_type_prefix_text ?f @ ?tail) a st =
      lx_scan ?k (complete_type_prefix_text ?f @ ?tail) ?after st"
    unfolding tube t by (rule scan_printed_item_path[OF p]; simp)
  obtain d ds where tail: "?tail = d # ds" and sep: "d \<noteq> CHR ''>''" "d \<noteq> CHR ''=''"
    using edge by (cases m; auto simp: generic_path_member_text_def postfix_end_char_def split: prod.splits)
  have pieces: "list_all type_prefix_lexes (map type_path_tree_prefix fs)"
    "list_all type_prefix_has_start (map type_path_tree_prefix fs)"
    using fs(1) type_path_tree_lexes by (auto simp: list_all_iff)
  have middle: "lx_scan ?k (complete_type_prefix_text ?f @ ?tail) ?after st = lx_scan ?cost ?tail ?acc st"
    unfolding tail by (rule scan_type_prefix_at_boundary[OF turbofish_prefix_lexes[OF pieces] _ sep]; use fs(2) in \<open>simp add: turbofish_prefix_def Let_def\<close>)
  have last: "lx_scan ?cost ?tail ?acc st = lx_scan n (c # rest) (rev (generic_path_member_tokens m) @ ?acc) st"
    by (rule scan_generic_path_member[OF m edge])
  show "lx_scan (generic_path_value_steps p fs m + n) (generic_path_value_text p fs m @ c # rest) a st =
      lx_scan n (c # rest) (rev (generic_path_value_tokens p fs m) @ a) st"
    using trans[OF first trans[OF middle last]]
    by (simp only: generic_path_value_steps_def generic_path_value_text_def generic_path_value_tokens_def
      append_assoc rev_append add.assoc)
qed

lemma generic_path_value_scans:
  assumes p: "plain_path_valid tab p" and fs: "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
    and m: "generic_path_member_valid tab m"
  shows "scans_as (generic_path_value_steps p fs m) (generic_path_value_text p fs m) (generic_path_value_tokens p fs m)"
  unfolding scans_as_def
  by (intro allI impI; rule scan_generic_path_at[OF p fs m]; auto simp: postfix_end_char_def)

lemma read_generic_path_value_statement_expr:
  assumes p: "plain_path_valid tab p" and fs: "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
    and m: "generic_path_member_valid tab m"
    and edge: "rest = [] \<or> (\<exists>after. rest = ty_sym '';'' # after \<or> rest = ty_sym '','' # after)"
    and fuel: "0 < n"
  shows "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
      (generic_path_value_tokens p fs m @ rest) = Some (generic_path_value_ast tab p fs m,rest)"
proof -
  obtain k where n: "n = Suc k" using fuel by (cases n; auto)
  have stop: "stopped_suffix 0 rest"
    using edge by (auto simp: ty_sym_def assignment_tokens_def read_operator_def operators_code)
  show ?thesis unfolding read_statement_expr_def
    using read_generic_path_value_prefix[OF p fs m edge, of k] stopped_read_suffix[OF stop, of n tab True "generic_path_value_ast tab p fs m"]
    unfolding n by (simp add: generic_path_value_ast_def expr_node_def split: option.splits prod.splits)
qed

lemma generic_path_value_names:
  assumes p: "plain_path_valid tab p" and fs: "list_all (type_path_tree_valid tab) fs"
    and m: "generic_path_member_valid tab m"
  shows "printed_token_names_known tab (generic_path_value_tokens p fs m)"
  using plain_path_tokens_known[OF p] turbofish_path_tree_names[OF fs] m
  by (cases m; auto simp: generic_path_value_tokens_def generic_path_member_tokens_def
      generic_path_member_valid_def printed_token_names_known_def item_name_valid_def decl_name_def ty_ident_def
      list_all_append ty_sym_def split: prod.splits)

lemma generic_path_value_width:
  assumes p: "plain_path_valid tab p" and fs: "list_all (type_path_tree_valid tab) fs"
  shows "generic_path_value_steps p fs m \<le> length (generic_path_value_text p fs m)"
  using printed_item_path_steps[OF p] turbofish_path_tree_width[OF fs]
  by (cases m; auto simp: generic_path_value_steps_def generic_path_value_text_def
      generic_path_member_steps_def generic_path_member_text_def split: prod.splits)


lemma generic_path_value_starts:
  assumes p: "plain_path_valid tab p"
  shows "generic_path_value_text p fs m \<noteq> []" "\<not> lx_space (hd (generic_path_value_text p fs m))"
proof -
  obtain c rest where "plain_type_text p = c # rest" "\<not> lx_space c"
    using printed_item_path_starts[OF p] by blast
  then show "generic_path_value_text p fs m \<noteq> []" "\<not> lx_space (hd (generic_path_value_text p fs m))"
    by (simp_all add: generic_path_value_text_def)
qed

lemma generic_path_value_token_head:
  assumes p: "plain_path_valid tab p"
  shows "expression_tail_tokens (generic_path_value_tokens p fs m)"
proof (cases p)
  case (PlainRelative ns)
  obtain s i tail where ns: "ns = (s,i) # tail" using p unfolding PlainRelative by (cases ns; auto)
  have s: "ty_ident s" using p unfolding PlainRelative ns by (simp add: written_path_names_def)
  show ?thesis using s unfolding generic_path_value_tokens_def PlainRelative ns
    by (simp add: expression_tail_tokens_def ty_ident_def ty_sym_def)
next
  case (PlainAbsolute root ns)
  then show ?thesis by (simp add: expression_tail_tokens_def generic_path_value_tokens_def ty_sym_def)
qed

lemma generic_path_value_no_marker:
  assumes "fs \<noteq> []" and marker: "sep = '';'' \<or> sep = ''=>''"
  shows "ty_sym sep \<notin> set (generic_path_value_tokens p fs m)"
proof -
  have relative: "ty_sym sep \<notin> set (written_path_tokens ns)" for ns
    using marker by (induction ns; auto simp: ty_sym_def)
  have path: "ty_sym sep \<notin> set (plain_type_tokens p)"
    using relative marker by (cases p; auto simp: ty_sym_def)
  have generic: "ty_sym sep \<notin> set (complete_type_prefix_tokens (path_type_arguments fs))"
    by (rule turbofish_path_tree_no_marker[OF assms(1)]; use marker in auto)
  show ?thesis using path generic marker
    by (cases m; auto simp: generic_path_value_tokens_def generic_path_member_tokens_def ty_sym_def split: prod.splits)
qed

lemma generic_path_value_no_semicolon:
  assumes "fs \<noteq> []"
  shows "ty_sym '';'' \<notin> set (generic_path_value_tokens p fs m)"
  by (rule generic_path_value_no_marker[OF assms]; simp)

lemma generic_path_value_tail_valid:
  assumes path: "plain_path_valid tab p" and args: "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
    and member: "generic_path_member_valid tab m"
  shows "printed_block_valid tab (printed_expression_tail (generic_path_value_ast tab p fs m)
    (generic_path_value_text p fs m) (generic_path_value_tokens p fs m) (generic_path_value_steps p fs m))"
proof -
  have parsed: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
      (generic_path_value_tokens p fs m) = Some (generic_path_value_ast tab p fs m,[])"
    if "4 * weight (generic_path_value_tokens p fs m) + 2 \<le> n" for n
    using read_generic_path_value_statement_expr[OF path args member, of "[]" n] that by simp
  show ?thesis
    by (rule printed_expression_tail_valid[OF generic_path_value_print[OF path args member]
        generic_path_value_scans[OF path args member] generic_path_value_width[OF path args(1)]
        generic_path_value_starts[OF path] generic_path_value_token_head[OF path] parsed])
qed


definition generic_path_argument where
  "generic_path_argument tab p fs m =
    \<lparr>argument_ast = generic_path_value_ast tab p fs m,
     argument_text = generic_path_value_text p fs m,
     argument_tokens = generic_path_value_tokens p fs m,
     argument_steps = generic_path_value_steps p fs m\<rparr>"

lemma valid_generic_path_argument:
  assumes p: "plain_path_valid tab p" and fs: "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
    and m: "generic_path_member_valid tab m"
  shows "printed_argument_valid tab (generic_path_argument tab p fs m)"
proof -
  let ?ts = "generic_path_value_tokens p fs m"
  let ?ast = "generic_path_value_ast tab p fs m"
  have parse: "parses_operand tab 0 ?ts ?ast"
    unfolding parses_operand_def
  proof (intro allI impI)
    fix fuel rest
    assume budget: "4 * weight ?ts + 2 \<le> fuel" and edge: "operator_boundary 0 rest"
    obtain k where fuel: "fuel = Suc k" using budget by (cases fuel; auto)
    have k: "0 < k" using budget unfolding fuel by arith
    have prefix: "read_prefix k tab True (?ts @ rest) = Some (?ast,rest)"
      using read_generic_path_value_prefix[OF p fs m zero_binding_boundary[OF edge]] k
      by (cases k; auto)
    show "read_expr fuel tab True 0 (?ts @ rest) = Some (?ast,rest)"
      unfolding fuel by (simp only: read_expr.simps(2) prefix Option.bind.simps prod.case operator_stop[OF edge])
  qed
  show ?thesis
    unfolding generic_path_argument_def printed_argument_valid_def printed_argument.select_convs
    using generic_path_value_print[OF p fs m, of 0] generic_path_value_starts[OF p, of fs m]
      generic_path_value_scans[OF p fs m] generic_path_value_width[OF p fs(1)] parse
      generic_path_value_token_head[OF p, of fs m]
    by (simp add: expression_tail_tokens_def)
qed

end

end
