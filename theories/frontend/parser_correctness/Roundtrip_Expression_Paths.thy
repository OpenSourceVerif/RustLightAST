theory Roundtrip_Expression_Paths
  imports Roundtrip_Type_Forms Roundtrip_Variables Roundtrip_Delimited_Lexer
begin

context begin

private lemma operand_boundary_path_end:
  assumes "atomic_prefix_boundary ts"
  shows "path_end ts"
proof -
  have punct: "path_end (Atom PunctTok s # tail)" if "s \<noteq> ''::''" for s tail
  proof (cases tail)
    case Nil
    then show ?thesis by simp
  next
    case (Cons t ts)
    have "path_end (Atom PunctTok s # t # ts)"
    proof (cases t)
      case (Atom k w)
      show ?thesis using that unfolding Atom by (cases k; simp)
    next
      case (Group d body)
      then show ?thesis by simp
    qed
    then show ?thesis unfolding Cons .

  qed
  from assms show ?thesis
    by (auto simp: atomic_prefix_boundary_def postfix_prefix_boundary_def operand_prefix_boundary_def assignment_tokens_def read_operator_def operators_code ty_sym_def intro: punct)
qed

private lemma operand_boundary_no_generic_args:
  "atomic_prefix_boundary ts \<Longrightarrow> generic_args fuel tab ts = Some ([],ts)"
  by (auto simp: atomic_prefix_boundary_def postfix_prefix_boundary_def operand_prefix_boundary_def generic_args_def ty_sym_def assignment_tokens_def read_operator_def operators_code)

private lemma relative_path_prefix:
  assumes valid: "written_path_names tab ns" and size: "1 < length ns"
    and boundary: "atomic_prefix_boundary rest"
  shows "read_prefix (Suc n) tab True (written_path_tokens ns @ rest) =
     Some (expr_node (EPath (source_path (map snd ns)) []),rest)"
proof -
  obtain s i more where path: "ns = (s,i) # more" and more: "more \<noteq> []"
    using size by (cases ns; auto)
  have head: "ty_ident s" using valid unfolding path written_path_names_def by simp
  have nonempty: "ns \<noteq> []" by (simp add: path)
  have read: "read_path tab (written_path_tokens ns @ rest) = Some (map snd ns,rest)"
    by (rule read_relative_written_path[OF valid nonempty operand_boundary_path_end[OF boundary]])
  let ?input = "written_path_tokens ns @ rest"
  let ?tail = "ty_sym ''::'' # written_path_tokens more @ rest"
  have input: "?input = Atom NameTok s # ?tail"
    by (simp only: path written_path_tokens.simps fst_conv if_not_P[OF more] append_Cons)
  have word: "read_lit (Atom NameTok s) = None" and reserved: "s \<noteq> ''if''" "s \<noteq> ''match''"
    "s \<noteq> ''while''" "s \<noteq> ''loop''" "s \<noteq> ''move''"
    using head by (auto simp: ty_ident_def read_lit_def)
  have panic: "\<not> ty_starts (ty_sym ''!'') ?tail"
    by (simp add: ty_sym_def)
  have ast: "make_path_expr tab (map snd ns) [] = expr_node (EPath (source_path (map snd ns)) [])"
    unfolding path make_path_expr_def using more by (cases more; simp)
  have args: "generic_args (ty_fuel ?input) tab rest = Some ([],rest)"
    by (rule operand_boundary_no_generic_args[OF boundary])
  show ?thesis unfolding input
    apply (subst read_prefix.simps(2))
    apply (simp only: Let_def list.case lexeme.case lex_kind.case word reserved
        panic if_False option.case simp_thms read[unfolded input] args[unfolded input]
        Option.bind.simps prod.case)
    using boundary by (auto simp: atomic_prefix_boundary_def postfix_prefix_boundary_def operand_prefix_boundary_def ty_sym_def ast del: read_prefix.simps read_path.simps)
qed

private lemma absolute_path_prefix:
  assumes valid: "written_path_names tab ns" and nonempty: "ns \<noteq> []"
    and root: "symbol tab [] = Some i" and boundary: "atomic_prefix_boundary rest"
  shows "read_prefix (Suc n) tab True (ty_sym ''::'' # written_path_tokens ns @ rest) =
     Some (expr_node (EPath (source_path (i # map snd ns)) []),rest)"
proof -
  let ?input = "ty_sym ''::'' # written_path_tokens ns @ rest"
  have read: "read_path tab ?input = Some (i # map snd ns,rest)"
    by (rule read_absolute_written_path[OF valid nonempty operand_boundary_path_end[OF boundary] root])
  have args: "generic_args (ty_fuel ?input) tab rest = Some ([],rest)"
    by (rule operand_boundary_no_generic_args[OF boundary])
  have ast: "make_path_expr tab (i # map snd ns) [] = expr_node (EPath (source_path (i # map snd ns)) [])"
    unfolding make_path_expr_def using nonempty by (cases ns; simp)
  have head: "read_lit (Atom PunctTok ''::'') = None"
    by (simp add: read_lit_def)
  have punctuation: "''::'' \<noteq> ''|''" "''::'' \<noteq> ''||''" "''::'' \<noteq> ''<''"
       "''::'' \<noteq> ''<<''" "''::'' \<noteq> ''&''" by simp_all
  have no_unary: "map_of [(''-'', OpNeg), (''!'', OpNot), (''*'', OpDeref)] ''::'' = None" by simp
  show ?thesis
    apply (subst read_prefix.simps(2))
    apply (simp only: ty_sym_def Let_def list.case lexeme.case lex_kind.case head option.case
        punctuation bool.simps if_False no_unary if_True refl read[unfolded ty_sym_def]
        args[unfolded ty_sym_def] Option.bind.simps prod.case list.distinct)
    using boundary by (auto simp: atomic_prefix_boundary_def postfix_prefix_boundary_def operand_prefix_boundary_def ty_sym_def ast del: read_prefix.simps read_path.simps)
qed

lemma read_plain_path_expression:
  assumes "plain_path_valid tab p" "1 < length (plain_type_ids p)" "atomic_prefix_boundary rest"
  shows "read_prefix (Suc n) tab True (plain_type_tokens p @ rest) =
     Some (expr_node (EPath (source_path (plain_type_ids p)) []),rest)"
proof (cases p)
  case (PlainRelative ns)
  have valid: "written_path_names tab ns" and size: "1 < length ns" using assms unfolding PlainRelative by simp_all
  show ?thesis unfolding PlainRelative plain_type_tokens.simps plain_type_ids.simps
    by (rule relative_path_prefix[OF valid size assms(3)])
next
  case (PlainAbsolute root ns)
  have valid: "written_path_names tab ns" "ns \<noteq> []" "symbol tab [] = Some root"
    using assms unfolding PlainAbsolute by simp_all
  show ?thesis unfolding PlainAbsolute plain_type_tokens.simps plain_type_ids.simps append_Cons
    by (rule absolute_path_prefix[OF valid assms(3)])
qed


datatype expression_path =
    RelativeExpressionPath "(string \<times> sym_id)" "(string \<times> sym_id) list"
  | AbsoluteExpressionPath sym_id "(string \<times> sym_id)" "(string \<times> sym_id) list"

fun named_expression_path where
  "named_expression_path (RelativeExpressionPath first more) = PlainRelative (first # more)"
| "named_expression_path (AbsoluteExpressionPath root first more) = PlainAbsolute root (first # more)"

definition expression_path_valid where
  "expression_path_valid tab p =
    (plain_path_valid tab (named_expression_path p) \<and> 1 < length (plain_type_ids (named_expression_path p)))"

abbreviation expression_path_tokens where
  "expression_path_tokens p \<equiv> plain_type_tokens (named_expression_path p)"

abbreviation expression_path_text where
  "expression_path_text p \<equiv> plain_type_text (named_expression_path p)"

abbreviation expression_path_steps where
  "expression_path_steps p \<equiv> plain_type_steps (named_expression_path p)"

abbreviation expression_path_ast where
  "expression_path_ast p \<equiv> expr_node (EPath (source_path (plain_type_ids (named_expression_path p))) [])"

lemma expression_path_nonempty [simp]:
  "expression_path_tokens p \<noteq> []"
  by (cases p; simp)

lemma expression_path_pieces:
  assumes "plain_path_valid tab p" "1 < length (plain_type_ids p)"
  obtains q where "p = named_expression_path q" "expression_path_valid tab q"
proof (cases p)
  case (PlainRelative ns)
  obtain first more where ns: "ns = first # more"
    using assms(1) unfolding PlainRelative by (cases ns; auto)
  show ?thesis by (rule that[of "RelativeExpressionPath first more"]; use assms in \<open>simp_all add: PlainRelative ns expression_path_valid_def\<close>)
next
  case (PlainAbsolute root ns)
  obtain first more where ns: "ns = first # more"
    using assms(1) unfolding PlainAbsolute by (cases ns; auto)
  show ?thesis by (rule that[of "AbsoluteExpressionPath root first more"]; use assms in \<open>simp_all add: PlainAbsolute ns expression_path_valid_def\<close>)
qed

lemma expression_path_first_token:
  assumes "expression_path_valid tab p"
  shows "hd (expression_path_tokens p) = ty_sym ''::'' \<or>
    (\<exists>s. hd (expression_path_tokens p) = Atom NameTok s \<and> ty_ident s)"
proof (cases p)
  case (RelativeExpressionPath first more)
  have "ty_ident (fst first)" using assms unfolding RelativeExpressionPath expression_path_valid_def
    by (cases first; simp add: written_path_names_def)
  then show ?thesis unfolding RelativeExpressionPath by simp
next
  case AbsoluteExpressionPath
  then show ?thesis by simp
qed

lemma expression_path_other_punctuation:
  assumes "s \<noteq> ''::''"
  shows "ty_sym s \<notin> set (expression_path_tokens p)"
proof -
  have "ty_sym s \<notin> set (written_path_tokens xs)" for xs
    using assms by (induction xs; auto simp: ty_sym_def split: if_splits)
  from this[unfolded ty_sym_def] show ?thesis using assms by (cases p; auto simp: ty_sym_def)
qed

lemma read_expression_path_prefix:
  assumes "expression_path_valid tab p" "atomic_prefix_boundary rest"
  shows "read_prefix (Suc n) tab True (expression_path_tokens p @ rest) = Some (expression_path_ast p,rest)"
  using assms unfolding expression_path_valid_def by (blast intro: read_plain_path_expression)

lemma expression_path_output:
  assumes "expression_path_valid tab p"
  shows "expression_text tab prec (expression_path_ast p) = expression_path_text p"
proof (cases p)
  case (RelativeExpressionPath first more)
  have names: "written_path_names tab (first # more)"
    using assms unfolding RelativeExpressionPath expression_path_valid_def by simp
  have rendered: "path_text tab (map snd (first # more)) = text_join ''::'' (map fst (first # more))"
    by (rule print_relative_written_path[OF names])
  show ?thesis unfolding RelativeExpressionPath named_expression_path.simps plain_type_ids.simps
    plain_type_text.simps expr_node_def expression_text.simps expression_kind_text.simps path_ref.sel
    by (simp only: turbofish_def list.distinct refl if_True append_Nil2 rendered)
next
  case (AbsoluteExpressionPath root first more)
  have names: "written_path_names tab (first # more)" "first # more \<noteq> []" "symbol tab [] = Some root"
    using assms unfolding AbsoluteExpressionPath expression_path_valid_def by simp_all
  have rendered: "path_text tab (root # map snd (first # more)) = ''::'' @ text_join ''::'' (map fst (first # more))"
    by (rule print_absolute_written_path[OF names])
  show ?thesis unfolding AbsoluteExpressionPath named_expression_path.simps plain_type_ids.simps
    plain_type_text.simps expr_node_def expression_text.simps expression_kind_text.simps path_ref.sel
    by (simp only: turbofish_def list.distinct refl if_True append_Nil2 rendered)
qed

lemma scan_expression_path:
  assumes "expression_path_valid tab p"
  shows "scans_as (expression_path_steps p) (expression_path_text p) (expression_path_tokens p)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n c rest a st
  assume boundary: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  have stop: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or>
    c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']''" using boundary by blast
  show "lx_scan (expression_path_steps p + n) (expression_path_text p @ c # rest) a st =
      lx_scan n (c # rest) (rev (expression_path_tokens p) @ a) st"
  proof (cases p)
    case (RelativeExpressionPath first more)
    have names: "list_all (\<lambda>n. printed_identifier (fst n)) (first # more)"
      using assms unfolding RelativeExpressionPath expression_path_valid_def by simp
    show ?thesis unfolding RelativeExpressionPath named_expression_path.simps
      plain_type_steps.simps plain_type_text.simps plain_type_tokens.simps
      by (rule scan_relative_path[OF names stop])
  next
    case (AbsoluteExpressionPath root first more)
    have names: "list_all (\<lambda>n. printed_identifier (fst n)) (first # more)"
      using assms unfolding AbsoluteExpressionPath expression_path_valid_def by simp
    show ?thesis unfolding AbsoluteExpressionPath named_expression_path.simps
      plain_type_steps.simps plain_type_text.simps plain_type_tokens.simps
      using scan_absolute_path[OF names stop, of n rest a st] by simp
  qed
qed

lemma expression_path_fuel:
  assumes "expression_path_valid tab p"
  shows "expression_path_steps p \<le> length (expression_path_text p)"
proof (cases p)
  case (RelativeExpressionPath first more)
  have names: "list_all (\<lambda>n. printed_identifier (fst n)) (first # more)"
    using assms unfolding RelativeExpressionPath expression_path_valid_def by simp
  show ?thesis unfolding RelativeExpressionPath named_expression_path.simps plain_type_steps.simps plain_type_text.simps
    by (rule relative_path_fuel[OF names])
next
  case (AbsoluteExpressionPath root first more)
  have names: "list_all (\<lambda>n. printed_identifier (fst n)) (first # more)"
    using assms unfolding AbsoluteExpressionPath expression_path_valid_def by simp
  show ?thesis using relative_path_fuel[OF names] unfolding AbsoluteExpressionPath
    named_expression_path.simps plain_type_steps.simps plain_type_text.simps by simp
qed

lemma expression_path_starts:
  assumes "expression_path_valid tab p"
  shows "\<exists>c cs. expression_path_text p = c # cs \<and> \<not> lx_space c \<and>
      c \<noteq> CHR ''='' \<and> c \<noteq> CHR ''>'' \<and> c \<noteq> CHR ''&''"
proof (cases p)
  case (RelativeExpressionPath first more)
  obtain s i where first: "first = (s,i)" by (cases first)
  have name: "printed_identifier s"
    using assms unfolding RelativeExpressionPath first expression_path_valid_def by simp
  obtain c cs where s: "s = c # cs" and solid: "\<not> lx_space c" and safe: "c \<noteq> CHR ''=''" "c \<noteq> CHR ''>''" "c \<noteq> CHR ''&''"
    using name by (cases s; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)
  show ?thesis using solid safe unfolding RelativeExpressionPath first
    by (cases more; simp add: s)
next
  case AbsoluteExpressionPath
  then show ?thesis by (simp add: lx_space_def)
qed

end

end
