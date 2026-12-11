theory Roundtrip_Variables
  imports Roundtrip_Name_Lexer Roundtrip_Symbols Roundtrip_Suffix_Rules
begin

context begin

definition operand_prefix_boundary where
  "operand_prefix_boundary ts = (ts = [] \<or>
    (\<exists>text rest. ts = Atom PunctTok text # rest \<and> (text = '';'' \<or> text = '','' \<or> read_operator text \<noteq> None \<or> text \<in> assignment_tokens)))"

private lemma expression_name:
  assumes "ty_ident name"
  shows "ty_ident name"
    "name \<noteq> ''if''" "name \<noteq> ''match''" "name \<noteq> ''while''" "name \<noteq> ''loop''"
    "name \<noteq> ''move''" "read_lit (Atom NameTok name) = None"
  using assms by (auto simp: decl_name_def ty_ident_def read_lit_def)

private lemma path_on_operand_boundary:
  assumes id: "ty_ident name" and lookup: "symbol tab name = Some i"
      and boundary: "operand_prefix_boundary ts"
  shows "read_path tab (Atom NameTok name # ts) = Some ([i], ts)"
proof -
  have not_path: "read_operator ''::'' = None" "''::'' \<notin> assignment_tokens" by eval+
  show ?thesis using boundary unfolding operand_prefix_boundary_def
  proof
    assume "ts = []"
    then show ?thesis using id lookup by simp
  next
    assume "\<exists>s rest. ts = Atom PunctTok s # rest \<and> (s = '';'' \<or> s = '','' \<or> read_operator s \<noteq> None \<or> s \<in> assignment_tokens)"
    then obtain s rest where ts: "ts = Atom PunctTok s # rest" and "s = '';'' \<or> s = '','' \<or> read_operator s \<noteq> None \<or> s \<in> assignment_tokens"
      by blast
    then have "s \<noteq> ''::''" using not_path by auto
    then have sep: "s \<noteq> ''::''" .
    show ?thesis
    proof (cases rest)
      case Nil
      then show ?thesis using id lookup unfolding ts by simp
    next
      case (Cons a more)
      show ?thesis
      proof (cases a)
        case (Atom kind word)
        show ?thesis using sep id lookup unfolding ts Cons Atom by (cases kind) simp_all
      next
        case Group
        then show ?thesis using sep id lookup unfolding ts Cons by simp
      qed
    qed
  qed
qed

private lemma no_path_suffix:
  assumes "operand_prefix_boundary ts"
  shows "\<not> ty_starts (ty_sym ''::'') ts" "\<not> ty_starts (ty_sym ''!'') ts"
proof -
  have blocked: "read_operator ''::'' = None" "read_operator ''!'' = None"
    "''::'' \<notin> assignment_tokens" "''!'' \<notin> assignment_tokens" by eval+
  show "\<not> ty_starts (ty_sym ''::'') ts" "\<not> ty_starts (ty_sym ''!'') ts"
    using assms blocked by (auto simp: operand_prefix_boundary_def ty_sym_def)
qed

lemma read_variable_prefix:
  assumes decl: "ty_ident name" and lookup: "symbol tab name = Some i"
      and boundary: "operand_prefix_boundary ts"
  shows "read_prefix (Suc k) tab True (Atom NameTok name # ts) = Some (expr_node (EVar (Raw i)), ts)"
proof -
  have path: "read_path tab (Atom NameTok name # ts) = Some ([i], ts)"
    by (rule path_on_operand_boundary[OF expression_name(1)[OF decl] lookup boundary])
  have more: "generic_args fuel tab ts = Some ([], ts)" for fuel
    by (simp add: generic_args_def no_path_suffix(1)[OF boundary])
  show ?thesis
    apply (subst read_prefix.simps(2))
    apply (simp only: Let_def list.case lexeme.case lex_kind.case expression_name[OF decl]
        no_path_suffix(2)[OF boundary] if_False option.case simp_thms path more Option.bind.simps prod.case)
    using boundary
    by (auto simp: operand_prefix_boundary_def make_path_expr_def del: read_prefix.simps read_path.simps)
qed

end

end
