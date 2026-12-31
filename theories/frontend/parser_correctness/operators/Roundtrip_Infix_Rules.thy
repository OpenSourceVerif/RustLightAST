theory Roundtrip_Infix_Rules
  imports Roundtrip_Suffix_Rules
begin

context begin

datatype infix_form = OrdinaryInfix bop | AssignmentInfix "bop option"

fun infix_spelling where
  "infix_spelling (OrdinaryInfix b) = fst (write_operator b)"
| "infix_spelling (AssignmentInfix None) = ''=''"
| "infix_spelling (AssignmentInfix (Some b)) = fst (write_operator b) @ ''=''"

fun infix_strength where
  "infix_strength (OrdinaryInfix b) = snd (write_operator b)"
| "infix_strength (AssignmentInfix _) = 1"

fun right_binding where
  "right_binding (OrdinaryInfix b) = Suc (snd (write_operator b))"
| "right_binding (AssignmentInfix _) = 1"

fun infix_supported where
  "infix_supported (AssignmentInfix (Some b)) =
      (infix_spelling (AssignmentInfix (Some b)) \<in> assignment_tokens)"
| "infix_supported _ = True"

fun infix_ast where
  "infix_ast (OrdinaryInfix b) l r = expr_node (EBinOp b l r)"
| "infix_ast (AssignmentInfix None) l r = expr_node (EAssign l r)"
| "infix_ast (AssignmentInfix (Some b)) l r = expr_node (EAssignOp b l r)"

lemma infix_binding:
  "1 \<le> infix_strength op \<and> infix_strength op \<le> right_binding op"
proof (cases op)
  case (OrdinaryInfix b)
  then show ?thesis by (cases b; simp)
next
  case (AssignmentInfix opt)
  then show ?thesis by simp
qed

lemma read_mixed_infix_step:
  assumes precedence: "p \<le> infix_strength op" and valid: "infix_supported op"
    and rhs: "read_expr n tab records (right_binding op) ts = Some (r,after)"
  shows "read_suffix (Suc n) tab records p lhs (ty_sym (infix_spelling op) # ts) =
      read_suffix n tab records p (infix_ast op lhs r) after"
proof (cases op)
  case (OrdinaryInfix b)
  show ?thesis unfolding OrdinaryInfix infix_spelling.simps infix_ast.simps
    using precedence rhs unfolding OrdinaryInfix infix_strength.simps right_binding.simps
    by (subst read_suffix.simps(2); cases b;
        simp add: ty_sym_def Let_def read_operator_def operators_code del: read_suffix.simps read_expr.simps)
next
  case (AssignmentInfix opt)
  show ?thesis
  proof (cases opt)
    case None
    show ?thesis unfolding AssignmentInfix None infix_spelling.simps infix_ast.simps
      by (rule assignment_suffix_step[OF precedence[unfolded AssignmentInfix infix_strength.simps]
            rhs[unfolded AssignmentInfix right_binding.simps]])
  next
    case (Some b)
    let ?op = "fst (write_operator b)"
    have name: "infix_spelling (AssignmentInfix (Some b)) = ?op @ ''=''" by simp
    have readable: "(?op @ ''='') \<in> assignment_tokens"
      using valid unfolding AssignmentInfix Some infix_supported.simps name .
    have d: "?op @ ''='' \<noteq> ''=''" by (cases b; simp)
    have read: "read_operator (butlast (?op @ ''='')) = Some (b,snd (write_operator b))"
      using read_write_operator[of b] by simp
    show ?thesis unfolding AssignmentInfix Some name infix_ast.simps
      by (rule compound_suffix_step[OF precedence[unfolded AssignmentInfix infix_strength.simps] readable d read
            rhs[unfolded AssignmentInfix right_binding.simps]])
  qed
qed


lemma infix_spelling_nonempty: "infix_spelling op \<noteq> []"
proof (cases op)
  case (OrdinaryInfix b)
  then show ?thesis by (cases b; simp)
next
  case (AssignmentInfix b)
  then show ?thesis by (cases b; simp)
qed

lemma infix_spelling_not_space:
  "\<not> lx_space (hd (infix_spelling op))"
proof (cases op)
  case (OrdinaryInfix b)
  then show ?thesis by (cases b; simp add: lx_space_def)
next
  case (AssignmentInfix option)
  show ?thesis
  proof (cases option)
    case None
    show ?thesis unfolding AssignmentInfix None by (simp add: lx_space_def)
  next
    case (Some b)
    show ?thesis unfolding AssignmentInfix Some by (cases b; simp add: lx_space_def)
  qed
qed

lemma scan_infix:
  assumes "infix_supported op"
  shows "lx_scan (Suc n) (infix_spelling op @ CHR '' '' # s) a st =
    lx_scan n (CHR '' '' # s) (ty_sym (infix_spelling op) # a) st"
proof (cases op)
  case (OrdinaryInfix b)
  show ?thesis unfolding OrdinaryInfix
    by (cases b; cases s; subst lx_scan.simps;
      simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
        lx_name_start_def lx_digit_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)
next
  case (AssignmentInfix option)
  show ?thesis
  proof (cases option)
    case None
    show ?thesis unfolding AssignmentInfix None
      by (cases s; subst lx_scan.simps;
        simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
          lx_name_start_def lx_digit_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)
  next
    case (Some b)
    show ?thesis using assms unfolding AssignmentInfix Some
      by (cases b; cases s; subst lx_scan.simps;
        simp add: assignment_tokens_def lx_space_def lx_next_def lx_punctuation_def lx_delim_def
          lx_name_start_def lx_digit_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)
  qed
qed

end

end
