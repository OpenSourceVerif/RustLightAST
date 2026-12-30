theory Roundtrip_Suffix_Rules
  imports RustLight_Syntax.Parser RustLight_Syntax.Printer
begin

context begin

definition assignment_tokens :: "string set" where
  "assignment_tokens = set [''='', ''+='', ''-='', ''*='', ''/='', ''%='', ''&='',
      ''|='', ''^='', ''<<='', ''>>='']"

fun suffix_precedence :: "lexeme \<Rightarrow> nat option" where
  "suffix_precedence (Group Round _) = Some postfix_precedence"
| "suffix_precedence (Group Square _) = Some postfix_precedence"
| "suffix_precedence (Group Curly _) = None"
| "suffix_precedence (Atom NameTok s) = (if s = ''as'' then Some cast_precedence else None)"
| "suffix_precedence (Atom PunctTok s) =
    (if s = ''.'' then Some postfix_precedence else if s \<in> assignment_tokens then Some 1
      else map_option snd (read_operator s))"
| "suffix_precedence _ = None"

fun stopped_suffix where
  "stopped_suffix p [] = True"
| "stopped_suffix p (t # ts) = (case suffix_precedence t of None \<Rightarrow> True | Some q \<Rightarrow> q < p)"

private lemma special_punctuation_no_binary:
  "s = ''.'' \<or> s \<in> assignment_tokens \<Longrightarrow> read_operator s = None"
proof -
  have "list_all (\<lambda>n. read_operator n = None)
    [''.'', ''='', ''+='', ''-='', ''*='', ''/='', ''%='', ''&='', ''|='', ''^='', ''<<='', ''>>='']"
    by eval
  moreover assume "s = ''.'' \<or> s \<in> assignment_tokens"
  ultimately show ?thesis unfolding assignment_tokens_def list_all_iff by force
qed

lemma stopped_read_suffix:
  assumes "stopped_suffix p ts"
  shows "read_suffix n tab records p lhs ts = Some (lhs,ts)"
proof (cases n)
  case 0
  then show ?thesis by simp
next
  case (Suc fuel)
  show ?thesis
  proof (cases ts)
    case Nil
    show ?thesis unfolding Suc Nil
      by (subst read_suffix.simps(2); simp only: Let_def list.case)
  next
    case (Cons first rest)
    show ?thesis
    proof (cases first)
      case (Group d body)
      show ?thesis using assms[unfolded Cons Group] unfolding Suc Cons Group
        by (subst read_suffix.simps(2); cases d;
          simp add: Let_def del: read_suffix.simps read_expr.simps)
    next
      case (Atom kind word)
      show ?thesis using assms[unfolded Cons Atom] unfolding Suc Cons Atom
        by (subst read_suffix.simps(2); cases kind;
          auto simp: Let_def assignment_tokens_def special_punctuation_no_binary
          split: if_splits option.splits prod.splits del: read_suffix.simps read_expr.simps)
    qed
  qed
qed

lemma assignment_suffix_step:
  assumes le: "p \<le> 1" and rhs: "read_expr n tab records 1 ts = Some (r,rest)"
  shows "read_suffix (Suc n) tab records p lhs (ty_sym ''='' # ts) =
    read_suffix n tab records p (expr_node (EAssign lhs r)) rest"
  using le rhs
  by (subst read_suffix.simps(2); simp add: ty_sym_def Let_def del: read_suffix.simps read_expr.simps)

lemma compound_suffix_step:
  assumes le: "p \<le> 1" and valid: "s \<in> assignment_tokens" "s \<noteq> ''=''"
    and op: "read_operator (butlast s) = Some (b,q)"
    and rhs: "read_expr n tab records 1 ts = Some (r,rest)"
  shows "read_suffix (Suc n) tab records p lhs (ty_sym s # ts) =
    read_suffix n tab records p (expr_node (EAssignOp b lhs r)) rest"
proof -
  have not_dot: "s \<noteq> ''.''" using valid(1) by (auto simp: assignment_tokens_def)
  show ?thesis using le valid op rhs not_dot
    by (subst read_suffix.simps(2); simp add: ty_sym_def assignment_tokens_def Let_def
      del: read_suffix.simps read_expr.simps)
qed

end

end
