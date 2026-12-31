theory Roundtrip_Control_Prefix
  imports RustLight_Syntax.Parser RustLight_Syntax.Printer
begin

context begin

private lemma parenthesis_reads_expression:
  assumes "read_expr n tab True 0 ts = Some (e, [])"
    "ts \<noteq> []" "last ts \<noteq> ty_sym '',''"
  shows "read_prefix (Suc n) tab records (Group Round ts # rest) = Some (e, rest)"
  using assms by (cases ts; subst read_prefix.simps(2);
      simp add: read_lit_def whole_def Let_def del: read_expr.simps)

lemma read_grouped_condition:
  assumes "read_expr n tab True 0 ts = Some (e, [])"
    "ts \<noteq> []" "last ts \<noteq> ty_sym '',''"
  shows "read_expr (Suc (Suc n)) tab False p (Group Round ts # Group Curly body # rest) =
    Some (e,Group Curly body # rest)"
proof -
  have suffix: "read_suffix (Suc n) tab False p e (Group Curly body # rest) =
      Some (e,Group Curly body # rest)"
    by (subst read_suffix.simps(2); simp only: list.case lexeme.case delim.case Let_def)
  show ?thesis by (subst read_expr.simps(2); simp only:
      parenthesis_reads_expression[OF assms] suffix Option.bind.simps prod.case)
qed

lemma read_while_prefix:
  assumes guard: "read_expr n tab False 0 tokens = Some (condition,Group Curly body # rest)"
    and body: "read_rust_block n tab body = Some b"
  shows "read_prefix (Suc n) tab records (token_name ''while'' # tokens) =
    Some (expr_node (EWhile condition b),rest)"
proof -
  have lit: "read_lit (token_name ''while'') = None" by (simp add: token_name_def read_lit_def)
  have take: "take_block (Group Curly body # rest) = Some (body,rest)" by (simp add: take_block_def)
  show ?thesis
    by (subst read_prefix.simps(2); simp add: lit guard body take Let_def token_name_def read_lit_def del: read_prefix.simps)
qed

lemma read_loop_prefix:
  assumes "read_rust_block n tab body = Some b"
  shows "read_prefix (Suc n) tab records (token_name ''loop'' # Group Curly body # rest) =
    Some (expr_node (ELoop b),rest)"
  by (subst read_prefix.simps(2); simp add: assms take_block_def Let_def token_name_def read_lit_def del: read_prefix.simps)

lemma read_block_prefix:
  assumes "read_rust_block n tab body = Some b"
  shows "read_prefix (Suc n) tab records (Group Curly body # rest) =
    Some (expr_node (EBlock b),rest)"
  by (subst read_prefix.simps(2); simp add: assms Let_def read_lit_def del: read_prefix.simps)

lemma source_while_prefix:
  assumes read: "read_prefix (Suc n) tab records (token_name ''while'' # tokens) =
          Some (expr_node (EWhile condition b),rest)"
  obtains body where
    "read_expr n tab False 0 tokens = Some (condition,Group Curly body # rest)"
    "read_rust_block n tab body = Some b"
proof -
  have parsed: "(read_expr n tab False 0 tokens \<bind>
        (\<lambda>(c, more). take_block more \<bind> (\<lambda>(body,after).
          read_rust_block n tab body \<bind> (\<lambda>b. Some (expr_node (EWhile c b),after))))) =
          Some (expr_node (EWhile condition b),rest)"
    using read by (subst (asm) read_prefix.simps(2); simp add: Let_def token_name_def read_lit_def del: read_prefix.simps)
  obtain more yes where cond: "read_expr n tab False 0 tokens = Some (condition,more)"
    and body: "read_rust_block n tab yes = Some b" and more: "take_block more = Some (yes,rest)"
    using parsed by (auto simp: Option.bind_eq_Some_conv expr_node_def split: prod.splits)
  have "more = Group Curly yes # rest"
    using more by (cases more; auto simp: take_block_def split: lexeme.splits delim.splits)
  from cond[unfolded this] body show thesis by (rule that)
qed

lemma read_if_prefix:
  assumes cond: "read_if_condition (ty_fuel (token_name ''if'' # tokens)) tab
      (read_expr n tab False 0) (read_expr n tab False (Suc (snd (write_operator OpAnd)))) tokens =
      Some (branch,Group Curly yes # after)"
    and body: "read_rust_block n tab yes = Some b"
    and alt: "read_if_else n tab after = Some (choice,rest)"
  shows "read_prefix (Suc n) tab records (token_name ''if'' # tokens) =
    Some (expr_node (branch b choice),rest)"
proof -
  have clause: "read_if_condition (ty_fuel (Atom NameTok ''if'' # tokens)) tab
      (read_expr n tab False 0) (read_expr n tab False 4) tokens =
      Some (branch,Group Curly yes # after)"
    using cond by (simp add: token_name_def)
  show ?thesis
    by (subst read_prefix.simps(2); simp add: clause body alt take_block_def
        Let_def token_name_def read_lit_def del: read_prefix.simps)
qed

private lemma partial_if_injects:
  "EIf a = EIf b \<Longrightarrow> a = b"
  "EIfLet p a \<noteq> EIf b"
  "EIfLetChain cs \<noteq> EIf a"
proof -
  assume eq: "EIf a = EIf b"
  have "EIf a (Body [] None) None = EIf b (Body [] None) None"
    by (rule fun_cong[OF fun_cong[OF eq]])
  then show "a = b" by simp
next
  show "EIfLet p a \<noteq> EIf b"
  proof
    assume eq: "EIfLet p a = EIf b"
    have "EIfLet p a (Body [] None) None = EIf b (Body [] None) None"
      by (rule fun_cong[OF fun_cong[OF eq]])
    then show False by simp
  qed
next
  show "EIfLetChain cs \<noteq> EIf a"
  proof
    assume eq: "EIfLetChain cs = EIf a"
    have "EIfLetChain cs (Body [] None) None = EIf a (Body [] None) None"
      by (rule fun_cong[OF fun_cong[OF eq]])
    then show False by simp
  qed
qed

lemma source_boolean_if_condition:
  assumes "read_if_condition fuel tab weak strong tokens = Some (EIf c,rest)"
  shows "weak tokens = Some (c,rest)"
  using assms unfolding read_if_condition_def
  by (auto simp: Let_def apfst_def map_option_eq_Some partial_if_injects(2,3)
      dest: partial_if_injects(1) split: option.splits prod.splits if_splits)

lemma read_grouped_if_condition:
  assumes parsed: "read_expr n tab True 0 ts = Some (c, [])"
    and nonempty: "ts \<noteq> []" and no_comma: "last ts \<noteq> ty_sym '',''"
  shows "read_if_condition fuel tab
      (read_expr (Suc (Suc n)) tab False 0) (read_expr (Suc (Suc n)) tab False 4)
      (Group Round ts # Group Curly body # rest) =
      Some (EIf c, Group Curly body # rest)"
proof -
  let ?input = "Group Round ts # Group Curly body # rest"
  let ?more = "Group Curly body # rest"
  let ?weak = "read_expr (Suc (Suc n)) tab False 0"
  let ?strong = "read_expr (Suc (Suc n)) tab False 4"
  have weak: "?weak ?input = Some (c, ?more)" and strong: "?strong ?input = Some (c, ?more)"
    by (rule read_grouped_condition[OF parsed nonempty no_comma])+
  have clause: "read_if_clause fuel tab ?strong ?input = Some ((None,c),?more)"
    using strong by (simp add: read_if_clause_def token_name_def apfst_def del: read_expr.simps)
  have chain: "read_if_chain (Suc (length ?input)) (read_if_clause fuel tab ?strong) ?input =
      Some ([(None,c)],?more)"
    by (subst read_if_chain.simps(2); simp add: clause ty_sym_def del: read_expr.simps read_if_chain.simps)
  show ?thesis using weak chain unfolding read_if_condition_def
    by (simp add: token_name_def Let_def apfst_def del: read_expr.simps read_if_chain.simps)
qed

lemma read_if_missing_else:
  "\<not> ty_starts (token_name ''else'') rest \<Longrightarrow>
    read_if_else (Suc fuel) tab rest = Some (None,rest)"
  by (subst read_if_else.simps(2); simp)

lemma read_if_curly_else:
  "read_rust_block fuel tab body = Some b \<Longrightarrow>
    read_if_else (Suc fuel) tab (token_name ''else'' # Group Curly body # rest) =
     Some (Some (expr_node (EBlock b)),rest)"
  by (subst read_if_else.simps(2); simp add: token_name_def del: read_rust_block.simps)

lemma read_if_nested_else:
  "read_prefix fuel tab True (token_name ''if'' # ts) = Some (e,rest) \<Longrightarrow>
    read_if_else (Suc fuel) tab (token_name ''else'' # token_name ''if'' # ts) =
     Some (Some e,rest)"
  by (subst read_if_else.simps(2); simp add: token_name_def del: read_prefix.simps)

lemma source_boolean_if:
  assumes parsed: "read_prefix (Suc n) tab records (token_name ''if'' # tokens) =
      Some (expr_node (EIf c b alt),rest)"
  obtains body after where
    "read_expr n tab False 0 tokens = Some (c,Group Curly body # after)"
    "read_rust_block n tab body = Some b"
    "read_if_else n tab after = Some (alt,rest)"
proof -
  let ?condition = "read_if_condition (ty_fuel (token_name ''if'' # tokens)) tab
     (read_expr n tab False 0) (read_expr n tab False 4)"
  have dispatch: "(?condition tokens \<bind> (\<lambda>(branch,more). take_block more \<bind> (\<lambda>(body,after).
          read_rust_block n tab body \<bind> (\<lambda>y. read_if_else n tab after \<bind> (\<lambda>(choice,end).
          Some (expr_node (branch y choice),end)))))) = Some (expr_node (EIf c b alt),rest)"
    using parsed by (subst (asm) read_prefix.simps(2); simp add: Let_def read_lit_def token_name_def del: read_prefix.simps)
  obtain branch tokens' body after y choice where branch: "?condition tokens = Some (branch,tokens')"
    and take: "take_block tokens' = Some (body,after)" and body: "read_rust_block n tab body = Some y"
    and alt: "read_if_else n tab after = Some (choice,rest)"
    and eq: "branch y choice = EIf c b alt"
    using dispatch by (auto simp: Option.bind_eq_Some_conv expr_node_def split: prod.splits)
  have shape: "tokens' = Group Curly body # after" using take
    by (cases tokens'; auto simp: take_block_def split: lexeme.splits delim.splits)
  have regular: "branch = EIf c" "b = y" "alt = choice"
    using branch eq unfolding read_if_condition_def
    by (auto simp: Let_def map_option_eq_Some apfst_def split: option.splits prod.splits if_splits)+
  have cond: "read_expr n tab False 0 tokens = Some (c,Group Curly body # after)"
    by (rule source_boolean_if_condition[OF branch[unfolded regular(1) shape]])
  show thesis by (rule that[unfolded regular(2,3), OF cond body alt])
qed

end

end
