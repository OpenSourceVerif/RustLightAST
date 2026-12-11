theory Roundtrip_Control_Expressions
  imports Roundtrip_Source_Control
begin

record printed_block_expression =
  printed_control_ast :: expr
  printed_control_text :: string
  printed_control_tokens :: "lexeme list"
  printed_control_steps :: nat

hide_const (open) printed_block_expression.fields printed_block_expression.more

datatype printed_if_alternate =
    ElseBlock printed_block_form
  | ElseIf printed_block_expression

context begin

definition printed_control_valid :: "symtab \<Rightarrow> printed_block_expression \<Rightarrow> bool" where
  "printed_control_valid tab f =
    (block_expression (printed_control_ast f) \<and>
     (\<forall>p. expression_text tab p (printed_control_ast f) = parenthesize p 0 (printed_control_text f)) \<and>
     printed_control_tokens f \<noteq> [] \<and> printed_control_text f \<noteq> [] \<and>
     \<not> lx_space (hd (printed_control_text f)) \<and>
     (\<forall>rest. starts_block_expression (printed_control_tokens f @ rest)) \<and>
     (\<forall>n rest records. 4 * weight (printed_control_tokens f) + 1 \<le> n \<longrightarrow>
       \<not> ty_starts (token_name ''else'') rest \<longrightarrow> read_prefix n tab records (printed_control_tokens f @ rest) = Some (printed_control_ast f,rest)) \<and>
     (\<forall>n rest a st. lx_scan (printed_control_steps f + n) (printed_control_text f @ rest) a st =
       lx_scan n rest (rev (printed_control_tokens f) @ a) st) \<and>
     printed_control_steps f \<le> length (printed_control_text f))"

definition while_block_expression where
  "while_block_expression guard body =
    \<lparr>printed_control_ast = printed_while_ast guard body,
     printed_control_text = printed_while_text guard body,
     printed_control_tokens = printed_while_tokens guard body,
     printed_control_steps = printed_while_steps guard body\<rparr>"

lemma while_block_expression_valid:
  assumes guard: "binary_tree_valid tab guard" and body: "printed_block_valid tab body"
  shows "printed_control_valid tab (while_block_expression guard body)"
proof -
  have block: "block_expression (printed_while_ast guard body)"
    by (simp add: expr_node_def printed_while_ast_def)
  have braces: "printed_brace_steps body \<le> length (braces (printed_block_content body))"
    using printed_block_fuel[OF body]
    by (cases "printed_block_content body = []"; simp add: printed_brace_steps_def braces_def)
  have budget: "printed_while_steps guard body \<le> length (printed_while_text guard body)"
    using braces binary_fuel[OF guard, of 0]
    unfolding printed_while_steps_def printed_while_text_def parens_def enclosure_def by (simp; arith)
  show ?thesis unfolding while_block_expression_def printed_control_valid_def
    using block budget print_printed_while[OF guard body] read_printed_while[OF guard body]
      scan_printed_while[OF guard body]
    by (auto simp: printed_while_text_def printed_while_tokens_def token_name_def lx_space_def)
qed

definition native_block_text where
  "native_block_text repeat f = (if repeat then ''loop '' else []) @ braces (printed_block_content f)"

definition native_block_steps where
  "native_block_steps repeat f = (if repeat then 2 else 0) + printed_brace_steps f"

definition native_block_expression where
  "native_block_expression repeat f =
    \<lparr>printed_control_ast = expr_node (native_block_node repeat (printed_block_ast f)),
     printed_control_text = native_block_text repeat f,
     printed_control_tokens = native_block_tokens repeat (printed_block_tokens f),
     printed_control_steps = native_block_steps repeat f\<rparr>"

lemma native_block_expression_valid:
  assumes body: "printed_block_valid tab f"
  shows "printed_control_valid tab (native_block_expression repeat f)"
proof -
  let ?ast = "expr_node (native_block_node repeat (printed_block_ast f))"
  let ?text = "native_block_text repeat f"
  let ?tokens = "native_block_tokens repeat (printed_block_tokens f)"
  let ?steps = "native_block_steps repeat f"
  let ?body_text = "braces (printed_block_content f)"
  have block: "block_expression ?ast"
    by (cases repeat; simp add: expr_node_def native_block_node_def)
  have print: "expression_text tab p ?ast = parenthesize p 0 ?text" for p
    using print_printed_block[OF body]
    by (cases repeat; simp add: expr_node_def native_block_node_def native_block_text_def)
  obtain t where brace_start: "?body_text = CHR ''{'' # t"
    by (cases "printed_block_content f = []"; auto simp: braces_def)
  have rendered: "?text \<noteq> []" "\<not> lx_space (hd ?text)"
    by (cases repeat; simp_all add: native_block_text_def brace_start lx_space_def)+
  have start_tokens: "?tokens \<noteq> []" "starts_block_expression (?tokens @ rest)" for rest
    by (cases repeat; simp_all add: native_block_tokens_def token_name_def)+
  have reads: "read_prefix fuel tab records (?tokens @ rest) = Some (?ast,rest)"
    if bound: "4 * weight ?tokens + 1 \<le> fuel" for fuel records rest
  proof -
    obtain n where fuel: "fuel = Suc n" using bound by (cases fuel; auto)
    have weight: "1 + weight (printed_block_tokens f) \<le> weight ?tokens"
      by (cases repeat; simp add: native_block_tokens_def token_name_def weight_def)
    have budget: "4 * weight (printed_block_tokens f) + 4 \<le> n"
      using bound weight unfolding fuel by arith
    have block: "read_rust_block n tab (printed_block_tokens f) = Some (printed_block_ast f)"
      by (rule printed_block_fuel_applies[OF body budget])
    show ?thesis unfolding fuel
      by (cases repeat; simp add: read_loop_prefix[OF block] read_block_prefix[OF block]
          native_block_tokens_def native_block_node_def del: read_prefix.simps)
  qed
  have scans: "lx_scan (?steps + n) (?text @ rest) a st = lx_scan n rest (rev ?tokens @ a) st" for n rest a st
  proof (cases repeat)
    case False
    show ?thesis using False scan_printed_braces[OF body, of n rest a st]
      by (simp add: native_block_steps_def native_block_text_def native_block_tokens_def del: lx_scan.simps)
  next
    case True
    let ?group = "Group Curly (printed_block_tokens f)"
    let ?budget = "printed_brace_steps f + n"
    have word: "printed_identifier ''loop''"
      by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
    have p: "\<not> lx_space (CHR ''{'')" by (simp add: lx_space_def)
    have heading: "lx_scan (Suc (Suc ?budget)) (''loop'' @ CHR '' '' # ?body_text @ rest) a st =
        lx_scan (Suc ?budget) (CHR '' '' # ?body_text @ rest) (token_name ''loop'' # a) st"
      unfolding token_name_def by (rule scan_printed_identifier_at_separator[OF word]; simp)
    have gap: "lx_scan (Suc ?budget) (CHR '' '' # ?body_text @ rest) (token_name ''loop'' # a) st =
        lx_scan ?budget (?body_text @ rest) (token_name ''loop'' # a) st"
      unfolding brace_start by (simp only: append_Cons scan_space[OF p])
    have rest: "lx_scan ?budget (?body_text @ rest) (token_name ''loop'' # a) st =
        lx_scan n rest (?group # token_name ''loop'' # a) st"
      by (rule scan_printed_braces[OF body])
    show ?thesis using True trans[OF heading trans[OF gap rest]]
      unfolding native_block_steps_def native_block_text_def native_block_tokens_def
      by (simp only: if_True append_Cons append_Nil append_assoc rev.simps numeral_2_eq_2 add_Suc add_0)
  qed
  have braces: "printed_brace_steps f \<le> length ?body_text"
    using printed_block_fuel[OF body]
    by (cases "printed_block_content f = []"; simp add: printed_brace_steps_def braces_def)
  have budget: "?steps \<le> length ?text" using braces
    by (cases repeat; simp add: native_block_text_def native_block_steps_def)
  show ?thesis unfolding printed_control_valid_def native_block_expression_def
    using block print rendered start_tokens reads scans budget by auto
qed

private definition guarded_block_text where
  "guarded_block_text keyword guard body =
    keyword @ '' '' @ parens (binary_text 0 guard) @ '' '' @ braces (printed_block_content body)"

definition guarded_block_tokens where
  "guarded_block_tokens keyword guard body =
    [token_name keyword, Group Round (binary_tokens 0 guard), Group Curly (printed_block_tokens body)]"

private definition guarded_block_steps where
  "guarded_block_steps guard body = binary_steps 0 guard + printed_brace_steps body + 5"

private lemma scan_guarded_block:
  assumes cond: "binary_tree_valid tab guard" and body: "printed_block_valid tab body_form"
    and word: "printed_identifier keyword"
  shows "lx_scan (guarded_block_steps guard body_form + n)
      (guarded_block_text keyword guard body_form @ rest) a st =
    lx_scan n rest (rev (guarded_block_tokens keyword guard body_form) @ a) st"
proof -
  let ?guard = "parens (binary_text 0 guard)"
  let ?body = "braces (printed_block_content body_form)"
  let ?g = "binary_steps 0 guard"
  let ?b = "printed_brace_steps body_form"
  let ?groups = "Group Round (binary_tokens 0 guard) # token_name keyword # a"
  let ?fuel = "Suc (?b + n)"

  have heading: "lx_scan (Suc (Suc (?g + 2 + ?fuel))) (keyword @ CHR '' '' # ?guard @ CHR '' '' # ?body @ rest) a st =
     lx_scan (Suc (?g + 2 + ?fuel)) (CHR '' '' # ?guard @ CHR '' '' # ?body @ rest) (token_name keyword # a) st"
    unfolding token_name_def
    by (rule scan_printed_identifier_at_separator[OF word]; simp only: simp_thms)

  have enters: "\<not> lx_space (CHR ''('')" by (simp add: lx_space_def)
  have gap: "lx_scan (Suc (?g + 2 + ?fuel)) (CHR '' '' # ?guard @ CHR '' '' # ?body @ rest) (token_name keyword # a) st =
      lx_scan (?g + 2 + ?fuel) (?guard @ CHR '' '' # ?body @ rest) (token_name keyword # a) st"
    unfolding parens_def enclosure_def by (simp only: append_Cons append_Nil scan_space[OF enters])

  have guard: "lx_scan (?g + 2 + ?fuel) (?guard @ CHR '' '' # ?body @ rest) (token_name keyword # a) st =
      lx_scan ?fuel (CHR '' '' # ?body @ rest) ?groups st"
    using scans[OF scans_as_round[OF binary_lexes[OF cond, of 0]] space_ending,
          of ?fuel "?body @ rest" "token_name keyword # a" st]
    by (simp only: parens_def enclosure_def append_Cons append_Nil rev.simps)

  obtain tail_text where brace: "?body = CHR ''{'' # tail_text"
    by (cases "printed_block_content body_form = []"; auto simp: braces_def)
  have opens: "\<not> lx_space (CHR ''{'')" by (simp add: lx_space_def)

  have block: "lx_scan ?fuel (CHR '' '' # ?body @ rest) ?groups st =
      lx_scan n rest (Group Curly (printed_block_tokens body_form) # ?groups) st"
    using scan_printed_braces[OF body, of n rest ?groups st] unfolding brace
    by (simp only: append_Cons scan_space[OF opens])

  have fuel: "guarded_block_steps guard body_form + n = Suc (Suc (?g + 2 + ?fuel))"
    unfolding guarded_block_steps_def by arith

  show ?thesis unfolding fuel guarded_block_text_def guarded_block_tokens_def
    using trans[OF heading trans[OF gap trans[OF guard block]]]
    by (simp only: append_assoc append_Cons append_Nil rev.simps)
qed

definition if_branch_ast where
  "if_branch_ast e = (case e of Expr k a \<Rightarrow> case k of
     EIf _ _ _ \<Rightarrow> True | EIfLet _ _ _ _ \<Rightarrow> True
     | EIfLetChain _ _ _ \<Rightarrow> True | _ \<Rightarrow> False)"

fun printed_alternate_valid where
  "printed_alternate_valid tab (ElseBlock b) = printed_block_valid tab b"
| "printed_alternate_valid tab (ElseIf f) =
    (printed_control_valid tab f \<and> if_branch_ast (printed_control_ast f) \<and>
      ty_starts (token_name ''if'') (printed_control_tokens f))"

fun printed_else_ast where
  "printed_else_ast (ElseBlock b) = expr_node (EBlock (printed_block_ast b))"
| "printed_else_ast (ElseIf f) = printed_control_ast f"

fun printed_else_body where
  "printed_else_body (ElseBlock b) = braces (printed_block_content b)"
| "printed_else_body (ElseIf f) = printed_control_text f"

fun printed_else_tail_tokens where
  "printed_else_tail_tokens (ElseBlock b) = [Group Curly (printed_block_tokens b)]"
| "printed_else_tail_tokens (ElseIf f) = printed_control_tokens f"

fun printed_else_tail_steps where
  "printed_else_tail_steps (ElseBlock b) = printed_brace_steps b"
| "printed_else_tail_steps (ElseIf f) = printed_control_steps f"

definition printed_else_text where
  "printed_else_text f = '' else '' @ printed_else_body f"

definition printed_else_tokens where
  "printed_else_tokens f = token_name ''else'' # printed_else_tail_tokens f"

definition printed_else_steps where
  "printed_else_steps f = 3 + printed_else_tail_steps f"

private lemma alternate_start:
  assumes "printed_alternate_valid tab f"
  shows "\<exists>c cs. printed_else_body f = c # cs \<and> \<not> lx_space c"
proof (cases f)
  case (ElseBlock b)
  then show ?thesis by (cases "printed_block_content b = []"; auto simp: braces_def lx_space_def)
next
  case (ElseIf branch)
  then show ?thesis using assms by (cases "printed_control_text branch"; auto simp: printed_control_valid_def)
qed

private lemma alternate_lexes:
  assumes "printed_alternate_valid tab f"
  shows "lx_scan (printed_else_tail_steps f + n) (printed_else_body f @ rest) a st =
      lx_scan n rest (rev (printed_else_tail_tokens f) @ a) st"
  using assms by (cases f; simp add: scan_printed_braces printed_control_valid_def del: lx_scan.simps)

private lemma alternate_size:
  assumes "printed_alternate_valid tab f"
  shows "printed_else_tail_steps f \<le> length (printed_else_body f)"
proof (cases f)
  case (ElseBlock b)
  have valid: "printed_block_valid tab b" using assms unfolding ElseBlock by simp
  show ?thesis using printed_block_fuel[OF valid] unfolding ElseBlock printed_else_tail_steps.simps printed_else_body.simps
    by (cases "printed_block_content b = []"; simp add: printed_brace_steps_def braces_def)
next
  case (ElseIf branch)
  then show ?thesis using assms by (simp add: printed_control_valid_def)
qed

private lemma alternate_printed:
  assumes "printed_alternate_valid tab f"
  shows "else_text (Some (printed_else_ast f)) (Some (expression_text tab 0 (printed_else_ast f))) =
    printed_else_text f"
proof (cases f)
  case (ElseBlock b)
  have good: "printed_block_valid tab b" using assms unfolding ElseBlock by simp
  show ?thesis unfolding ElseBlock
    by (simp add: printed_else_text_def else_text_def expr_node_def parenthesize_def print_printed_block[OF good])
next
  case (ElseIf branch)
  let ?e = "printed_control_ast branch"
  have valid: "printed_control_valid tab branch" and shape: "if_branch_ast ?e"
    using assms unfolding ElseIf by simp_all
  have prints: "expression_text tab 0 ?e = printed_control_text branch"
    using valid by (simp add: printed_control_valid_def parenthesize_def)
  show ?thesis unfolding ElseIf printed_else_ast.simps prints
    using shape by (cases ?e; simp add: if_branch_ast_def else_text_def printed_else_text_def split: ekind.splits)
qed

private lemma alternate_reads:
  assumes good: "printed_alternate_valid tab f" and after: "\<not> ty_starts (token_name ''else'') rest"
    and bound: "4 * weight (printed_else_tokens f) + 1 \<le> k"
  shows "read_if_else k tab (printed_else_tokens f @ rest) = Some (Some (printed_else_ast f),rest)"
proof -
  obtain n where k: "k = Suc n" using bound by (cases k; simp)
  show ?thesis
  proof (cases f)
    case (ElseBlock b)
    have cost: "4 * weight (printed_block_tokens b) + 4 \<le> n"
      using bound unfolding ElseBlock k printed_else_tokens_def printed_else_tail_tokens.simps
      by (simp only: weight_nil_cons token_name_def ty_node_count.simps(1) group_token_count; arith)
    have valid: "printed_block_valid tab b" using good unfolding ElseBlock by simp
    show ?thesis using read_if_curly_else[OF printed_block_fuel_applies[OF valid cost], of rest]
      unfolding k ElseBlock printed_else_tokens_def printed_else_tail_tokens.simps
      by (simp only: append_Cons append_Nil printed_else_ast.simps)
  next
    case (ElseIf branch)
    let ?ts = "printed_control_tokens branch"
    have valid: "printed_control_valid tab branch" and head: "ty_starts (token_name ''if'') ?ts"
      using good unfolding ElseIf by simp_all
    have cost: "4 * weight ?ts + 1 \<le> n"
      using bound unfolding ElseIf k printed_else_tokens_def printed_else_tail_tokens.simps
      by (simp only: weight_nil_cons token_name_def ty_node_count.simps(1); arith)
    have atom: "ty_same_atom (token_name ''if'') t \<Longrightarrow> t = token_name ''if''" for t
      by (cases t; simp add: token_name_def)
    obtain ts where ts: "?ts = token_name ''if'' # ts" using head
      by (cases ?ts; auto dest: atom)
    have read: "read_prefix n tab True (?ts @ rest) = Some (printed_control_ast branch,rest)"
      using valid cost after unfolding printed_control_valid_def by blast
    show ?thesis using read_if_nested_else[OF read[unfolded ts append_Cons]]
      unfolding k ElseIf printed_else_tokens_def printed_else_tail_tokens.simps
      by (simp only: ts append_Cons printed_else_ast.simps)
  qed
qed

private lemma scan_printed_else:
  assumes "printed_alternate_valid tab f"
  shows "lx_scan (printed_else_steps f + n) (printed_else_text f @ rest) a st =
     lx_scan n rest (rev (printed_else_tokens f) @ a) st"
proof -
  let ?fuel = "printed_else_tail_steps f + n"
  let ?inside = "printed_else_body f @ rest"
  let ?tail = "CHR '' '' # ?inside"
  have word: "printed_identifier ''else''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have safe: "\<not> lx_space (CHR ''e'')" by (simp add: lx_space_def)
  have skip: "lx_scan (Suc (Suc (Suc ?fuel))) (CHR '' '' # ''else'' @ ?tail) a st =
      lx_scan (Suc (Suc ?fuel)) (''else'' @ ?tail) a st"
    by (simp only: append_Cons scan_space[OF safe])
  have heading: "lx_scan (Suc (Suc ?fuel)) (''else'' @ ?tail) a st =
      lx_scan (Suc ?fuel) ?tail (token_name ''else'' # a) st"
    unfolding token_name_def by (rule scan_printed_identifier_at_separator[OF word]; simp)
  obtain c cs where body: "printed_else_body f = c # cs" and c: "\<not> lx_space c"
    using alternate_start[OF assms] by blast
  have gap: "lx_scan (Suc ?fuel) ?tail (token_name ''else'' # a) st =
      lx_scan ?fuel ?inside (token_name ''else'' # a) st"
    unfolding body by (simp only: append_Cons scan_space[OF c])
  have scan: "lx_scan ?fuel ?inside (token_name ''else'' # a) st =
     lx_scan n rest (rev (printed_else_tail_tokens f) @ token_name ''else'' # a) st"
    by (rule alternate_lexes[OF assms])
  show ?thesis unfolding printed_else_steps_def printed_else_text_def printed_else_tokens_def
    using trans[OF skip trans[OF heading trans[OF gap scan]]]
    by (simp only: add.assoc append_Cons append_Nil append_assoc rev.simps numeral_3_eq_3 add_Suc add_0)
qed

definition if_block_expression where
  "if_block_expression guard yes alt =
    \<lparr>printed_control_ast = expr_node (EIf (binary_ast guard) (printed_block_ast yes)
         (map_option printed_else_ast alt)),
     printed_control_text = guarded_block_text ''if'' guard yes @ case_option [] printed_else_text alt,
     printed_control_tokens = guarded_block_tokens ''if'' guard yes @ case_option [] printed_else_tokens alt,
     printed_control_steps = guarded_block_steps guard yes + case_option 0 printed_else_steps alt\<rparr>"

private lemma read_if_with_closed_branches:
  assumes cond: "binary_tree_valid tab guard" and yes: "printed_block_valid tab yes"
    and alt: "all_opt (printed_alternate_valid tab) alt"
    and stop: "\<not> ty_starts (token_name ''else'') rest"
    and budget: "4 * weight (printed_control_tokens (if_block_expression guard yes alt)) + 1 \<le> fuel"
  shows "read_prefix fuel tab records (printed_control_tokens (if_block_expression guard yes alt) @ rest) =
    Some (printed_control_ast (if_block_expression guard yes alt),rest)"
proof -
  let ?condition = "binary_tokens 0 guard"
  let ?yes = "printed_block_tokens yes"
  let ?after = "case_option [] printed_else_tokens alt @ rest"
  have weight: "weight (printed_control_tokens (if_block_expression guard yes alt)) =
      3 + weight ?condition + weight ?yes + weight (case_option [] printed_else_tokens alt)"
    by (simp add: if_block_expression_def guarded_block_tokens_def token_name_def weight_def add.assoc)
  have minimum: "3 \<le> fuel" using budget unfolding weight by arith
  obtain n where n: "fuel = 3 + n" using minimum by (auto simp: le_iff_add)
  have fuel: "fuel = Suc (Suc (Suc n))" unfolding n by simp
  have enough: "4 * weight ?condition + 2 \<le> n" and total: "4 * weight ?yes + 4 \<le> Suc (Suc n)"
    using budget unfolding weight fuel by (simp only: add_mult_distrib2; arith)+
  have empty: "operator_boundary 0 []" by simp
  have read: "read_expr n tab True 0 ?condition = Some (binary_ast guard,[])"
    using read_binary_tokens[OF cond enough empty] by (simp only: append_Nil2)
  have no_comma: "last ?condition \<noteq> ty_sym '',''"
  proof
    assume last: "last ?condition = ty_sym '',''"
    have member: "last ?condition \<in> set ?condition" by (rule last_in_set[OF binary_tokens_nonempty])
    show False using member[unfolded last] tokens_no_comma[of 0 guard] by contradiction
  qed
  have branch: "read_if_condition
       (ty_fuel (token_name ''if'' # Group Round ?condition # Group Curly ?yes # ?after)) tab
       (read_expr (Suc (Suc n)) tab False 0) (read_expr (Suc (Suc n)) tab False 4)
       (Group Round ?condition # Group Curly ?yes # ?after) =
       Some (EIf (binary_ast guard), Group Curly ?yes # ?after)"
    by (rule read_grouped_if_condition[OF read binary_tokens_nonempty no_comma])
  have block: "read_rust_block (Suc (Suc n)) tab ?yes = Some (printed_block_ast yes)"
    by (rule printed_block_fuel_applies[OF yes total])
  have other: "read_if_else (Suc (Suc n)) tab ?after = Some (map_option printed_else_ast alt,rest)"
  proof (cases alt)
    case None
    show ?thesis using read_if_missing_else[OF stop, of "Suc n" tab]
      unfolding None by (simp only: option.case option.map append_Nil)
  next
    case (Some choice)
    have valid: "printed_alternate_valid tab choice" using alt unfolding Some all_opt_def by simp
    have choice_weight: "weight (printed_control_tokens (if_block_expression guard yes (Some choice))) =
        3 + weight ?condition + weight ?yes + weight (printed_else_tokens choice)"
      using weight unfolding Some option.case .
    have cost: "4 * weight (printed_else_tokens choice) + 1 \<le> Suc (Suc n)"
      using budget[unfolded Some choice_weight fuel] by (simp only: add_mult_distrib2; arith)
    show ?thesis using alternate_reads[OF valid stop cost] unfolding Some
      by (simp only: option.case option.map)
  qed
  have rule_head: "read_if_condition
       (ty_fuel (token_name ''if'' # Group Round ?condition # Group Curly ?yes # ?after)) tab
       (read_expr (Suc (Suc n)) tab False 0)
       (read_expr (Suc (Suc n)) tab False (Suc (snd (write_operator OpAnd))))
       (Group Round ?condition # Group Curly ?yes # ?after) =
       Some (EIf (binary_ast guard), Group Curly ?yes # ?after)" using branch by simp
  show ?thesis using read_if_prefix[OF rule_head block other]
    by (simp only: fuel if_block_expression_def printed_block_expression.select_convs
         guarded_block_tokens_def append_assoc append_Cons append_Nil)
qed

lemma if_block_expression_valid:
  assumes guard: "binary_tree_valid tab guard" and yes: "printed_block_valid tab yes"
    and alt: "all_opt (printed_alternate_valid tab) alt"
  shows "printed_control_valid tab (if_block_expression guard yes alt)"
proof -
  let ?f = "if_block_expression guard yes alt"
  let ?ast = "printed_control_ast ?f"
  let ?text = "printed_control_text ?f"
  let ?ts = "printed_control_tokens ?f"
  let ?steps = "printed_control_steps ?f"
  let ?then_text = "guarded_block_text ''if'' guard yes"
  let ?then_tokens = "guarded_block_tokens ''if'' guard yes"
  let ?then_steps = "guarded_block_steps guard yes"
  let ?else_text = "case_option [] printed_else_text alt"
  let ?else_tokens = "case_option [] printed_else_tokens alt"
  let ?else_steps = "case_option 0 printed_else_steps alt"
  have block: "block_expression ?ast" by (simp add: if_block_expression_def expr_node_def)
  have starts: "?ts \<noteq> []" "\<And>rest. starts_block_expression (?ts @ rest)"
    by (simp_all add: if_block_expression_def guarded_block_tokens_def token_name_def)
  have rendered: "?text \<noteq> []" "\<not> lx_space (hd ?text)"
    by (simp_all add: if_block_expression_def guarded_block_text_def lx_space_def)
  have print_else: "else_text (map_option printed_else_ast alt)
      (map_option (expression_text tab 0 \<circ> printed_else_ast) alt) = ?else_text"
    using alt by (cases alt; simp add: all_opt_def alternate_printed; simp add: else_text_def)
  have printed: "expression_text tab p ?ast = parenthesize p 0 ?text" for p
    using print_binary[OF guard, of 0] print_printed_block[OF yes] print_else
    by (simp only: if_block_expression_def printed_block_expression.select_convs expr_node_def
        expression_text.simps expression_kind_text.simps guarded_block_text_def option.map_comp
        append_assoc append_Cons append_Nil)
  have keyword: "printed_identifier ''if''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have read: "read_prefix n tab records (?ts @ rest) = Some (?ast,rest)"
    if "4 * weight ?ts + 1 \<le> n" "\<not> ty_starts (token_name ''else'') rest" for n records rest
    by (rule read_if_with_closed_branches[OF guard yes alt that(2,1)])
  have scan_alt: "lx_scan (?else_steps + n) (?else_text @ rest) a st =
      lx_scan n rest (rev ?else_tokens @ a) st" for n rest a st
    using alt by (cases alt; simp add: all_opt_def scan_printed_else del: lx_scan.simps)
  have scan: "lx_scan (?steps + n) (?text @ rest) a st = lx_scan n rest (rev ?ts @ a) st" for n rest a st
  proof -
    have first: "lx_scan (?then_steps + (?else_steps + n)) (?then_text @ (?else_text @ rest)) a st =
        lx_scan (?else_steps + n) (?else_text @ rest) (rev ?then_tokens @ a) st"
      by (rule scan_guarded_block[OF guard yes keyword])
    have last: "lx_scan (?else_steps + n) (?else_text @ rest) (rev ?then_tokens @ a) st =
        lx_scan n rest (rev ?else_tokens @ (rev ?then_tokens @ a)) st"
      by (rule scan_alt)
    show ?thesis unfolding if_block_expression_def
      using trans[OF first last] by (simp only: printed_block_expression.select_convs append_assoc add.assoc rev_append)
  qed
  have then_braces: "printed_brace_steps yes \<le> length (braces (printed_block_content yes))"
    using printed_block_fuel[OF yes]
    by (cases "printed_block_content yes = []"; simp add: printed_brace_steps_def braces_def)
  have then_size: "?then_steps \<le> length ?then_text"
    using then_braces binary_fuel[OF guard, of 0]
    unfolding guarded_block_steps_def guarded_block_text_def parens_def enclosure_def
    by (simp; arith)
  have else_size: "?else_steps \<le> length ?else_text"
  proof (cases alt)
    case None
    then show ?thesis by simp
  next
    case (Some branch)
    have valid: "printed_alternate_valid tab branch" using alt unfolding Some all_opt_def by simp
    show ?thesis using alternate_size[OF valid] unfolding Some
      by (simp add: printed_else_steps_def printed_else_text_def; arith)
  qed
  have cost: "?steps \<le> length ?text" using then_size else_size unfolding if_block_expression_def by simp
  show ?thesis unfolding printed_control_valid_def using block starts rendered printed read scan cost by blast
qed

lemma if_let_split_at_equals:
  assumes boundary: "ty_sym ''='' \<notin> set pattern_tokens"
  shows "split_plain (ty_sym ''='') (pattern_tokens @ ty_sym ''='' # rest) =
    (pattern_tokens, ty_sym ''='' # rest)"
  by (rule split_plain_before_separator[OF _ boundary]; simp add: ty_sym_def)

lemma read_grouped_if_let_condition:
  assumes pat: "read_pattern fuel tab ps = Some p" and sep: "ty_sym ''='' \<notin> set ps"
    and parsed: "read_expr n tab True 0 ts = Some (value,[])"
    and tokens: "ts \<noteq> []" "last ts \<noteq> ty_sym '',''"
  shows "read_if_condition fuel tab (read_expr (Suc (Suc n)) tab False 0)
      (read_expr (Suc (Suc n)) tab False 4)
      (token_name ''let'' # ps @ ty_sym ''='' # Group Round ts # Group Curly body # rest) =
      Some (EIfLet p value, Group Curly body # rest)"
proof -
  let ?get_value = "Group Round ts # Group Curly body # rest"
  let ?body = "Group Curly body # rest"
  let ?condition = "token_name ''let'' # ps @ ty_sym ''='' # ?get_value"
  let ?weak = "read_expr (Suc (Suc n)) tab False 0"
  let ?strong = "read_expr (Suc (Suc n)) tab False 4"
  have weak: "?weak ?get_value = Some (value, ?body)" and strong: "?strong ?get_value = Some (value, ?body)"
    by (rule read_grouped_condition[OF parsed tokens])+
  have pattern: "read_if_let fuel tab rhs (ps @ ty_sym ''='' # ?get_value) = Some ((p,value),?body)"
    if "rhs ?get_value = Some (value,?body)" for rhs
    unfolding read_if_let_def if_let_split_at_equals[OF sep]
    by (simp add: pat that after_token_def ty_sym_def)
  have clause: "read_if_clause fuel tab ?strong ?condition = Some ((Some p,value),?body)"
    using pattern[of ?strong, OF strong]
    by (simp add: read_if_clause_def token_name_def apfst_def del: read_expr.simps)
  have chain: "read_if_chain (Suc (length ?condition)) (read_if_clause fuel tab ?strong) ?condition =
      Some ([(Some p,value)],?body)"
    by (subst read_if_chain.simps(2); simp add: clause[unfolded ty_sym_def] ty_sym_def del: read_expr.simps read_if_chain.simps)
  show ?thesis unfolding read_if_condition_def
    using pattern[of ?weak, OF weak, unfolded token_name_def] chain[unfolded token_name_def] by (simp add: token_name_def Let_def del: read_expr.simps read_if_chain.simps)
qed

private lemma if_let_builder_cases:
  "EIfLet p e = EIfLet q f \<Longrightarrow> p = q \<and> e = f"
  "EIf a \<noteq> EIfLet p e"
  "EIfLetChain cs \<noteq> EIfLet p e"
proof -
  let ?body = "Body [] None"
  assume eq: "EIfLet p e = EIfLet q f"
  have "EIfLet p e ?body None = EIfLet q f ?body None"
    by (rule fun_cong[OF fun_cong[OF eq]])
  then show "p = q \<and> e = f" by simp
next
  show "EIf a \<noteq> EIfLet p e"
  proof
    assume eq: "EIf a = EIfLet p e"
    have "EIf a (Body [] None) None = EIfLet p e (Body [] None) None"
      by (rule fun_cong[OF fun_cong[OF eq]])
    then show False by simp
  qed
next
  show "EIfLetChain cs \<noteq> EIfLet p e"
  proof
    assume eq: "EIfLetChain cs = EIfLet p e"
    have "EIfLetChain cs (Body [] None) None = EIfLet p e (Body [] None) None"
      by (rule fun_cong[OF fun_cong[OF eq]])
    then show False by simp
  qed
qed

lemma source_if_let_condition:
  assumes "read_if_condition fuel tab weak strong tokens = Some (EIfLet pat e,rest)"
  obtains head where "tokens = token_name ''let'' # head"
    "read_if_let fuel tab weak head = Some ((pat,e),rest)"
proof -
  have first: "ty_starts (token_name ''let'') tokens"
    and parsed: "read_if_let fuel tab weak (tl tokens) = Some ((pat,e),rest)"
    using assms unfolding read_if_condition_def
    by (auto simp: Let_def apfst_def map_option_eq_Some if_let_builder_cases(2,3)
        dest: if_let_builder_cases(1) split: option.splits prod.splits if_splits)+
  have atom: "ty_same_atom (token_name ''let'') t \<Longrightarrow> t = token_name ''let''" for t
    by (cases t; simp add: token_name_def)
  obtain head where head: "tokens = token_name ''let'' # head" using first
    by (cases tokens; auto dest: atom)
  show thesis using head parsed that by simp
qed

definition if_let_head_text where
  "if_let_head_text p = ''if let '' @ parameter_head_text p @ '' = ''"

definition if_let_head_tokens where
  "if_let_head_tokens p = [token_name ''if'', token_name ''let''] @
      parameter_head_tokens p @ [ty_sym ''='']"

definition if_let_head_steps where
  "if_let_head_steps p = 7 + parameter_head_steps p"

private lemma scan_keyword_and_space:
  assumes word: "printed_identifier keyword" and after: "\<not> lx_space c"
  shows "lx_scan (Suc (Suc n)) (keyword @ CHR '' '' # c # rest) a st =
      lx_scan n (c # rest) (token_name keyword # a) st"
proof -
  have scanned: "lx_scan (Suc (Suc n)) (keyword @ CHR '' '' # c # rest) a st =
      lx_scan (Suc n) (CHR '' '' # c # rest) (token_name keyword # a) st"
    unfolding token_name_def by (rule scan_printed_identifier_at_separator[OF word]; simp)
  show ?thesis using scanned by (simp only: scan_space[OF after])
qed

lemma scan_if_let_head:
  assumes valid: "parameter_head_valid tab p" and after: "\<not> lx_space c"
  shows "lx_scan (if_let_head_steps p + n) (if_let_head_text p @ c # rest) a st =
      lx_scan n (c # rest) (rev (if_let_head_tokens p) @ a) st"
proof -
  let ?acc = "token_name ''let'' # token_name ''if'' # a"
  let ?rhs = "c # rest"
  let ?assignment = "'' = '' @ ?rhs"
  let ?first = "parameter_head_text p @ ?assignment"
  let ?second = "''let '' @ ?first"
  let ?fuel = "parameter_head_steps p + Suc (Suc (Suc n))"
  have pat: "lx_scan ?fuel ?first ?acc st =
       lx_scan (Suc (Suc (Suc n))) ?assignment (rev (parameter_head_tokens p) @ ?acc) st"
    using scan_parameter_head[OF valid, of "CHR '' ''" "Suc (Suc (Suc n))" "CHR ''='' # CHR '' '' # ?rhs" ?acc st]
    by (simp only: append_Cons append_Nil simp_thms)
  have assign: "lx_scan (Suc (Suc (Suc n))) ?assignment (rev (parameter_head_tokens p) @ ?acc) st =
      lx_scan n ?rhs (ty_sym ''='' # rev (parameter_head_tokens p) @ ?acc) st"
    by (rule scan_assignment_separator[OF after])
  have id: "printed_identifier ''if''" "printed_identifier ''let''"
    by (simp_all add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  obtain first tail where first: "?first = first # tail" and first_nonspace: "\<not> lx_space first"
  proof (cases p)
    case Anonymous
    show ?thesis by (rule that[of "CHR ''_''" ?assignment]; simp add: Anonymous lx_space_def)
  next
    case (Named m s i)
    have ready: "printed_identifier s" using valid unfolding Named by simp
    obtain x xs where name: "s = x # xs" and no_space: "\<not> lx_space x"
      using ready by (cases s; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)
    show ?thesis
    proof (cases m)
      case Shared
      show ?thesis by (rule that[of x "xs @ ?assignment"]; simp add: Named Shared name no_space)
    next
      case Mut
      show ?thesis by (rule that[of "CHR ''m''" "''ut '' @ s @ ?assignment"]; simp add: Named Mut lx_space_def)
    qed
  qed
  have let_word: "lx_scan (Suc (Suc ?fuel)) ?second (token_name ''if'' # a) st = lx_scan ?fuel ?first ?acc st"
    using scan_keyword_and_space[OF id(2) first_nonspace, of ?fuel tail "token_name ''if'' # a" st]
    unfolding first by (simp only: append_Cons append_Nil)
  have lex_l: "\<not> lx_space (CHR ''l'')" by (simp add: lx_space_def)
  have if_word: "lx_scan (Suc (Suc (Suc (Suc ?fuel)))) (''if '' @ ?second) a st =
       lx_scan (Suc (Suc ?fuel)) ?second (token_name ''if'' # a) st"
    using scan_keyword_and_space[OF id(1) lex_l, of "Suc (Suc ?fuel)" "CHR ''e'' # CHR ''t'' # CHR '' '' # ?first" a st]
    by (simp only: lx_space_def append_Cons append_Nil simp_thms)
  have total: "if_let_head_steps p + n = Suc (Suc (Suc (Suc ?fuel)))"
    unfolding if_let_head_steps_def by arith
  show ?thesis using trans[OF if_word trans[OF let_word trans[OF pat assign]]]
    unfolding total if_let_head_text_def if_let_head_tokens_def
    by (simp only: append_Cons append_Nil append_assoc rev_append rev.simps)
qed

lemma print_if_let_head:
  assumes "parameter_head_valid tab p"
  shows "''if let '' @ pattern_text tab (parameter_pattern p) @ '' = '' = if_let_head_text p"
proof (cases p)
  case Anonymous
  then show ?thesis by (simp add: pattern_text_def if_let_head_text_def)
next
  case (Named m s i)
  have ids: "symbol tab s = Some i" using assms unfolding Named by simp
  show ?thesis unfolding Named
    by (cases m; simp add: pattern_text_def if_let_head_text_def printed_name[OF ids])
qed

definition if_let_block_tokens where
  "if_let_block_tokens p guard yes =
     if_let_head_tokens p @ [Group Round (binary_tokens 0 guard), Group Curly (printed_block_tokens yes)]"

definition if_let_block_text where
  "if_let_block_text p guard yes =
     if_let_head_text p @ parens (binary_text 0 guard) @ '' '' @ braces (printed_block_content yes)"

definition if_let_block_steps where
  "if_let_block_steps p guard yes =
     if_let_head_steps p + (binary_steps 0 guard + 3 + printed_brace_steps yes)"

definition if_let_expression where
  "if_let_expression p guard yes alt =
    \<lparr>printed_control_ast = expr_node (EIfLet (parameter_pattern p) (binary_ast guard) (printed_block_ast yes)
         (map_option printed_else_ast alt)),
     printed_control_text = if_let_block_text p guard yes @ case_option [] printed_else_text alt,
     printed_control_tokens = if_let_block_tokens p guard yes @ case_option [] printed_else_tokens alt,
     printed_control_steps = if_let_block_steps p guard yes + case_option 0 printed_else_steps alt\<rparr>"

private lemma scan_if_let_block:
  assumes pattern: "parameter_head_valid tab p" and cond: "binary_tree_valid tab guard"
    and body: "printed_block_valid tab yes"
  shows "lx_scan (if_let_block_steps p guard yes + n) (if_let_block_text p guard yes @ rest) a st =
    lx_scan n rest (rev (if_let_block_tokens p guard yes) @ a) st"
proof -
  let ?guard = "parens (binary_text 0 guard)"
  let ?body = "braces (printed_block_content yes)"
  let ?acc = "rev (if_let_head_tokens p) @ a"
  let ?groups = "Group Round (binary_tokens 0 guard) # ?acc"
  let ?fuel = "Suc (printed_brace_steps yes + n)"
  let ?guard_fuel = "binary_steps 0 guard + 2 + ?fuel"
  let ?rest = "?guard @ CHR '' '' # ?body @ rest"
  have guard_start: "\<not> lx_space (CHR ''('')" by (simp add: lx_space_def)
  have first: "lx_scan (if_let_head_steps p + ?guard_fuel) (if_let_head_text p @ ?rest) a st =
      lx_scan ?guard_fuel ?rest ?acc st"
    using scan_if_let_head[OF pattern guard_start, of ?guard_fuel
        "binary_text 0 guard @ '')'' @ CHR '' '' # ?body @ rest" a st]
    by (simp only: parens_def enclosure_def append_Cons append_Nil append_assoc)
  have guard: "lx_scan ?guard_fuel ?rest ?acc st =
      lx_scan ?fuel (CHR '' '' # ?body @ rest) ?groups st"
    using scans[OF scans_as_round[OF binary_lexes[OF cond, of 0]] space_ending,
        of ?fuel "?body @ rest" ?acc st] by (simp only: parens_def enclosure_def append_Cons append_Nil rev.simps)
  obtain tail_blocks where brace: "?body = CHR ''{'' # tail_blocks"
    by (cases "printed_block_content yes = []"; auto simp: braces_def)
  have brace_start: "\<not> lx_space (CHR ''{'')" by (simp add: lx_space_def)
  have block: "lx_scan ?fuel (CHR '' '' # ?body @ rest) ?groups st =
      lx_scan n rest (Group Curly (printed_block_tokens yes) # ?groups) st"
    using scan_printed_braces[OF body, of n rest ?groups st] unfolding brace
    by (simp only: append_Cons scan_space[OF brace_start])
  have budget: "if_let_block_steps p guard yes + n = if_let_head_steps p + ?guard_fuel"
    unfolding if_let_block_steps_def by arith
  show ?thesis using trans[OF first trans[OF guard block]]
    unfolding budget if_let_block_text_def if_let_block_tokens_def
    by (simp only: append_assoc append_Cons append_Nil rev_append rev.simps)
qed

private lemma read_if_let_with_closed_branches:
  assumes pat: "parameter_head_valid tab p"
    and cond: "binary_tree_valid tab guard" and yes: "printed_block_valid tab yes"
    and alt: "all_opt (printed_alternate_valid tab) alt"
    and stop: "\<not> ty_starts (token_name ''else'') rest"
    and budget: "4 * weight (printed_control_tokens (if_let_expression p guard yes alt)) + 1 \<le> fuel"
  shows "read_prefix fuel tab records (printed_control_tokens (if_let_expression p guard yes alt) @ rest) =
    Some (printed_control_ast (if_let_expression p guard yes alt),rest)"
proof -
  let ?ps = "parameter_head_tokens p"
  let ?g = "binary_tokens 0 guard"
  let ?b = "printed_block_tokens yes"
  let ?a = "case_option [] printed_else_tokens alt"
  let ?tail = "?a @ rest"
  let ?ts = "token_name ''let'' # ?ps @ ty_sym ''='' # Group Round ?g # Group Curly ?b # ?tail"
  have mass: "weight (printed_control_tokens (if_let_expression p guard yes alt)) =
      5 + weight ?ps + weight ?g + weight ?b + weight ?a"
    by (simp only: if_let_expression_def printed_block_expression.select_convs if_let_block_tokens_def if_let_head_tokens_def
        append_Cons append_Nil weight_nil_cons weight_append group_token_count token_name_def ty_sym_def ty_node_count.simps;
        arith)
  have minimum: "3 \<le> fuel" using budget unfolding mass by arith
  obtain n where n: "fuel = 3 + n" using minimum by (auto simp: le_iff_add)
  have fuel: "fuel = Suc (Suc (Suc n))" unfolding n by simp
  have enough: "4 * weight ?g + 2 \<le> n" and total: "4 * weight ?b + 4 \<le> Suc (Suc n)"
    using budget unfolding mass fuel by (simp only: add_mult_distrib2; arith)+
  have empty: "operator_boundary 0 []" by simp
  have read: "read_expr n tab True 0 ?g = Some (binary_ast guard,[])"
    using read_binary_tokens[OF cond enough empty] by (simp only: append_Nil2)
  have no_comma: "last ?g \<noteq> ty_sym '',''"
    using tokens_no_comma[of 0 guard] last_in_set[OF binary_tokens_nonempty[of 0 guard]] by metis
  have no_equal: "ty_sym ''='' \<notin> set ?ps"
  proof (cases p)
    case Anonymous
    then show ?thesis by (simp add: ty_sym_def)
  next
    case (Named m s i)
    show ?thesis unfolding Named by (cases m; simp add: ty_sym_def)
  qed
  obtain k where positive: "ty_fuel (token_name ''if'' # ?ts) = Suc k"
    unfolding ty_fuel_def by (simp add: mult_Suc_right)
  have pattern: "read_pattern (ty_fuel (token_name ''if'' # ?ts)) tab ?ps = Some (parameter_pattern p)"
    unfolding positive by (rule read_parameter_head[OF pat])
  have branch: "read_if_condition (ty_fuel (token_name ''if'' # ?ts)) tab
      (read_expr (Suc (Suc n)) tab False 0) (read_expr (Suc (Suc n)) tab False (Suc (snd (write_operator OpAnd))))
      ?ts = Some (EIfLet (parameter_pattern p) (binary_ast guard),Group Curly ?b # ?tail)"
    using read_grouped_if_let_condition[OF pattern no_equal read binary_tokens_nonempty no_comma] by simp
  have block: "read_rust_block (Suc (Suc n)) tab ?b = Some (printed_block_ast yes)"
    by (rule printed_block_fuel_applies[OF yes total])
  have other: "read_if_else (Suc (Suc n)) tab ?tail = Some (map_option printed_else_ast alt,rest)"
  proof (cases alt)
    case None
    show ?thesis using read_if_missing_else[OF stop, of "Suc n" tab] unfolding None
      by (simp only: option.case option.map append_Nil)
  next
    case (Some choice)
    have ready: "printed_alternate_valid tab choice" using alt unfolding Some all_opt_def by simp
    have choice_weight: "weight (printed_control_tokens (if_let_expression p guard yes (Some choice))) =
        5 + weight ?ps + weight ?g + weight ?b + weight (printed_else_tokens choice)"
      using mass unfolding Some option.case .
    have cost: "4 * weight (printed_else_tokens choice) + 1 \<le> Suc (Suc n)"
      using budget[unfolded Some choice_weight fuel] by (simp only: add_mult_distrib2; arith)
    show ?thesis using alternate_reads[OF ready stop cost] unfolding Some
      by (simp only: option.case option.map)
  qed
  show ?thesis using read_if_prefix[OF branch block other]
    by (simp only: fuel if_let_expression_def printed_block_expression.select_convs if_let_block_tokens_def
         if_let_head_tokens_def append_assoc append_Cons append_Nil)
qed

lemma if_let_expression_valid:
  assumes pattern: "parameter_head_valid tab p" and guard: "binary_tree_valid tab guard" and yes: "printed_block_valid tab yes"
    and alt: "all_opt (printed_alternate_valid tab) alt"
  shows "printed_control_valid tab (if_let_expression p guard yes alt)"
proof -
  let ?f = "if_let_expression p guard yes alt"
  let ?ast = "printed_control_ast ?f"
  let ?text = "printed_control_text ?f"
  let ?ts = "printed_control_tokens ?f"
  let ?steps = "printed_control_steps ?f"
  let ?then_text = "if_let_block_text p guard yes"
  let ?then_tokens = "if_let_block_tokens p guard yes"
  let ?then_steps = "if_let_block_steps p guard yes"
  let ?else_text = "case_option [] printed_else_text alt"
  let ?else_tokens = "case_option [] printed_else_tokens alt"
  let ?else_steps = "case_option 0 printed_else_steps alt"
  have block: "block_expression ?ast" by (simp add: if_let_expression_def expr_node_def)
  have starts: "?ts \<noteq> []" "\<And>rest. starts_block_expression (?ts @ rest)"
    by (simp_all add: if_let_expression_def if_let_block_tokens_def if_let_head_tokens_def token_name_def)
  have rendered: "?text \<noteq> []" "\<not> lx_space (hd ?text)"
    by (simp_all add: if_let_expression_def if_let_block_text_def if_let_head_text_def lx_space_def)
  have print_else: "else_text (map_option printed_else_ast alt)
      (map_option (expression_text tab 0 \<circ> printed_else_ast) alt) = ?else_text"
    using alt by (cases alt; simp add: all_opt_def alternate_printed; simp add: else_text_def)
  have printed: "expression_text tab precedence ?ast = parenthesize precedence 0 ?text" for precedence
    using print_binary[OF guard, of 0] print_printed_block[OF yes] print_else
    by (simp only: if_let_expression_def printed_block_expression.select_convs expr_node_def
        expression_text.simps expression_kind_text.simps if_let_block_text_def print_if_let_head[OF pattern, symmetric] option.map_comp
        append_assoc append_Cons append_Nil)
  have read: "read_prefix n tab records (?ts @ rest) = Some (?ast,rest)"
    if "4 * weight ?ts + 1 \<le> n" "\<not> ty_starts (token_name ''else'') rest" for n records rest
    by (rule read_if_let_with_closed_branches[OF pattern guard yes alt that(2,1)])
  have scan_alt: "lx_scan (?else_steps + n) (?else_text @ rest) a st =
      lx_scan n rest (rev ?else_tokens @ a) st" for n rest a st
    using alt by (cases alt; simp add: all_opt_def scan_printed_else del: lx_scan.simps)
  have scan: "lx_scan (?steps + n) (?text @ rest) a st = lx_scan n rest (rev ?ts @ a) st" for n rest a st
  proof -
    have first: "lx_scan (?then_steps + (?else_steps + n)) (?then_text @ (?else_text @ rest)) a st =
        lx_scan (?else_steps + n) (?else_text @ rest) (rev ?then_tokens @ a) st"
      by (rule scan_if_let_block[OF pattern guard yes])
    have last: "lx_scan (?else_steps + n) (?else_text @ rest) (rev ?then_tokens @ a) st =
        lx_scan n rest (rev ?else_tokens @ (rev ?then_tokens @ a)) st"
      by (rule scan_alt)
    show ?thesis unfolding if_let_expression_def
      using trans[OF first last] by (simp only: printed_block_expression.select_convs append_assoc add.assoc rev_append)
  qed
  have then_braces: "printed_brace_steps yes \<le> length (braces (printed_block_content yes))"
    using printed_block_fuel[OF yes]
    by (cases "printed_block_content yes = []"; simp add: printed_brace_steps_def braces_def)
  have head_size: "if_let_head_steps p \<le> length (if_let_head_text p)"
  proof (cases p)
    case Anonymous
    then show ?thesis by (simp add: if_let_head_steps_def if_let_head_text_def)
  next
    case (Named m s i)
    show ?thesis unfolding Named
      by (cases m; simp add: if_let_head_steps_def if_let_head_text_def)
  qed
  have then_size: "?then_steps \<le> length ?then_text"
    using head_size then_braces binary_fuel[OF guard, of 0]
    unfolding if_let_block_steps_def if_let_block_text_def parens_def enclosure_def
    by (simp; arith)
  have else_size: "?else_steps \<le> length ?else_text"
  proof (cases alt)
    case None
    then show ?thesis by simp
  next
    case (Some branch)
    have valid: "printed_alternate_valid tab branch" using alt unfolding Some all_opt_def by simp
    show ?thesis using alternate_size[OF valid] unfolding Some
      by (simp add: printed_else_steps_def printed_else_text_def; arith)
  qed
  have cost: "?steps \<le> length ?text" using then_size else_size unfolding if_let_expression_def by simp
  show ?thesis unfolding printed_control_valid_def using block starts rendered printed read scan cost by blast
qed

private lemma grouped_if_chain_value:
  assumes parsed: "read_expr fuel tab True 0 ts = Some (e,[])"
    and nonempty: "ts \<noteq> []" and comma: "last ts \<noteq> ty_sym '',''"
    and stop: "stopped_suffix 4 rest"
  shows "read_expr (Suc (Suc fuel)) tab False 4 (Group Round ts # rest) = Some (e,rest)"
proof -
  have grouped: "read_prefix (Suc fuel) tab False (Group Round ts # rest) = Some (e,rest)"
    using parsed nonempty comma by (cases ts; subst read_prefix.simps(2);
     simp add: read_lit_def whole_def Let_def del: read_expr.simps)
  show ?thesis by (subst read_expr.simps(2);
    simp only: grouped stopped_read_suffix[OF stop] Option.bind.simps prod.case)
qed

lemma read_grouped_boolean_chain_clause:
  assumes parsed: "read_expr fuel tab True 0 ts = Some (e,[])"
    and nonempty: "ts \<noteq> []" and comma: "last ts \<noteq> ty_sym '',''"
    and stop: "stopped_suffix 4 rest"
  shows "read_if_clause p_fuel tab (read_expr (Suc (Suc fuel)) tab False 4)
    (Group Round ts # rest) = Some ((None,e),rest)"
  using grouped_if_chain_value[OF parsed nonempty comma stop]
  by (simp add: read_if_clause_def token_name_def apfst_def del: read_expr.simps)

lemma read_grouped_binding_chain_clause:
  assumes pattern: "read_pattern p_fuel tab ps = Some p" and sep: "ty_sym ''='' \<notin> set ps"
    and parsed: "read_expr fuel tab True 0 ts = Some (e,[])"
    and nonempty: "ts \<noteq> []" and comma: "last ts \<noteq> ty_sym '',''"
    and stop: "stopped_suffix 4 rest"
  shows "read_if_clause p_fuel tab (read_expr (Suc (Suc fuel)) tab False 4)
      (token_name ''let'' # ps @ ty_sym ''='' # Group Round ts # rest) = Some ((Some p,e),rest)"
proof -
  let ?rhs = "read_expr (Suc (Suc fuel)) tab False 4"
  have e: "?rhs (Group Round ts # rest) = Some (e,rest)"
    by (rule grouped_if_chain_value[OF parsed nonempty comma stop])
  have bound: "read_if_let p_fuel tab ?rhs (ps @ ty_sym ''='' # Group Round ts # rest) = Some ((p,e),rest)"
    unfolding read_if_let_def if_let_split_at_equals[OF sep]
    by (simp add: e pattern after_token_def ty_sym_def del: read_expr.simps)
  show ?thesis using bound by (simp add: read_if_clause_def apfst_def token_name_def del: read_expr.simps)
qed

lemma stops_before_next_if_clause:
  "stopped_suffix 4 (ty_sym ''&&'' # rest)"
proof -
  have "read_operator ''&&'' = Some (OpAnd,3)" by eval
  then show ?thesis by (simp add: ty_sym_def assignment_tokens_def)
qed

lemma stops_before_if_branch:
  "stopped_suffix 4 (Group Curly body # rest)"
  by simp

definition if_chain_tokens where
  "if_chain_tokens clauses = join_tokens (ty_sym ''&&'') (map fst clauses)"

private lemma start_chain_separator [simp]:
  "ty_starts (ty_sym ''&&'') (ty_sym ''&&'' # rest)"
  by (simp add: ty_sym_def)

lemma read_joined_if_chain:
  assumes nonempty: "clauses \<noteq> []" and budget: "length clauses \<le> n"
    and clause: "\<And>ts c tail. (ts,c) \<in> set clauses \<Longrightarrow> stopped_suffix 4 tail \<Longrightarrow>
       reader (ts @ tail) = Some (c,tail)"
  shows "read_if_chain n reader (if_chain_tokens clauses @ Group Curly body # rest) =
      Some (map snd clauses, Group Curly body # rest)"
  using nonempty budget clause
proof (induction clauses arbitrary: n)
  case Nil
  then show ?case by simp
next
  case (Cons q qs)
  obtain ts c where first: "q = (ts,c)" by (cases q)
  obtain fuel where n: "n = Suc fuel" using Cons.prems(2) by (cases n; auto)
  show ?case
  proof (cases qs)
    case Nil
    have clause: "reader (ts @ Group Curly body # rest) = Some (c,Group Curly body # rest)"
      by (rule Cons.prems(3)[OF _ stops_before_if_branch]; simp add: first)
    show ?thesis unfolding n Nil first if_chain_tokens_def
      by (subst read_if_chain.simps(2); simp add: clause ty_sym_def del: read_if_chain.simps)
  next
    case (Cons second more)
    have not_empty: "qs \<noteq> []" unfolding Cons by simp
    have size: "length qs \<le> fuel" using Cons.prems(2) unfolding n by simp
    have member: "\<And>ts c. (ts,c) \<in> set qs \<Longrightarrow> (ts,c) \<in> set (q # qs)" by simp
    have rest: "read_if_chain fuel reader (if_chain_tokens qs @ Group Curly body # rest) =
        Some (map snd qs,Group Curly body # rest)"
      by (rule Cons.IH[OF not_empty size]; rule Cons.prems(3)[OF member])
    let ?continued = "ty_sym ''&&'' # if_chain_tokens qs @ Group Curly body # rest"
    have clause: "reader (ts @ ?continued) = Some (c,?continued)"
      by (rule Cons.prems(3)[OF _ stops_before_next_if_clause]; simp add: first)
    have joined: "if_chain_tokens (q # qs) @ Group Curly body # rest = ts @ ?continued"
      unfolding if_chain_tokens_def first using not_empty by (simp add: append_assoc)
    show ?thesis unfolding n joined
      by (subst read_if_chain.simps(2); simp only: first clause Option.bind.simps prod.case
        start_chain_separator if_True list.sel rest option.map list.map snd_conv apfst_conv)
  qed
qed

lemma read_if_condition_with_let_chain:
  assumes starts: "list_ex ((=) (token_name ''let'')) tokens"
    and read: "read_if_chain (Suc (length tokens)) (read_if_clause fuel tab strong) tokens = Some (clauses,rest)"
    and many: "length clauses > 1" and binds: "list_ex (\<lambda>(p,_). p \<noteq> None) clauses"
  shows "read_if_condition fuel tab weak strong tokens = Some (EIfLetChain clauses,rest)"
  using assms unfolding read_if_condition_def by (simp add: Let_def del: read_if_chain.simps)

definition chain_clause_prefix_text where
  "chain_clause_prefix_text p = case_option [] (\<lambda>head. ''let '' @ parameter_head_text head @ '' = '') p"

definition chain_clause_prefix_tokens where
  "chain_clause_prefix_tokens p = case_option [] (\<lambda>head. token_name ''let'' #
        parameter_head_tokens head @ [ty_sym ''='']) p"

definition chain_clause_prefix_steps where
  "chain_clause_prefix_steps p = case_option 0 (\<lambda>head. 5 + parameter_head_steps head) p"

definition chain_clause_text where
  "chain_clause_text x = chain_clause_prefix_text (fst x) @ parens (binary_text 0 (snd x))"

definition chain_clause_tokens where
  "chain_clause_tokens x = chain_clause_prefix_tokens (fst x) @ [Group Round (binary_tokens 0 (snd x))]"

definition chain_clause_steps where
  "chain_clause_steps x = chain_clause_prefix_steps (fst x) + (2 + binary_steps 0 (snd x))"

definition chain_clause_ast where
  "chain_clause_ast x = (map_option parameter_pattern (fst x), binary_ast (snd x))"

definition chain_clause_valid where
  "chain_clause_valid tab x = (all_opt (parameter_head_valid tab) (fst x) \<and> binary_tree_valid tab (snd x))"

lemma read_canonical_chain_clause:
  assumes clause: "chain_clause_valid tab x" and stop: "stopped_suffix 4 rest"
    and budget: "4 * weight (binary_tokens 0 (snd x)) + 2 \<le> n"
    and positive: "0 < p_fuel"
  shows "read_if_clause p_fuel tab (read_expr (Suc (Suc n)) tab False 4)
          (chain_clause_tokens x @ rest) = Some (chain_clause_ast x,rest)"
proof -
  obtain p g where x: "x = (p,g)" by (cases x)
  have valid: "binary_tree_valid tab g" and p: "all_opt (parameter_head_valid tab) p"
    using clause unfolding x chain_clause_valid_def by simp_all
  have fuel: "4 * weight (binary_tokens 0 g) + 2 \<le> n" using budget unfolding x by simp
  have boundary: "operator_boundary 0 []" by simp
  have e: "read_expr n tab True 0 (binary_tokens 0 g) = Some (binary_ast g,[])"
    using read_binary_tokens[OF valid fuel boundary] by (simp only: append_Nil2)
  have nonempty: "binary_tokens 0 g \<noteq> []" by (rule binary_tokens_nonempty)
  have no_comma: "last (binary_tokens 0 g) \<noteq> ty_sym '',''"
    using tokens_no_comma[of 0 g] last_in_set[OF nonempty] by metis
  show ?thesis
  proof (cases p)
    case None
    show ?thesis using read_grouped_boolean_chain_clause[OF e nonempty no_comma stop, of p_fuel]
      unfolding x None by (simp only: chain_clause_tokens_def chain_clause_prefix_tokens_def chain_clause_ast_def
        fst_conv snd_conv option.case option.map append_Nil append_Cons)
  next
    case (Some head)
    have valid_head: "parameter_head_valid tab head" using p unfolding Some all_opt_def by simp
    obtain f where positive: "p_fuel = Suc f" using positive by (cases p_fuel; auto)
    have pat: "read_pattern p_fuel tab (parameter_head_tokens head) = Some (parameter_pattern head)"
      unfolding positive by (rule read_parameter_head[OF valid_head])
    have separator: "ty_sym ''='' \<notin> set (parameter_head_tokens head)"
    proof (cases head)
      case Anonymous
      then show ?thesis by (simp add: ty_sym_def)
    next
      case (Named m s i)
      show ?thesis unfolding Named by (cases m; simp add: ty_sym_def)
    qed
    show ?thesis using read_grouped_binding_chain_clause[OF pat separator e nonempty no_comma stop]
      unfolding x Some by (simp only: chain_clause_tokens_def chain_clause_prefix_tokens_def chain_clause_ast_def
        fst_conv snd_conv option.case option.map append_Nil append_Cons append_assoc)
  qed
qed

private lemma scan_let_clause_head:
  assumes valid: "parameter_head_valid tab p" and after: "\<not> lx_space c"
  shows "lx_scan ((5 + parameter_head_steps p) + n) ((''let '' @ parameter_head_text p @ '' = '') @ c # rest) a st =
      lx_scan n (c # rest) (rev (token_name ''let'' # parameter_head_tokens p @ [ty_sym ''='']) @ a) st"
proof -
  let ?value = "c # rest"
  let ?eq = "'' = '' @ ?value"
  let ?pattern = "parameter_head_text p @ ?eq"
  let ?acc = "token_name ''let'' # a"
  let ?fuel = "parameter_head_steps p + Suc (Suc (Suc n))"
  have ident: "printed_identifier ''let''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  obtain first tail where p: "?pattern = first # tail" and first: "\<not> lx_space first"
  proof (cases p)
    case Anonymous
    show ?thesis by (rule that[of "CHR ''_''" ?eq]; simp add: Anonymous lx_space_def)
  next
    case (Named m s i)
    have name: "printed_identifier s" using valid unfolding Named by simp
    obtain x xs where sx: "s = x # xs" and x: "\<not> lx_space x"
      using name by (cases s; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)
    show ?thesis
    proof (cases m)
      case Shared
      show ?thesis by (rule that[of x "xs @ ?eq"]; simp add: Named Shared sx x)
    next
      case Mut
      show ?thesis by (rule that[of "CHR ''m''" "''ut '' @ s @ ?eq"]; simp add: Named Mut lx_space_def)
    qed
  qed
  have keyword: "lx_scan (Suc (Suc ?fuel)) (''let '' @ ?pattern) a st =
      lx_scan ?fuel ?pattern ?acc st"
  proof -
    have read: "lx_scan (Suc (Suc ?fuel)) (''let'' @ CHR '' '' # ?pattern) a st =
        lx_scan (Suc ?fuel) (CHR '' '' # ?pattern) ?acc st"
      unfolding token_name_def by (rule scan_printed_identifier_at_separator[OF ident]; simp)
    show ?thesis using read unfolding p by (simp only: append_Cons append_Nil scan_space[OF first])
  qed
  have pat: "lx_scan ?fuel ?pattern ?acc st =
       lx_scan (Suc (Suc (Suc n))) ?eq (rev (parameter_head_tokens p) @ ?acc) st"
    using scan_parameter_head[OF valid, of "CHR '' ''" "Suc (Suc (Suc n))" "CHR ''='' # CHR '' '' # ?value" ?acc st]
    by (simp only: append_Cons append_Nil simp_thms)
  have assign: "lx_scan (Suc (Suc (Suc n))) ?eq (rev (parameter_head_tokens p) @ ?acc) st =
      lx_scan n ?value (ty_sym ''='' # rev (parameter_head_tokens p) @ ?acc) st"
    by (rule scan_assignment_separator[OF after])
  have steps: "(5 + parameter_head_steps p) + n = Suc (Suc ?fuel)" by arith
  show ?thesis using trans[OF keyword trans[OF pat assign]]
    by (simp only: steps append_assoc append_Cons append_Nil rev_append rev.simps)
qed

lemma scan_canonical_chain_clause:
  assumes clause: "chain_clause_valid tab x"
  shows "lx_scan (chain_clause_steps x + n) (chain_clause_text x @ CHR '' '' # rest) a st =
       lx_scan n (CHR '' '' # rest) (rev (chain_clause_tokens x) @ a) st"
proof -
  obtain p g where x: "x = (p,g)" by (cases x)
  have ready: "binary_tree_valid tab g" and p: "all_opt (parameter_head_valid tab) p"
    using clause unfolding x chain_clause_valid_def by simp_all
  let ?guard = "parens (binary_text 0 g) @ CHR '' '' # rest"
  let ?fuel = "2 + binary_steps 0 g + n"
  let ?acc = "rev (chain_clause_prefix_tokens p) @ a"
  have head: "lx_scan (chain_clause_prefix_steps p + ?fuel) (chain_clause_prefix_text p @ ?guard) a st =
      lx_scan ?fuel ?guard ?acc st"
  proof (cases p)
    case None
    show ?thesis unfolding None chain_clause_prefix_steps_def chain_clause_prefix_text_def
      chain_clause_prefix_tokens_def by (simp del: lx_scan.simps)
  next
    case (Some h)
    have h: "parameter_head_valid tab h" using p unfolding Some all_opt_def by simp
    have start: "\<not> lx_space (CHR ''('')" by (simp add: lx_space_def)
    show ?thesis using scan_let_clause_head[OF h start, of ?fuel "binary_text 0 g @ '')'' @ CHR '' '' # rest" a st]
      unfolding Some chain_clause_prefix_steps_def chain_clause_prefix_text_def
        chain_clause_prefix_tokens_def by (simp only: option.case parens_def enclosure_def append_Cons append_Nil append_assoc)
  qed
  have guard: "lx_scan ?fuel ?guard ?acc st =
      lx_scan n (CHR '' '' # rest) (Group Round (binary_tokens 0 g) # ?acc) st"
    using scans[OF scans_as_round[OF binary_lexes[OF ready, of 0]] space_ending, of n rest ?acc st]
    by (simp only: parens_def enclosure_def append_Cons append_Nil rev.simps add.commute)
  show ?thesis using trans[OF head guard]
    unfolding x chain_clause_steps_def chain_clause_text_def chain_clause_tokens_def
    by (simp only: fst_conv snd_conv append_assoc add.assoc rev_append rev.simps append_Cons append_Nil)
qed

definition printed_if_chain_text where
  "printed_if_chain_text fs = text_join '' && '' (map chain_clause_text fs)"

definition printed_if_chain_tokens where
  "printed_if_chain_tokens fs = join_tokens (ty_sym ''&&'') (map chain_clause_tokens fs)"

fun printed_if_chain_steps where
  "printed_if_chain_steps [] = 0"
| "printed_if_chain_steps (f # fs) =
     chain_clause_steps f + (if fs = [] then 0 else 3 + printed_if_chain_steps fs)"

lemma canonical_chain_clause_start:
  "\<exists>c cs. chain_clause_text f = c # cs \<and> \<not> lx_space c"
  by (cases "fst f"; simp add: chain_clause_text_def chain_clause_prefix_text_def
        parens_def enclosure_def lx_space_def)

private lemma scan_if_chain_separator:
  assumes "\<not> lx_space c"
  shows "lx_scan (Suc (Suc (Suc n))) ('' && '' @ c # rest) a st =
    lx_scan n (c # rest) (ty_sym ''&&'' # a) st"
proof -
  have left: "\<not> lx_space (CHR ''&'')" by (simp add: lx_space_def)
  have operator_read: "lx_scan (Suc (Suc n)) (''&& '' @ c # rest) a st =
    lx_scan (Suc n) (CHR '' '' # c # rest) (ty_sym ''&&'' # a) st"
    by (subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def
          lx_punctuation_def lx_delim_def ty_sym_def spelling_view_def Let_def del: lx_scan.simps)
  show ?thesis using operator_read by (simp only: append_Cons append_Nil scan_space[OF left] scan_space[OF assms])
qed

lemma scan_canonical_if_chain:
  assumes "list_all (chain_clause_valid tab) fs"
  shows "lx_scan (printed_if_chain_steps fs + n) (printed_if_chain_text fs @ CHR '' '' # rest) a st =
      lx_scan n (CHR '' '' # rest) (rev (printed_if_chain_tokens fs) @ a) st"
  using assms
proof (induction fs arbitrary: n a)
  case Nil
  show ?case by (simp add: printed_if_chain_text_def printed_if_chain_tokens_def del: lx_scan.simps)
next
  case (Cons f fs)
  have valid: "chain_clause_valid tab f" and more: "list_all (chain_clause_valid tab) fs" using Cons.prems by simp_all
  show ?case
  proof (cases fs)
    case Nil
    show ?thesis using scan_canonical_chain_clause[OF valid, of n rest a st] unfolding Nil
      by (simp add: printed_if_chain_text_def printed_if_chain_tokens_def del: lx_scan.simps)
  next
    case (Cons g gs)
    have nonempty: "fs \<noteq> []" unfolding Cons by simp
    let ?text = "printed_if_chain_text fs"
    let ?rhs = "?text @ CHR '' '' # rest"
    let ?acc = "rev (chain_clause_tokens f) @ a"
    let ?n = "printed_if_chain_steps fs + n"
    obtain c cs where start: "chain_clause_text g = c # cs" and c: "\<not> lx_space c"
      using canonical_chain_clause_start[of g] by blast
    obtain d ds where following: "?text = d # ds" and d: "\<not> lx_space d"
      using start c unfolding Cons printed_if_chain_text_def by (cases gs; auto)
    have head: "lx_scan (chain_clause_steps f + Suc (Suc (Suc ?n)))
       (chain_clause_text f @ '' && '' @ ?rhs) a st =
       lx_scan (Suc (Suc (Suc ?n))) ('' && '' @ ?rhs) ?acc st"
      using scan_canonical_chain_clause[OF valid, of "Suc (Suc (Suc ?n))" "''&& '' @ ?rhs" a st]
      by (simp only: append_Cons append_Nil)
    have space: "lx_scan (Suc (Suc (Suc ?n))) ('' && '' @ ?rhs) ?acc st =
      lx_scan ?n ?rhs (ty_sym ''&&'' # ?acc) st"
      using scan_if_chain_separator[OF d, of ?n "ds @ CHR '' '' # rest" ?acc st]
      unfolding following by (simp only: append_Cons append_Nil)
    have last: "lx_scan ?n ?rhs (ty_sym ''&&'' # ?acc) st =
       lx_scan n (CHR '' '' # rest) (rev (printed_if_chain_tokens fs) @ ty_sym ''&&'' # ?acc) st"
      by (rule Cons.IH[OF more])
    have layout: "printed_if_chain_text (f # fs) = chain_clause_text f @ '' && '' @ ?text"
      unfolding printed_if_chain_text_def by (simp only: list.map text_join.simps(2) map_is_Nil_conv nonempty if_False)
    have tokens: "printed_if_chain_tokens (f # fs) =
       chain_clause_tokens f @ ty_sym ''&&'' # printed_if_chain_tokens fs"
      unfolding printed_if_chain_tokens_def by (simp only: list.map join_tokens.simps(2) map_is_Nil_conv nonempty if_False)
    have steps: "printed_if_chain_steps (f # fs) + n = chain_clause_steps f + Suc (Suc (Suc ?n))"
      by (simp only: printed_if_chain_steps.simps(2) nonempty if_False; arith)
    show ?thesis unfolding layout tokens steps
      using trans[OF head trans[OF space last]] by (simp only: append_assoc rev_append rev.simps append_Cons append_Nil)
  qed
qed

lemma canonical_if_chain_count:
  "length fs \<le> length (printed_if_chain_tokens fs)"
proof (induction fs)
  case Nil
  then show ?case by (simp add: printed_if_chain_tokens_def)
next
  case (Cons f fs)
  then show ?case unfolding printed_if_chain_tokens_def chain_clause_tokens_def
    by (cases fs; simp)
qed

lemma read_canonical_if_chain:
  assumes forms: "list_all (chain_clause_valid tab) fs" and nonempty: "fs \<noteq> []"
    and budget: "4 * weight (printed_if_chain_tokens fs) + 2 \<le> n"
    and positive: "0 < p_fuel" and length: "length fs \<le> k"
  shows "read_if_chain k (read_if_clause p_fuel tab (read_expr (Suc (Suc n)) tab False 4))
      (printed_if_chain_tokens fs @ Group Curly body # rest) =
      Some (map chain_clause_ast fs,Group Curly body # rest)"
proof -
  let ?data = "map (\<lambda>form. (chain_clause_tokens form,chain_clause_ast form)) fs"
  let ?reader = "read_if_clause p_fuel tab (read_expr (Suc (Suc n)) tab False 4)"
  have words: "if_chain_tokens ?data = printed_if_chain_tokens fs"
    by (simp add: if_chain_tokens_def printed_if_chain_tokens_def map_map comp_def)
  have ast: "map snd ?data = map chain_clause_ast fs" by (simp add: map_map comp_def)
  have data: "?data \<noteq> []" "length ?data \<le> k" using nonempty length by simp_all
  show ?thesis unfolding words[symmetric] ast[symmetric]
  proof (rule read_joined_if_chain[OF data])
    fix ts node tail
    assume mem: "(ts,node) \<in> set ?data" and stop: "stopped_suffix 4 tail"
    obtain form where f: "form \<in> set fs" "chain_clause_tokens form = ts" "chain_clause_ast form = node"
      using mem by auto
    have valid: "chain_clause_valid tab form" using forms f(1) unfolding list_all_iff by blast
    have piece: "chain_clause_tokens form \<in> set (map chain_clause_tokens fs)" using f(1) by auto
    have mass: "weight (chain_clause_tokens form) \<le> weight (printed_if_chain_tokens fs)"
      unfolding printed_if_chain_tokens_def by (rule weight_join_contains[OF piece])
    have bound: "weight (binary_tokens 0 (snd form)) \<le> weight (chain_clause_tokens form)"
      unfolding chain_clause_tokens_def by (simp only: weight_append group_token_count weight_nil_cons; arith)
    have fuel: "4 * weight (binary_tokens 0 (snd form)) + 2 \<le> n" using budget mass bound by arith
    show "?reader (ts @ tail) = Some (node,tail)"
      using read_canonical_chain_clause[OF valid stop fuel positive] unfolding f(2,3) .
  qed
qed

definition if_chain_block_tokens where
  "if_chain_block_tokens fs yes =
     token_name ''if'' # printed_if_chain_tokens fs @ [Group Curly (printed_block_tokens yes)]"

definition if_chain_block_text where
  "if_chain_block_text fs yes =
     ''if '' @ printed_if_chain_text fs @ '' '' @ braces (printed_block_content yes)"

definition if_chain_block_steps where
  "if_chain_block_steps fs yes = 3 + printed_if_chain_steps fs + printed_brace_steps yes"

definition if_chain_expression where
  "if_chain_expression fs yes alt =
    \<lparr>printed_control_ast = expr_node (EIfLetChain (map chain_clause_ast fs) (printed_block_ast yes)
         (map_option printed_else_ast alt)),
     printed_control_text = if_chain_block_text fs yes @ case_option [] printed_else_text alt,
     printed_control_tokens = if_chain_block_tokens fs yes @ case_option [] printed_else_tokens alt,
     printed_control_steps = if_chain_block_steps fs yes + case_option 0 printed_else_steps alt\<rparr>"

private lemma printed_if_chain_starts:
  assumes "fs \<noteq> []"
  obtains c cs where "printed_if_chain_text fs = c # cs" "\<not> lx_space c"
proof -
  obtain f more where fs: "fs = f # more" using assms by (cases fs; auto)
  obtain c cs where first: "chain_clause_text f = c # cs" "\<not> lx_space c"
    using canonical_chain_clause_start[of f] by blast
  show thesis unfolding fs printed_if_chain_text_def
    using first by (cases more; auto intro: that[unfolded fs printed_if_chain_text_def])
qed

private lemma scan_if_chain_block:
  assumes forms: "list_all (chain_clause_valid tab) fs" "fs \<noteq> []"
    and body: "printed_block_valid tab yes"
  shows "lx_scan (if_chain_block_steps fs yes + n) (if_chain_block_text fs yes @ rest) a st =
    lx_scan n rest (rev (if_chain_block_tokens fs yes) @ a) st"
proof -
  let ?chain = "printed_if_chain_text fs"
  let ?body = "braces (printed_block_content yes)"
  let ?suffix = "?chain @ CHR '' '' # ?body @ rest"
  let ?acc = "token_name ''if'' # a"
  let ?after = "rev (printed_if_chain_tokens fs) @ ?acc"
  let ?b = "printed_brace_steps yes + n"
  let ?k = "printed_if_chain_steps fs + Suc ?b"
  obtain c cs where front: "?chain = c # cs" and c: "\<not> lx_space c"
    using printed_if_chain_starts[OF forms(2)] by blast
  have read_head: "lx_scan (Suc (Suc ?k)) (''if '' @ ?suffix) a st = lx_scan ?k ?suffix ?acc st"
    using scan_keyword_and_space[of "''if''" c ?k "cs @ CHR '' '' # ?body @ rest" a st] c
    unfolding front by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def
         del: lx_scan.simps)
  have join: "lx_scan ?k ?suffix ?acc st =
      lx_scan (Suc ?b) (CHR '' '' # ?body @ rest) ?after st"
    by (rule scan_canonical_if_chain[OF forms(1)])
  obtain bs where brace: "?body = CHR ''{'' # bs"
    by (cases "printed_block_content yes = []"; auto simp: braces_def)
  have nonspace: "\<not> lx_space (CHR ''{'')" by (simp add: lx_space_def)
  have read_body: "lx_scan (Suc ?b) (CHR '' '' # ?body @ rest) ?after st =
      lx_scan n rest (Group Curly (printed_block_tokens yes) # ?after) st"
    using scan_printed_braces[OF body, of n rest ?after st] unfolding brace
    by (simp only: append_Cons scan_space[OF nonspace])
  have limit: "if_chain_block_steps fs yes + n = Suc (Suc ?k)"
    unfolding if_chain_block_steps_def by arith
  show ?thesis using trans[OF read_head trans[OF join read_body]]
    unfolding limit if_chain_block_text_def if_chain_block_tokens_def
    by (simp only: append_assoc append_Cons append_Nil rev_append rev.simps)
qed

private lemma if_chain_clause_head:
  assumes "list_ex (\<lambda>(p,_). p \<noteq> None) (map chain_clause_ast fs)"
  shows "token_name ''let'' \<in> set (printed_if_chain_tokens fs)"
proof -
  obtain f where f: "f \<in> set fs" "fst f \<noteq> None"
    using assms unfolding list_ex_iff chain_clause_ast_def by (auto simp: case_prod_unfold split: option.splits)
  obtain p where p: "fst f = Some p" using f(2) by (cases "fst f"; auto)
  have clause: "token_name ''let'' \<in> set (chain_clause_tokens f)"
    by (simp add: chain_clause_tokens_def chain_clause_prefix_tokens_def p)
  have member: "chain_clause_tokens f \<in> set (map chain_clause_tokens fs)" using f(1) by simp
  have joined_member: "xs \<in> set xss \<Longrightarrow> tok \<in> set xs \<Longrightarrow> tok \<in> set (join_tokens sep xss)"
    for xs xss tok sep
    by (induction xss; auto split: if_splits)
  show ?thesis unfolding printed_if_chain_tokens_def by (rule joined_member[OF member clause])
qed

private lemma read_if_chain_with_closed_branches:
  assumes forms: "list_all (chain_clause_valid tab) fs" "1 < length fs"
    and bind: "list_ex (\<lambda>(p,_). p \<noteq> None) (map chain_clause_ast fs)"
    and yes: "printed_block_valid tab yes" and alt: "all_opt (printed_alternate_valid tab) alt"
    and stop: "\<not> ty_starts (token_name ''else'') rest"
    and budget: "4 * weight (printed_control_tokens (if_chain_expression fs yes alt)) + 1 \<le> fuel"
  shows "read_prefix fuel tab records (printed_control_tokens (if_chain_expression fs yes alt) @ rest) =
    Some (printed_control_ast (if_chain_expression fs yes alt),rest)"
proof -
  let ?condition = "printed_if_chain_tokens fs"
  let ?yes = "printed_block_tokens yes"
  let ?other = "case_option [] printed_else_tokens alt"
  let ?tail = "?other @ rest"
  let ?tokens = "?condition @ Group Curly ?yes # ?tail"
  let ?pattern_fuel = "ty_fuel (token_name ''if'' # ?tokens)"
  have mass: "weight (printed_control_tokens (if_chain_expression fs yes alt)) =
      2 + weight ?condition + weight ?yes + weight ?other"
    by (simp only: if_chain_expression_def printed_block_expression.select_convs if_chain_block_tokens_def
        append_Cons append_Nil weight_nil_cons weight_append group_token_count token_name_def ty_node_count.simps; arith)
  have minimum: "3 \<le> fuel" using budget unfolding mass by arith
  obtain n where n: "fuel = 3 + n" using minimum by (auto simp: le_iff_add)
  have fuel: "fuel = Suc (Suc (Suc n))" unfolding n by simp
  have enough: "4 * weight ?condition + 2 \<le> n" and total: "4 * weight ?yes + 4 \<le> Suc (Suc n)"
    using budget unfolding mass fuel by (simp only: add_mult_distrib2; arith)+
  have nonempty: "fs \<noteq> []" using forms(2) by auto
  have positive: "0 < ?pattern_fuel" by (simp add: ty_fuel_def)
  have size: "length fs \<le> Suc (length ?tokens)" using canonical_if_chain_count[of fs] by simp
  have chain: "read_if_chain (Suc (length ?tokens))
      (read_if_clause ?pattern_fuel tab (read_expr (Suc (Suc n)) tab False 4)) ?tokens =
      Some (map chain_clause_ast fs,Group Curly ?yes # ?tail)"
    by (rule read_canonical_if_chain[OF forms(1) nonempty enough positive size])
  have starts: "list_ex ((=) (token_name ''let'')) ?tokens"
    using if_chain_clause_head[OF bind] by (simp add: list_ex_iff)
  have many: "1 < length (map chain_clause_ast fs)" using forms(2) by simp
  have branch: "read_if_condition ?pattern_fuel tab (read_expr (Suc (Suc n)) tab False 0)
        (read_expr (Suc (Suc n)) tab False 4) ?tokens =
        Some (EIfLetChain (map chain_clause_ast fs),Group Curly ?yes # ?tail)"
    by (rule read_if_condition_with_let_chain[OF starts chain many bind])
  have block: "read_rust_block (Suc (Suc n)) tab ?yes = Some (printed_block_ast yes)"
    by (rule printed_block_fuel_applies[OF yes total])
  have other: "read_if_else (Suc (Suc n)) tab ?tail = Some (map_option printed_else_ast alt,rest)"
  proof (cases alt)
    case None
    show ?thesis using read_if_missing_else[OF stop, of "Suc n" tab] unfolding None
      by (simp only: option.case option.map append_Nil)
  next
    case (Some choice)
    have ready: "printed_alternate_valid tab choice" using alt unfolding Some all_opt_def by simp
    have cost: "4 * weight (printed_else_tokens choice) + 1 \<le> Suc (Suc n)"
      using budget[unfolded mass fuel, unfolded Some option.case] by (simp only: add_mult_distrib2; arith)
    show ?thesis using alternate_reads[OF ready stop cost] unfolding Some
      by (simp only: option.case option.map)
  qed
  have strong: "Suc (precedence OpAnd) = 4" by eval
  show ?thesis using read_if_prefix[OF branch[folded strong] block other]
    by (simp only: fuel if_chain_expression_def printed_block_expression.select_convs if_chain_block_tokens_def
         append_assoc append_Cons append_Nil)
qed

private lemma chain_clause_layout:
  assumes "chain_clause_valid tab f"
  shows "if_clause_text tab (map_prod id (expression_text tab 0) (chain_clause_ast f)) = chain_clause_text f"
proof -
  obtain p guard where f: "f = (p,guard)" by (cases f)
  have guard: "binary_tree_valid tab guard" and pattern: "all_opt (parameter_head_valid tab) p"
    using assms unfolding f chain_clause_valid_def by simp_all
  show ?thesis
  proof (cases p)
    case None
    then show ?thesis unfolding f by (simp add: chain_clause_ast_def if_clause_text_def chain_clause_text_def
         chain_clause_prefix_text_def print_binary[OF guard])
  next
    case (Some head)
    have valid: "parameter_head_valid tab head" using pattern unfolding Some all_opt_def by simp
    have layout: "''let '' @ pattern_text tab (parameter_pattern head) @ '' = '' =
        ''let '' @ parameter_head_text head @ '' = ''"
      using print_if_let_head[OF valid] by (simp add: if_let_head_text_def)
    show ?thesis unfolding f Some
      by (simp only: chain_clause_ast_def if_clause_text_def chain_clause_text_def chain_clause_prefix_text_def
          fst_conv snd_conv option.map option.case prod.case map_prod_simp id_apply layout print_binary[OF guard])
  qed
qed

private lemma chain_clause_steps_bound:
  assumes "chain_clause_valid tab f"
  shows "chain_clause_steps f \<le> length (chain_clause_text f)"
proof -
  obtain p guard where f: "f = (p,guard)" by (cases f)
  have guard: "binary_tree_valid tab guard" and pattern: "all_opt (parameter_head_valid tab) p"
    using assms unfolding f chain_clause_valid_def by simp_all
  have prefix: "chain_clause_prefix_steps p \<le> length (chain_clause_prefix_text p)"
  proof (cases p)
    case None
    then show ?thesis by (simp add: chain_clause_prefix_steps_def chain_clause_prefix_text_def)
  next
    case (Some head)
    have bound: "chain_clause_prefix_steps (Some head) \<le> length (chain_clause_prefix_text (Some head))"
    proof (cases head)
      case Anonymous
      then show ?thesis by (simp add: chain_clause_prefix_steps_def chain_clause_prefix_text_def)
    next
      case (Named mut name id)
      then show ?thesis by (cases mut; simp add: chain_clause_prefix_steps_def chain_clause_prefix_text_def)
    qed
    show ?thesis unfolding Some by (rule bound)
  qed
  show ?thesis using prefix binary_fuel[OF guard, of 0] unfolding f
    by (simp add: chain_clause_steps_def chain_clause_text_def parens_def enclosure_def; arith)
qed

private lemma printed_if_chain_steps_bound:
  assumes "list_all (chain_clause_valid tab) fs"
  shows "printed_if_chain_steps fs \<le> length (printed_if_chain_text fs)"
  using assms
proof (induction fs)
  case Nil
  show ?case by (simp add: printed_if_chain_text_def)
next
  case (Cons f fs)
  have head: "chain_clause_steps f \<le> length (chain_clause_text f)"
    using Cons.prems by (intro chain_clause_steps_bound[where tab=tab]; simp)
  show ?case using Cons.IH Cons.prems head unfolding printed_if_chain_text_def
    by (cases "fs = []"; simp)
qed

lemma if_chain_expression_valid:
  assumes forms: "list_all (chain_clause_valid tab) fs" and many: "1 < length fs"
    and bind: "list_ex (\<lambda>(p,_). p \<noteq> None) (map chain_clause_ast fs)"
    and yes: "printed_block_valid tab yes" and alt: "all_opt (printed_alternate_valid tab) alt"
  shows "printed_control_valid tab (if_chain_expression fs yes alt)"
proof -
  let ?f = "if_chain_expression fs yes alt"
  let ?ast = "printed_control_ast ?f"
  let ?text = "printed_control_text ?f"
  let ?ts = "printed_control_tokens ?f"
  let ?steps = "printed_control_steps ?f"
  let ?then_text = "if_chain_block_text fs yes"
  let ?then_tokens = "if_chain_block_tokens fs yes"
  let ?then_steps = "if_chain_block_steps fs yes"
  let ?else_text = "case_option [] printed_else_text alt"
  let ?else_tokens = "case_option [] printed_else_tokens alt"
  let ?else_steps = "case_option 0 printed_else_steps alt"
  have nonempty: "fs \<noteq> []" using many by auto
  have block: "block_expression ?ast" by (simp add: if_chain_expression_def expr_node_def)
  have starts: "?ts \<noteq> []" "\<And>rest. starts_block_expression (?ts @ rest)"
    by (simp_all add: if_chain_expression_def if_chain_block_tokens_def token_name_def)
  have rendered: "?text \<noteq> []" "\<not> lx_space (hd ?text)"
    by (simp_all add: if_chain_expression_def if_chain_block_text_def lx_space_def)
  have print_else: "else_text (map_option printed_else_ast alt)
      (map_option (expression_text tab 0 \<circ> printed_else_ast) alt) = ?else_text"
    using alt by (cases alt; simp add: all_opt_def alternate_printed; simp add: else_text_def)
  have layout: "map (if_clause_text tab) (map (map_prod id (expression_text tab 0)) (map chain_clause_ast fs)) =
        map chain_clause_text fs"
    using forms by (simp add: map_map comp_def map_eq_conv list_all_iff chain_clause_layout)
  have printed: "expression_text tab precedence ?ast = parenthesize precedence 0 ?text" for precedence
    using print_printed_block[OF yes] print_else layout
    by (simp only: if_chain_expression_def printed_block_expression.select_convs expr_node_def
        expression_text.simps expression_kind_text.simps if_chain_block_text_def printed_if_chain_text_def
        option.map_comp append_assoc append_Cons append_Nil)
  have read: "read_prefix n tab records (?ts @ rest) = Some (?ast,rest)"
    if "4 * weight ?ts + 1 \<le> n" "\<not> ty_starts (token_name ''else'') rest" for n records rest
    by (rule read_if_chain_with_closed_branches[OF forms many bind yes alt that(2,1)])
  have scan_alt: "lx_scan (?else_steps + n) (?else_text @ rest) a st =
      lx_scan n rest (rev ?else_tokens @ a) st" for n rest a st
    using alt by (cases alt; simp add: all_opt_def scan_printed_else del: lx_scan.simps)
  have scan: "lx_scan (?steps + n) (?text @ rest) a st = lx_scan n rest (rev ?ts @ a) st" for n rest a st
  proof -
    have first: "lx_scan (?then_steps + (?else_steps + n)) (?then_text @ (?else_text @ rest)) a st =
        lx_scan (?else_steps + n) (?else_text @ rest) (rev ?then_tokens @ a) st"
      by (rule scan_if_chain_block[OF forms nonempty yes])
    have last: "lx_scan (?else_steps + n) (?else_text @ rest) (rev ?then_tokens @ a) st =
        lx_scan n rest (rev ?else_tokens @ (rev ?then_tokens @ a)) st"
      by (rule scan_alt)
    show ?thesis unfolding if_chain_expression_def
      using trans[OF first last] by (simp only: printed_block_expression.select_convs append_assoc add.assoc rev_append)
  qed
  have then_braces: "printed_brace_steps yes \<le> length (braces (printed_block_content yes))"
    using printed_block_fuel[OF yes]
    by (cases "printed_block_content yes = []"; simp add: printed_brace_steps_def braces_def)
  have then_size: "?then_steps \<le> length ?then_text"
    using then_braces printed_if_chain_steps_bound[OF forms]
    unfolding if_chain_block_steps_def if_chain_block_text_def by (simp; arith)
  have else_size: "?else_steps \<le> length ?else_text"
  proof (cases alt)
    case None
    then show ?thesis by simp
  next
    case (Some branch)
    have valid: "printed_alternate_valid tab branch" using alt unfolding Some all_opt_def by simp
    show ?thesis using alternate_size[OF valid] unfolding Some
      by (simp add: printed_else_steps_def printed_else_text_def; arith)
  qed
  have cost: "?steps \<le> length ?text" using then_size else_size unfolding if_chain_expression_def by simp
  show ?thesis unfolding printed_control_valid_def using block starts rendered printed read scan cost by blast
qed

end

end
