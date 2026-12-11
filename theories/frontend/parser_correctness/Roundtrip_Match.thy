theory Roundtrip_Match
  imports Roundtrip_Control_Expressions Roundtrip_Binding_Patterns
begin

context begin

lemma read_match_block_prefix:
  assumes subject: "read_expr k tab False 0 input = Some (e,Group Curly body # rest)"
    and arms: "read_arms k tab body = Some branches"
  shows "read_prefix (Suc k) tab records (token_name ''match'' # input) =
    Some (expr_node (EMatch e branches),rest)"
  by (subst read_prefix.simps(2); simp add: token_name_def Let_def read_lit_def
      subject arms take_block_def del: read_expr.simps read_arms.simps)

definition match_branch_head_tokens where
  "match_branch_head_tokens p g =
     p @ case_option [] (\<lambda>guard. token_name ''if'' # guard) g"

definition match_branch_tokens where
  "match_branch_tokens p g e = match_branch_head_tokens p g @ ty_sym ''=>'' # e"

private lemma split_absent_arm_marker:
  assumes atom: "sep = Atom kind word" and absent: "sep \<notin> set ts"
  shows "split_plain sep ts = (ts,[])"
  using absent
proof (induction ts)
  case Nil
  show ?case by simp
next
  case (Cons t ts)
  have other: "\<not> ty_same_atom sep t" using Cons.prems by (cases t; auto simp: atom)
  show ?case using Cons.IH Cons.prems other by (simp add: apfst_def)
qed

definition match_branch_suffix where
  "match_branch_suffix rest = (if rest = [] then [] else ty_sym '','' # rest)"

lemma read_printed_match_branch:
  assumes no_arrow: "ty_sym ''=>'' \<notin> set (match_branch_head_tokens p g)"
    and no_guard: "token_name ''if'' \<notin> set p" and pattern_start: "\<not> ty_starts (ty_sym ''|'') p"
    and pattern: "read_pattern (ty_fuel (match_branch_tokens p g e @ match_branch_suffix rest)) tab p = Some pat"
    and guard: "(case g of None \<Rightarrow> Some None
      | Some tokens \<Rightarrow> map_option Some (whole (read_expr k tab True 0) tokens)) = Some guard"
    and expr: "read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0)
       (e @ match_branch_suffix rest) = Some (result,match_branch_suffix rest)"
    and rest: "read_arms k tab rest = Some arms"
  shows "read_arms (Suc k) tab (match_branch_tokens p g e @ match_branch_suffix rest) =
    Some (Arm pat guard result # arms)"
proof -
  let ?head = "match_branch_head_tokens p g"
  let ?rhs = "e @ match_branch_suffix rest"
  let ?ts = "match_branch_tokens p g e @ match_branch_suffix rest"
  let ?marker = "case_option [] (\<lambda>guard. token_name ''if'' # guard) g"
  have lhs: "split_plain (ty_sym ''=>'') ?ts = (?head,ty_sym ''=>'' # ?rhs)"
    unfolding match_branch_tokens_def append_assoc append_Cons
    by (rule split_plain_before_separator[OF _ no_arrow]; simp add: ty_sym_def)
  have parts: "split_plain (token_name ''if'') ?head = (p,?marker)"
  proof (cases g)
    case None
    show ?thesis unfolding None match_branch_head_tokens_def option.case append_Nil2
      by (rule split_absent_arm_marker[OF _ no_guard]; simp add: token_name_def)
  next
    case (Some tokens)
    show ?thesis unfolding Some match_branch_head_tokens_def option.case
      by (rule split_plain_before_separator[OF _ no_guard]; simp add: token_name_def)
  qed
  have guard_read: "(if ?marker = [] then Some None else map_option Some (whole (read_expr k tab True 0) (tl ?marker))) =
        Some guard" using guard by (cases g; simp)
  have no_empty: "?ts \<noteq> []" by (simp add: match_branch_tokens_def)
  show ?thesis
    apply (subst read_arms.simps(2))
    using no_empty lhs parts guard_read pattern_start pattern expr rest
    by (cases "rest = []"; simp add: match_branch_suffix_def token_name_def ty_sym_def after_token_def Let_def del: read_arms.simps)
qed

end

record match_branch_form =
  branch_pattern_tokens :: "lexeme list"
  branch_guard_tokens :: "lexeme list option"
  branch_result_tokens :: "lexeme list"
  branch_pattern_ast :: pat
  branch_guard_ast :: "expr option"
  branch_result_ast :: expr

hide_const (open) match_branch_form.fields match_branch_form.more

context begin

definition printed_match_branch_ast where
  "printed_match_branch_ast f = Arm (branch_pattern_ast f) (branch_guard_ast f) (branch_result_ast f)"

definition printed_match_branch_tokens where
  "printed_match_branch_tokens f =
      match_branch_tokens (branch_pattern_tokens f) (branch_guard_tokens f) (branch_result_tokens f)"

definition match_branch_form_valid where
  "match_branch_form_valid tab f =
    (\<not> ty_starts (ty_sym ''|'') (branch_pattern_tokens f) \<and>
     token_name ''if'' \<notin> set (branch_pattern_tokens f) \<and>
     ty_sym ''=>'' \<notin> set (match_branch_head_tokens (branch_pattern_tokens f) (branch_guard_tokens f)) \<and>
     (\<forall>n. weight (branch_pattern_tokens f) + 1 \<le> n \<longrightarrow>
       read_pattern n tab (branch_pattern_tokens f) = Some (branch_pattern_ast f)) \<and>
     (\<forall>n. 4 * weight (printed_match_branch_tokens f) + 2 \<le> n \<longrightarrow>
       (case branch_guard_tokens f of None \<Rightarrow> Some None
         | Some tokens \<Rightarrow> map_option Some (whole (read_expr n tab True 0) tokens)) = Some (branch_guard_ast f)) \<and>
     (\<forall>n rest. 4 * weight (printed_match_branch_tokens f) + 2 \<le> n \<longrightarrow>
        read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
          (branch_result_tokens f @ match_branch_suffix rest) = Some (branch_result_ast f,match_branch_suffix rest)))"

fun printed_match_branch_list where
  "printed_match_branch_list [] = []"
| "printed_match_branch_list (f # fs) = printed_match_branch_tokens f @ match_branch_suffix (printed_match_branch_list fs)"

lemma read_certified_match_branch:
  assumes valid: "match_branch_form_valid tab f"
    and budget: "4 * weight (printed_match_branch_tokens f) + 2 \<le> fuel"
    and rest: "read_arms fuel tab rest = Some arms"
  shows "read_arms (Suc fuel) tab (printed_match_branch_tokens f @ match_branch_suffix rest) =
    Some (printed_match_branch_ast f # arms)"
proof -
  let ?p = "branch_pattern_tokens f"
  let ?g = "branch_guard_tokens f"
  let ?e = "branch_result_tokens f"
  let ?ts = "printed_match_branch_tokens f @ match_branch_suffix rest"
  let ?n = "ty_fuel ?ts"
  have prefix: "weight ?p \<le> weight ?ts"
    unfolding printed_match_branch_tokens_def match_branch_tokens_def match_branch_head_tokens_def
    by (simp only: weight_append; arith)
  have fuel: "?n = 2 * Suc (weight ?ts)" by (simp add: ty_fuel_def weight_def)
  have cost: "weight ?p + 1 \<le> ?n" unfolding fuel using prefix by arith
  have p: "read_pattern ?n tab ?p = Some (branch_pattern_ast f)"
    using valid cost unfolding match_branch_form_valid_def by blast
  have g: "(case ?g of None \<Rightarrow> Some None
     | Some tokens \<Rightarrow> map_option Some (whole (read_expr fuel tab True 0) tokens)) = Some (branch_guard_ast f)"
    using valid budget unfolding match_branch_form_valid_def by blast
  have e: "read_statement_expr (read_prefix fuel tab True) (read_suffix fuel tab True 0)
       (?e @ match_branch_suffix rest) = Some (branch_result_ast f,match_branch_suffix rest)"
    using valid budget unfolding match_branch_form_valid_def by blast
  have distinct: "ty_sym ''=>'' \<notin> set (match_branch_head_tokens ?p ?g)" "token_name ''if'' \<notin> set ?p"
    "\<not> ty_starts (ty_sym ''|'') ?p"
    using valid unfolding match_branch_form_valid_def by blast+
  show ?thesis unfolding printed_match_branch_tokens_def printed_match_branch_ast_def
    by (rule read_printed_match_branch[OF distinct p[unfolded printed_match_branch_tokens_def] g e rest])
qed

lemma read_joined_match_branches:
  assumes valid: "list_all (match_branch_form_valid tab) fs"
    and enough: "4 * weight (printed_match_branch_list fs) + 4 \<le> fuel"
  shows "read_arms fuel tab (printed_match_branch_list fs) = Some (map printed_match_branch_ast fs)"
  using assms
proof (induction fs arbitrary: fuel)
  case Nil
  then show ?case by (cases fuel; simp)
next
  case (Cons f fs)
  obtain n where fuel: "fuel = Suc n" using Cons.prems(2) by (cases fuel; auto)
  have mass: "weight (printed_match_branch_list (f # fs)) =
       weight (printed_match_branch_tokens f) + weight (match_branch_suffix (printed_match_branch_list fs))"
    by simp
  have first_pos: "0 < weight (printed_match_branch_tokens f)"
    unfolding printed_match_branch_tokens_def match_branch_tokens_def by (simp add: ty_sym_def)
  have tail_mass: "weight (printed_match_branch_list fs) \<le> weight (match_branch_suffix (printed_match_branch_list fs))"
    by (cases "printed_match_branch_list fs = []"; simp add: match_branch_suffix_def ty_sym_def)
  have first: "4 * weight (printed_match_branch_tokens f) + 2 \<le> n"
    and later: "4 * weight (printed_match_branch_list fs) + 4 \<le> n"
    using Cons.prems(2) first_pos tail_mass unfolding mass fuel by (simp only: add_mult_distrib2; arith)+
  have yes: "match_branch_form_valid tab f" "list_all (match_branch_form_valid tab) fs" using Cons.prems(1) by simp_all
  have rest: "read_arms n tab (printed_match_branch_list fs) = Some (map printed_match_branch_ast fs)"
    by (rule Cons.IH[OF yes(2) later])
  show ?case unfolding fuel printed_match_branch_list.simps list.map
    by (rule read_certified_match_branch[OF yes(1) first rest])
qed

end

record rendered_match_branch =
  rendered_branch_read :: match_branch_form
  rendered_branch_text :: string
  rendered_branch_steps :: nat

hide_const (open) rendered_match_branch.fields rendered_match_branch.more

context begin

definition rendered_branch_tokens :: "rendered_match_branch \<Rightarrow> lexeme list" where
  "rendered_branch_tokens f = printed_match_branch_tokens (rendered_branch_read f)"

definition rendered_branch_ast :: "rendered_match_branch \<Rightarrow> arm" where
  "rendered_branch_ast f = printed_match_branch_ast (rendered_branch_read f)"

definition rendered_branch_valid :: "symtab \<Rightarrow> rendered_match_branch \<Rightarrow> bool" where
  "rendered_branch_valid tab f = (match_branch_form_valid tab (rendered_branch_read f) \<and>
     arm_text tab (rendered_branch_ast f) = rendered_branch_text f \<and>
     scans_as (rendered_branch_steps f) (rendered_branch_text f) (rendered_branch_tokens f) \<and>
     (\<exists>c cs. rendered_branch_text f = c # cs \<and> \<not> lx_space c) \<and>
     rendered_branch_steps f \<le> length (rendered_branch_text f))"

private lemma printed_match_branch_nonempty:
  "printed_match_branch_tokens f \<noteq> []"
  by (simp add: printed_match_branch_tokens_def match_branch_tokens_def)

private lemma branch_list_nonempty:
  "printed_match_branch_list fs = [] \<longleftrightarrow> fs = []"
  by (cases fs; simp add: printed_match_branch_nonempty)

private lemma branch_list_as_join:
  "printed_match_branch_list fs = join_tokens (ty_sym '','') (map printed_match_branch_tokens fs)"
proof (induction fs)
  case Nil
  then show ?case by simp
next
  case (Cons f fs)
  have empty: "printed_match_branch_list fs = [] \<longleftrightarrow> fs = []"
    by (rule branch_list_nonempty)
  show ?case using Cons.IH by (cases fs; simp add: match_branch_suffix_def printed_match_branch_nonempty)
qed

definition rendered_match_arms_content where
  "rendered_match_arms_content fs = comma_join (map rendered_branch_text fs)"

definition rendered_match_arms_tokens where
  "rendered_match_arms_tokens fs = printed_match_branch_list (map rendered_branch_read fs)"

definition rendered_match_arms_brace_steps where
  "rendered_match_arms_brace_steps fs =
     (if rendered_match_arms_content fs = [] then 2 else comma_list_steps rendered_branch_steps fs + 4)"

private lemma scan_rendered_match_arms:
  assumes valid: "list_all (rendered_branch_valid tab) fs"
  shows "lx_scan (rendered_match_arms_brace_steps fs + n) (braces (rendered_match_arms_content fs) @ rest) a st =
    lx_scan n rest (Group Curly (rendered_match_arms_tokens fs) # a) st"
proof -
  let ?content = "rendered_match_arms_content fs"
  let ?tokens = "rendered_match_arms_tokens fs"
  let ?steps = "comma_list_steps rendered_branch_steps fs"
  have known: "list_all (piece_valid_before (CHR '' '') rendered_branch_steps rendered_branch_text rendered_branch_tokens) fs"
  proof (intro list_all_iff[THEN iffD2] ballI)
    fix f assume f: "f \<in> set fs"
    have f: "rendered_branch_valid tab f" using valid f by (simp add: list_all_iff)
    have ok: "scans_as (rendered_branch_steps f) (rendered_branch_text f) (rendered_branch_tokens f)"
      using f unfolding rendered_branch_valid_def by blast
    have lex: "lexes_piece_before (CHR '' '') (rendered_branch_steps f) (rendered_branch_text f) (rendered_branch_tokens f)"
      unfolding lexes_piece_before_def
      by (intro allI impI; rule scans[OF ok]; blast)
    show "piece_valid_before (CHR '' '') rendered_branch_steps rendered_branch_text rendered_branch_tokens f"
      using f lex unfolding piece_valid_before_def rendered_branch_valid_def by blast
  qed
  have enough: "?content = [] \<Longrightarrow> ?tokens = []"
    and start: "?content \<noteq> [] \<Longrightarrow> \<exists>c cs. ?content = c # cs \<and> \<not> lx_space c"
  proof -
    have same: "rendered_match_arms_content fs = [] \<longleftrightarrow> fs = []"
    proof (cases fs)
      case Nil
      then show ?thesis by (simp add: rendered_match_arms_content_def comma_join_def)
    next
      case (Cons f tail)
      have start: "\<exists>c cs. rendered_branch_text f = c # cs \<and> \<not> lx_space c"
        using valid unfolding Cons rendered_branch_valid_def by simp
      then show ?thesis unfolding Cons rendered_match_arms_content_def comma_join_def by auto
    qed
    assume "?content = []"
    then show "?tokens = []" unfolding same rendered_match_arms_tokens_def by simp
  next
    assume nonempty: "?content \<noteq> []"
    obtain f tail where fs: "fs = f # tail" using nonempty
      by (cases fs; auto simp: rendered_match_arms_content_def comma_join_def)
    obtain c cs where f: "rendered_branch_text f = c # cs" "\<not> lx_space c"
      using valid unfolding fs by (auto simp: rendered_branch_valid_def)
    show "\<exists>c cs. ?content = c # cs \<and> \<not> lx_space c" using f
      by (cases "tail = []"; auto simp: fs rendered_match_arms_content_def comma_join_def)
  qed
  have tokens: "?tokens = join_tokens (ty_sym '','') (map rendered_branch_tokens fs)"
    unfolding rendered_match_arms_tokens_def branch_list_as_join rendered_branch_tokens_def
    by (simp only: map_map comp_def)
  have scan: "lx_scan (?steps + q) (?content @ CHR '' '' # s) b stack =
             lx_scan q (CHR '' '' # s) (rev ?tokens @ b) stack" for q s b stack
    unfolding rendered_match_arms_content_def tokens
    by (rule scan_comma_list_before[OF known])
  show ?thesis unfolding rendered_match_arms_brace_steps_def
    by (rule scan_braced_items[OF enough start scan])
qed

definition rendered_match_head where
  "rendered_match_head subject fs =
     ''match '' @ parens (binary_text 0 subject) @ '' '' @ braces (rendered_match_arms_content fs)"

definition rendered_match_head_steps where
  "rendered_match_head_steps subject fs = binary_steps 0 subject + (5 + rendered_match_arms_brace_steps fs)"

definition rendered_match_head_tokens where
  "rendered_match_head_tokens subject fs =
     [token_name ''match'', Group Round (binary_tokens 0 subject), Group Curly (rendered_match_arms_tokens fs)]"

definition rendered_match_expression where
  "rendered_match_expression subject fs =
    \<lparr>printed_control_ast = expr_node (EMatch (binary_ast subject) (map rendered_branch_ast fs)),
     printed_control_text = rendered_match_head subject fs,
     printed_control_tokens = rendered_match_head_tokens subject fs,
     printed_control_steps = rendered_match_head_steps subject fs\<rparr>"

private lemma scan_match_head:
  assumes subject: "binary_tree_valid tab e" and cases: "list_all (rendered_branch_valid tab) fs"
  shows "lx_scan (rendered_match_head_steps e fs + n) (rendered_match_head e fs @ rest) a st =
     lx_scan n rest (rev (rendered_match_head_tokens e fs) @ a) st"
proof -
  let ?p = "binary_text 0 e"
  let ?body = "braces (rendered_match_arms_content fs)"
  let ?after = "CHR '' '' # ?body @ rest"
  let ?n = "rendered_match_arms_brace_steps fs + n"
  let ?g = "binary_steps 0 e + 2 + Suc ?n"
  let ?acc = "token_name ''match'' # a"
  let ?guards = "Group Round (binary_tokens 0 e) # ?acc"
  have keyword: "printed_identifier ''match''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have open_round: "\<not> lx_space (CHR ''('')" by (simp add: lx_space_def)
  have keyword_read: "lx_scan (Suc (Suc ?g)) (''match '' @ parens ?p @ ?after) a st =
       lx_scan (Suc ?g) (CHR '' '' # parens ?p @ ?after) ?acc st"
    using scan_printed_identifier_at_separator[OF keyword, of "CHR '' ''" "Suc ?g" "parens ?p @ ?after" a st]
    by (simp only: token_name_def append_Cons append_Nil simp_thms)
  have scan_kw: "lx_scan (Suc (Suc ?g)) (''match '' @ parens ?p @ ?after) a st =
       lx_scan ?g (parens ?p @ ?after) ?acc st"
    using keyword_read unfolding parens_def enclosure_def by (simp only: append_Cons scan_space[OF open_round])
  have scan_guard: "lx_scan ?g (parens ?p @ ?after) ?acc st =
       lx_scan (Suc ?n) ?after ?guards st"
    using scans[OF scans_as_round[OF binary_lexes[OF subject, of 0]] space_ending, of "Suc ?n" "?body @ rest" ?acc st]
    by (simp only: parens_def enclosure_def append_Cons append_Nil rev.simps)
  obtain after_brace where brace: "?body = CHR ''{'' # after_brace"
    by (cases "rendered_match_arms_content fs = []"; auto simp: braces_def)
  have open_curly: "\<not> lx_space (CHR ''{'')" by (simp add: lx_space_def)
  have scan_body: "lx_scan (Suc ?n) ?after ?guards st =
     lx_scan n rest (Group Curly (rendered_match_arms_tokens fs) # ?guards) st"
    using scan_rendered_match_arms[OF cases, of n rest ?guards st] unfolding brace
    by (simp only: append_Cons scan_space[OF open_curly])
  have cost: "rendered_match_head_steps e fs + n = Suc (Suc ?g)"
    unfolding rendered_match_head_steps_def by arith
  show ?thesis unfolding rendered_match_head_def rendered_match_head_tokens_def cost
    using trans[OF scan_kw trans[OF scan_guard scan_body]] by (simp only: append_assoc rev.simps append_Cons append_Nil)
qed

private lemma grouped_match_subject:
  assumes inner: "read_expr n tab True 0 ts = Some (e, [])"
    and nonempty: "ts \<noteq> []" and comma: "last ts \<noteq> ty_sym '',''"
  shows "read_prefix (Suc n) tab False (Group Round ts # rest) = Some (e, rest)"
  using assms by (cases ts; subst read_prefix.simps(2);
      simp add: read_lit_def whole_def Let_def del: read_expr.simps)

lemma rendered_match_expression_valid:
  assumes e: "binary_tree_valid tab e" and arms: "list_all (rendered_branch_valid tab) fs"
  shows "printed_control_valid tab (rendered_match_expression e fs)"
proof -
  let ?t = "rendered_match_expression e fs"
  let ?text = "rendered_match_head e fs"
  let ?tokens = "rendered_match_head_tokens e fs"
  let ?a = "rendered_match_arms_tokens fs"
  let ?e = "binary_tokens 0 e"
  have block: "block_expression (printed_control_ast ?t)"
    by (simp add: rendered_match_expression_def expr_node_def)
  have starts: "?tokens \<noteq> []" "\<And>rest. starts_block_expression (?tokens @ rest)"
    by (simp_all add: rendered_match_head_tokens_def token_name_def)
  have nonspace: "?text \<noteq> []" "\<not> lx_space (hd ?text)"
    by (simp_all add: rendered_match_head_def lx_space_def)
  have fork: "map (arm_text tab) (map rendered_branch_ast fs) = map rendered_branch_text fs"
    using arms by (auto simp: map_map comp_def map_eq_conv list_all_iff rendered_branch_valid_def)
  have render: "expression_text tab p (printed_control_ast ?t) = parenthesize p 0 ?text" for p
    by (simp only: rendered_match_expression_def printed_block_expression.select_convs expr_node_def
        expression_text.simps expression_kind_text.simps print_binary[OF e, of 0]
        rendered_match_head_def rendered_match_arms_content_def fork append_assoc)
  have parts: "list_all (match_branch_form_valid tab) (map rendered_branch_read fs)"
    using arms by (auto simp: list_all_iff rendered_branch_valid_def)
  have asts: "map printed_match_branch_ast (map rendered_branch_read fs) = map rendered_branch_ast fs"
    by (simp add: rendered_branch_ast_def map_map comp_def)
  have read: "read_prefix n tab records (?tokens @ rest) = Some (printed_control_ast ?t,rest)"
    if bound: "4 * weight ?tokens + 1 \<le> n" for n records rest
  proof -
    have mass: "weight ?tokens = 3 + weight ?e + weight ?a"
      unfolding rendered_match_head_tokens_def
      by (simp only: weight_nil_cons group_token_count token_name_def ty_node_count.simps; arith)
    have minimum: "3 \<le> n" using bound unfolding mass by arith
    obtain k where "n = 3 + k" using minimum by (auto simp: le_iff_add)
    then have n: "n = Suc (Suc (Suc k))" by simp
    have subject_limit: "4 * weight ?e + 2 \<le> k" and arms_limit: "4 * weight ?a + 4 \<le> Suc (Suc k)"
      using bound unfolding n mass by (simp only: add_mult_distrib2; arith)+
    have inside: "read_expr k tab True 0 ?e = Some (binary_ast e,[])"
      using read_binary_tokens[OF e subject_limit, of "[]"] by simp
    have comma: "last ?e \<noteq> ty_sym '',''"
      using last_in_set[OF binary_tokens_nonempty[of 0 e]] tokens_no_comma[of 0 e] by metis
    have subject: "read_prefix (Suc k) tab False (Group Round ?e # Group Curly ?a # rest) =
       Some (binary_ast e,Group Curly ?a # rest)"
      by (rule grouped_match_subject[OF inside binary_tokens_nonempty comma])
    have stop: "stopped_suffix 0 (Group Curly ?a # rest)" by simp
    have subject: "read_expr (Suc (Suc k)) tab False 0 (Group Round ?e # Group Curly ?a # rest) =
       Some (binary_ast e,Group Curly ?a # rest)"
      by (subst read_expr.simps(2); simp only: subject Option.bind.simps prod.case stopped_read_suffix[OF stop])
    have arm_list: "read_arms (Suc (Suc k)) tab ?a = Some (map rendered_branch_ast fs)"
      unfolding rendered_match_arms_tokens_def asts[symmetric]
      by (rule read_joined_match_branches[OF parts arms_limit[unfolded rendered_match_arms_tokens_def]])
    show ?thesis using read_match_block_prefix[OF subject arm_list, of records]
      unfolding n rendered_match_head_tokens_def rendered_match_expression_def
      by (simp only: append_Cons append_Nil printed_block_expression.select_convs)
  qed
  have scans_all: "lx_scan (rendered_match_head_steps e fs + n) (?text @ rest) a st =
     lx_scan n rest (rev ?tokens @ a) st" for n rest a st
    by (rule scan_match_head[OF e arms])
  have steps: "rendered_match_head_steps e fs \<le> length ?text"
  proof -
    have branches: "list_all (\<lambda>f. rendered_branch_steps f \<le> length (rendered_branch_text f)) fs"
      using arms by (simp add: list_all_iff rendered_branch_valid_def)
    have brace_steps: "rendered_match_arms_brace_steps fs \<le> length (braces (rendered_match_arms_content fs))"
      using comma_list_fuel[OF branches] unfolding rendered_match_arms_content_def rendered_match_arms_brace_steps_def
      by (cases "rendered_match_arms_content fs = []"; simp add: braces_def rendered_match_arms_content_def)
    show ?thesis using binary_fuel[OF e, of 0] brace_steps
      unfolding rendered_match_head_steps_def rendered_match_head_def parens_def enclosure_def by (simp; arith)
  qed
  show ?thesis unfolding printed_control_valid_def rendered_match_expression_def printed_block_expression.select_convs
    using block starts nonspace render read scans_all steps unfolding rendered_match_expression_def printed_block_expression.select_convs
    by blast
qed

end

record match_rendered_result =
  match_result_ast :: expr
  match_result_text :: string
  match_result_tokens :: "lexeme list"
  match_result_steps :: nat

hide_const (open) match_rendered_result.fields match_rendered_result.more

record match_rendered_pattern =
  match_pattern_ast :: pat
  match_pattern_text :: string
  match_pattern_tokens :: "lexeme list"
  match_pattern_steps :: nat

hide_const (open) match_rendered_pattern.fields match_rendered_pattern.more

context begin

definition match_rendered_result_valid :: "symtab \<Rightarrow> match_rendered_result \<Rightarrow> bool" where
  "match_rendered_result_valid tab f =
     (expression_text tab 0 (match_result_ast f) = match_result_text f \<and>
      scans_as (match_result_steps f) (match_result_text f) (match_result_tokens f) \<and>
      (\<exists>c cs. match_result_text f = c # cs \<and> \<not> lx_space c) \<and>
      match_result_steps f \<le> length (match_result_text f) \<and>
      (\<forall>n rest. 4 * weight (match_result_tokens f) + 2 \<le> n \<longrightarrow>
        read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
          (match_result_tokens f @ match_branch_suffix rest) = Some (match_result_ast f, match_branch_suffix rest)))"

definition match_rendered_pattern_valid :: "symtab \<Rightarrow> match_rendered_pattern \<Rightarrow> bool" where
  "match_rendered_pattern_valid tab f =
     (pattern_text tab (match_pattern_ast f) = match_pattern_text f \<and>
      scans_as (match_pattern_steps f) (match_pattern_text f) (match_pattern_tokens f) \<and>
      (\<exists>c cs. match_pattern_text f = c # cs \<and> \<not> lx_space c) \<and>
      match_pattern_steps f \<le> length (match_pattern_text f) \<and>
      \<not> ty_starts (ty_sym ''|'') (match_pattern_tokens f) \<and>
      token_name ''if'' \<notin> set (match_pattern_tokens f) \<and>
      ty_sym ''=>'' \<notin> set (match_pattern_tokens f) \<and>
      (\<forall>n. weight (match_pattern_tokens f) + 1 \<le> n \<longrightarrow>
        read_pattern n tab (match_pattern_tokens f) = Some (match_pattern_ast f)))"

definition match_binary_result where
  "match_binary_result e =
      \<lparr>match_result_ast = binary_ast e, match_result_text = binary_text 0 e,
       match_result_tokens = binary_tokens 0 e, match_result_steps = binary_steps 0 e\<rparr>"

lemma match_binary_result_valid:
  assumes "binary_tree_valid tab e"
  shows "match_rendered_result_valid tab (match_binary_result e)"
proof -
  have stop: "operator_boundary 0 (match_branch_suffix rest)" for rest
    by (simp add: match_branch_suffix_def ty_sym_def)
  have read: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
     (binary_tokens 0 e @ match_branch_suffix rest) = Some (binary_ast e,match_branch_suffix rest)"
    if "4 * weight (binary_tokens 0 e) + 2 \<le> n" for n rest
    by (rule read_binary_statement_expression[OF assms that stop])
  show ?thesis unfolding match_rendered_result_valid_def match_binary_result_def
    using print_binary[OF assms, of 0] binary_lexes[OF assms, of 0] binary_start[OF assms, of 0]
      binary_fuel[OF assms, of 0] read by simp
qed

definition match_control_result where
  "match_control_result f =
      \<lparr>match_result_ast = printed_control_ast f, match_result_text = printed_control_text f,
       match_result_tokens = printed_control_tokens f, match_result_steps = printed_control_steps f\<rparr>"

lemma match_control_result_valid:
  assumes "printed_control_valid tab f"
  shows "match_rendered_result_valid tab (match_control_result f)"
proof -
  note facts = assms[unfolded printed_control_valid_def]
  have render: "expression_text tab 0 (printed_control_ast f) = printed_control_text f"
    using facts by (simp add: parenthesize_def)
  have lex: "scans_as (printed_control_steps f) (printed_control_text f) (printed_control_tokens f)"
    using facts unfolding scans_as_def by blast
  have start: "\<exists>c cs. printed_control_text f = c # cs \<and> \<not> lx_space c"
    using facts by (cases "printed_control_text f"; simp)
  have read: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
       (printed_control_tokens f @ match_branch_suffix rest) = Some (printed_control_ast f, match_branch_suffix rest)"
    if n: "4 * weight (printed_control_tokens f) + 2 \<le> n" for n rest
  proof -
    let ?rest = "match_branch_suffix rest"
    have suffix: "\<not> ty_starts (token_name ''else'') ?rest" "\<not> ty_starts (ty_sym ''.'') ?rest"
      by (simp_all add: match_branch_suffix_def ty_sym_def token_name_def)
    have cost: "4 * weight (printed_control_tokens f) + 1 \<le> n" using n by arith
    have head: "read_prefix n tab True (printed_control_tokens f @ ?rest) = Some (printed_control_ast f,?rest)"
      using facts cost suffix(1) by blast
    have "starts_block_expression (printed_control_tokens f @ ?rest)" using facts by blast
    then show ?thesis by (simp only: read_statement_expr_def head Option.bind.simps prod.case suffix(2) simp_thms if_True)
  qed
  show ?thesis unfolding match_rendered_result_valid_def match_control_result_def
    using facts render lex start read by simp
qed

definition match_binding_pattern where
  "match_binding_pattern p =
     \<lparr>match_pattern_ast = binding_pattern_ast p, match_pattern_text = binding_pattern_text p,
      match_pattern_tokens = binding_pattern_tokens p, match_pattern_steps = binding_pattern_steps p\<rparr>"

private lemma match_parameter_head_start:
  assumes "parameter_head_valid tab p"
  shows "\<exists>c cs. parameter_head_text p = c # cs \<and> \<not> lx_space c"
proof (cases p)
  case Anonymous
  then show ?thesis by (simp add: lx_space_def)
next
  case (Named m n i)
  have name: "printed_identifier n" using assms unfolding Named by simp
  have start: "\<exists>c cs. n = c # cs \<and> \<not> lx_space c"
    using name by (cases n; auto simp: printed_identifier_def simple_identifier_def lx_space_def lx_name_start_def)
  show ?thesis
  proof (cases m)
    case Shared
    show ?thesis unfolding Named Shared by (simp only: parameter_head_text.simps mut_text.simps append_Nil start)
  next
    case Mut
    then show ?thesis unfolding Named by (simp add: lx_space_def)
  qed
qed

private lemma match_parameter_head_cost:
  assumes "parameter_head_valid tab p"
  shows "parameter_head_steps p \<le> length (parameter_head_text p)"
proof (cases p)
  case Anonymous
  then show ?thesis by simp
next
  case (Named m name i)
  then have "printed_identifier name" using assms by simp
  then have nonempty: "name \<noteq> []"
    by (auto simp: printed_identifier_def simple_identifier_def)
  show ?thesis unfolding Named using nonempty by (cases m; cases name; simp_all)
qed

lemma match_binding_pattern_valid:
  assumes "binding_pattern_valid tab p"
  shows "match_rendered_pattern_valid tab (match_binding_pattern p)"
proof -
  note flat = binding_pattern_flat[of "''=>''" p] binding_pattern_flat[of "''|''" p]
  have arrow: "ty_sym ''=>'' \<notin> set (binding_pattern_tokens p)"
  proof
    assume arrow: "ty_sym ''=>'' \<in> set (binding_pattern_tokens p)"
    have "\<not> ty_same_atom (ty_sym ''=>'') (ty_sym ''=>'')"
      using flat(1) arrow unfolding flat_chunk_def list_all_iff by simp
    then show False by (simp add: ty_sym_def)
  qed
  have bar: "\<not> ty_starts (ty_sym ''|'') (binding_pattern_tokens p)"
  proof (cases "binding_pattern_tokens p")
    case Nil
    then show ?thesis by simp
  next
    case (Cons t ts)
    have "\<not> ty_same_atom t (ty_sym ''|'')" using flat(2) unfolding Cons flat_chunk_def by simp
    then show ?thesis unfolding Cons by (cases t; auto simp: ty_sym_def)
  qed
  have no_keyword: "decl_name s \<Longrightarrow> s \<noteq> ''if''" for s
    by (auto simp: decl_name_def ty_ident_def)
  have head_no_if: "token_name ''if'' \<notin> set (parameter_head_tokens h)"
    if "parameter_head_valid tab h" for h
  proof (cases h)
    case Anonymous
    then show ?thesis by (simp add: token_name_def)
  next
    case (Named m s i)
    have "s \<noteq> ''if''" using that unfolding Named by (simp add: no_keyword)
    then show ?thesis unfolding Named by (cases m; simp add: token_name_def)
  qed
  have no_if: "token_name ''if'' \<notin> set (binding_pattern_tokens p)"
  proof (cases p)
    case (BindingHead h)
    then have valid: "parameter_head_valid tab h" using assms by simp
    show ?thesis unfolding BindingHead binding_pattern_tokens.simps by (rule head_no_if[OF valid])
  next
    case (BindingReference m child)
    then show ?thesis by (cases m; simp add: token_name_def ty_sym_def)
  next
    case (BindingAt m s i child)
    have "parameter_head_valid tab (Named m s i)" using assms unfolding BindingAt by simp
    from head_no_if[OF this] show ?thesis unfolding BindingAt binding_pattern_tokens.simps
      by (simp add: token_name_def ty_sym_def)
  qed
  have start: "\<exists>c cs. binding_pattern_text p = c # cs \<and> \<not> lx_space c"
  proof (cases p)
    case (BindingHead h)
    have "parameter_head_valid tab h" using assms unfolding BindingHead by simp
    from match_parameter_head_start[OF this] show ?thesis unfolding BindingHead by simp
  next
    case (BindingReference m child)
    then show ?thesis by (simp add: lx_space_def)
  next
    case (BindingAt m s i child)
    have "parameter_head_valid tab (Named m s i)" using assms unfolding BindingAt by simp
    from match_parameter_head_start[OF this] obtain c cs where start: "parameter_head_text (Named m s i) = c # cs" "\<not> lx_space c" by blast
    show ?thesis unfolding BindingAt binding_pattern_text.simps start(1) using start(2) by auto
  qed
  have cost: "binding_pattern_steps p \<le> length (binding_pattern_text p)"
    using assms
  proof (induction p)
    case (BindingHead h)
    then have head: "parameter_head_valid tab h" by simp
    show ?case using match_parameter_head_cost[OF head] by simp
  next
    case (BindingReference m child)
    then have "binding_pattern_steps child \<le> length (binding_pattern_text child)" by simp
    then show ?case by (cases m; simp add: parens_def enclosure_def; arith)
  next
    case (BindingAt m s i child)
    then have head: "parameter_head_valid tab (Named m s i)" and child: "binding_pattern_steps child \<le> length (binding_pattern_text child)" by simp_all
    show ?case using match_parameter_head_cost[OF head] child by (simp only: binding_pattern_steps.simps binding_pattern_text.simps parens_def enclosure_def
        length_append list.size; arith)
  qed
  show ?thesis unfolding match_rendered_pattern_valid_def match_binding_pattern_def
    using print_binding_pattern[OF assms, of False, folded pattern_text_def] scan_binding_pattern[OF assms]
      start cost arrow bar no_if read_binding_pattern[OF assms] by simp
qed

definition match_guard_tokens where
  "match_guard_tokens g = map_option (binary_tokens 0) g"

definition match_guard_text where
  "match_guard_text g = case_option [] (\<lambda>x. '' if '' @ binary_text 0 x) g"

definition match_guard_steps where
  "match_guard_steps g = case_option 0 (\<lambda>x. 3 + binary_steps 0 x) g"

definition canonical_match_branch :: "match_rendered_pattern \<Rightarrow> binary_tree option \<Rightarrow> match_rendered_result \<Rightarrow> rendered_match_branch" where
  "canonical_match_branch p g e =
    \<lparr>rendered_branch_read =
      \<lparr>branch_pattern_tokens = match_pattern_tokens p, branch_guard_tokens = match_guard_tokens g,
       branch_result_tokens = match_result_tokens e, branch_pattern_ast = match_pattern_ast p,
       branch_guard_ast = map_option binary_ast g, branch_result_ast = match_result_ast e\<rparr>,
     rendered_branch_text = match_pattern_text p @ match_guard_text g @ '' => '' @ match_result_text e,
     rendered_branch_steps = match_pattern_steps p + match_guard_steps g + 3 + match_result_steps e\<rparr>"

private lemma binary_infix_is_not_arrow [simp]: "infix_spelling b \<noteq> ''=>''"
proof (cases b)
  case (OrdinaryInfix op)
  then show ?thesis by (cases op; simp)
next
  case (AssignmentInfix op)
  then show ?thesis by (cases op; simp add: append_eq_Cons_conv split: bop.splits)
qed

private lemma binary_unary_is_not_arrow [simp]: "unary_text op \<noteq> ''=>''"
  by (cases op; simp)

private lemma binary_path_has_no_arrow [simp]:
  "Atom PunctTok ''=>'' \<notin> set (expression_path_tokens path)"
  using expression_path_other_punctuation[of "''=>''" path] by (simp add: ty_sym_def)

private lemma binary_match_no_arrow: "ty_sym ''=>'' \<notin> set (binary_tokens p x)"
proof -
  have inequalities: "''=>'' \<noteq> unary_text u" for u
    by (metis binary_unary_is_not_arrow)
  have infix_no_arrow: "''=>'' \<noteq> infix_spelling f" for f
    by (metis binary_infix_is_not_arrow)
  show ?thesis
    by (induction x arbitrary: p; auto simp: panic_value_tokens_def token_name_def Let_def
        borrow_mode_tokens_def ty_sym_def inequalities infix_no_arrow split: if_splits)
qed

private lemma scan_arrow_with_spaces:
  assumes "\<not> lx_space c"
  shows "lx_scan (Suc (Suc (Suc n))) ('' => '' @ c # rest) a st =
      lx_scan n (c # rest) (ty_sym ''=>'' # a) st"
proof -
  have left: "\<not> lx_space (CHR ''='')" by (simp add: lx_space_def)
  have arrow: "lx_scan (Suc (Suc n)) (''=> '' @ c # rest) a st =
      lx_scan (Suc n) (CHR '' '' # c # rest) (ty_sym ''=>'' # a) st"
    by (subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def
          lx_punctuation_def lx_delim_def ty_sym_def spelling_view_def Let_def del: lx_scan.simps)
  show ?thesis using arrow by (simp only: append_Cons append_Nil scan_space[OF left] scan_space[OF assms])
qed

private lemma scan_optional_guard:
  assumes guard: "all_opt (binary_tree_valid tab) g"
  shows "lx_scan (match_guard_steps g + n) (match_guard_text g @ CHR '' '' # rest) a st =
    lx_scan n (CHR '' '' # rest)
       (rev (case_option [] (\<lambda>ts. token_name ''if'' # ts) (match_guard_tokens g)) @ a) st"
proof (cases g)
  case None
  then show ?thesis by (simp add: match_guard_steps_def match_guard_text_def match_guard_tokens_def del: lx_scan.simps)
next
  case (Some x)
  have x: "binary_tree_valid tab x" using guard unfolding Some all_opt_def by simp
  obtain c cs where start: "binary_text 0 x = c # cs" "\<not> lx_space c"
    using binary_start[OF x, of 0] by blast
  let ?n = "binary_steps 0 x + n"
  let ?tail = "binary_text 0 x @ CHR '' '' # rest"
  have left: "\<not> lx_space (CHR ''i'')" by (simp add: lx_space_def)
  have word: "printed_identifier ''if''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have keyword: "lx_scan (Suc (Suc ?n)) (''if '' @ ?tail) a st =
     lx_scan ?n ?tail (token_name ''if'' # a) st"
  proof -
    have head: "lx_scan (Suc (Suc ?n)) (''if '' @ ?tail) a st =
       lx_scan (Suc ?n) (CHR '' '' # ?tail) (token_name ''if'' # a) st"
      using scan_printed_identifier_at_separator[OF word, of "CHR '' ''" "Suc ?n" ?tail a st]
      by (simp only: token_name_def append_Cons append_Nil simp_thms)
    show ?thesis using head unfolding start(1) by (simp only: append_Cons scan_space[OF start(2)])
  qed
  have lex: "lx_scan ?n ?tail (token_name ''if'' # a) st =
      lx_scan n (CHR '' '' # rest) (rev (binary_tokens 0 x) @ token_name ''if'' # a) st"
    by (rule scans[OF binary_lexes[OF x] space_ending])
  have cost: "3 + binary_steps 0 x + n = Suc (Suc (Suc ?n))" by arith
  show ?thesis unfolding Some match_guard_steps_def match_guard_text_def match_guard_tokens_def
    using trans[OF keyword lex]
    by (simp only: option.case option.map cost append_Cons append_Nil scan_space[OF left] rev.simps rev_append append_assoc)
qed

private lemma canonical_match_read_valid:
  assumes p: "match_rendered_pattern_valid tab p"
    and g: "all_opt (binary_tree_valid tab) g" and e: "match_rendered_result_valid tab e"
  shows "match_branch_form_valid tab (rendered_branch_read (canonical_match_branch p g e))"
proof -
  let ?f = "rendered_branch_read (canonical_match_branch p g e)"
  let ?mass = "weight (printed_match_branch_tokens ?f)"
  let ?p = "match_pattern_tokens p"
  let ?t = "match_result_tokens e"
  have separate: "\<not> ty_starts (ty_sym ''|'') ?p" "token_name ''if'' \<notin> set ?p"
    "ty_sym ''=>'' \<notin> set (match_branch_head_tokens ?p (match_guard_tokens g))"
    using p binary_match_no_arrow[of 0]
    by (auto simp: match_rendered_pattern_valid_def match_branch_head_tokens_def
      match_guard_tokens_def token_name_def ty_sym_def split: option.splits)
  have p_read: "read_pattern n tab ?p = Some (match_pattern_ast p)" if "weight ?p + 1 \<le> n" for n
    using p that unfolding match_rendered_pattern_valid_def by blast
  have guard_read: "(case match_guard_tokens g of None \<Rightarrow> Some None
         | Some tokens \<Rightarrow> map_option Some (whole (read_expr n tab True 0) tokens)) = Some (map_option binary_ast g)"
    if n: "4 * ?mass + 2 \<le> n" for n
  proof (cases g)
    case None
    then show ?thesis by (simp add: match_guard_tokens_def)
  next
    case (Some x)
    have x: "binary_tree_valid tab x" using g unfolding Some all_opt_def by simp
    have mass: "weight (binary_tokens 0 x) \<le> ?mass"
      unfolding canonical_match_branch_def Some printed_match_branch_tokens_def match_branch_tokens_def
        match_branch_head_tokens_def match_guard_tokens_def
      by (simp only: rendered_match_branch.select_convs match_branch_form.select_convs option.map option.case
        weight_append weight_nil_cons; arith)
    have fuel: "4 * weight (binary_tokens 0 x) + 2 \<le> n" using mass n by arith
    have "read_expr n tab True 0 (binary_tokens 0 x) = Some (binary_ast x,[])"
      using read_binary_tokens[OF x fuel, of "[]"] by simp
    then show ?thesis unfolding match_guard_tokens_def Some by (simp add: whole_def)
  qed
  have body_read: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
          (?t @ match_branch_suffix rest) = Some (match_result_ast e, match_branch_suffix rest)"
    if n: "4 * ?mass + 2 \<le> n" for n rest
  proof -
    have mass: "weight ?t \<le> ?mass"
      unfolding canonical_match_branch_def printed_match_branch_tokens_def match_branch_tokens_def
      by (simp only: rendered_match_branch.select_convs match_branch_form.select_convs
        weight_append weight_nil_cons; arith)
    have "4 * weight ?t + 2 \<le> n" using mass n by arith
    with e show ?thesis unfolding match_rendered_result_valid_def by blast
  qed
  show ?thesis using separate p_read guard_read body_read
    unfolding match_branch_form_valid_def
    by (simp only: canonical_match_branch_def rendered_match_branch.select_convs match_branch_form.select_convs simp_thms; blast)
qed

lemma canonical_match_branch_valid:
  assumes p: "match_rendered_pattern_valid tab p"
    and g: "all_opt (binary_tree_valid tab) g" and e: "match_rendered_result_valid tab e"
  shows "rendered_branch_valid tab (canonical_match_branch p g e)"
proof -
  let ?f = "canonical_match_branch p g e"
  have p_print: "pattern_text tab (match_pattern_ast p) = match_pattern_text p"
    and p_start: "\<exists>c cs. match_pattern_text p = c # cs \<and> \<not> lx_space c"
    and p_lex: "scans_as (match_pattern_steps p) (match_pattern_text p) (match_pattern_tokens p)"
    and p_cost: "match_pattern_steps p \<le> length (match_pattern_text p)"
    using p unfolding match_rendered_pattern_valid_def by blast+
  obtain head tail where e_start: "match_result_text e = head # tail" "\<not> lx_space head"
    using e unfolding match_rendered_result_valid_def by blast
  have e_print: "expression_text tab 0 (match_result_ast e) = match_result_text e"
    and e_lex: "scans_as (match_result_steps e) (match_result_text e) (match_result_tokens e)"
    and e_cost: "match_result_steps e \<le> length (match_result_text e)"
    using e unfolding match_rendered_result_valid_def by blast+
  have g_print: "case_option [] (append '' if '') (map_option (expression_text tab 0) (map_option binary_ast g)) = match_guard_text g"
    using g by (cases g; simp add: all_opt_def match_guard_text_def print_binary)
  have g_cost: "match_guard_steps g \<le> length (match_guard_text g)"
  proof (cases g)
    case None
    then show ?thesis by (simp add: match_guard_steps_def match_guard_text_def)
  next
    case (Some x)
    have "binary_tree_valid tab x" using g unfolding Some all_opt_def by simp
    from binary_fuel[OF this, of 0] show ?thesis unfolding Some match_guard_steps_def match_guard_text_def
      by (simp; arith)
  qed
  have print: "arm_text tab (rendered_branch_ast ?f) = rendered_branch_text ?f"
    unfolding rendered_branch_ast_def printed_match_branch_ast_def canonical_match_branch_def
    by (simp only: rendered_match_branch.select_convs match_branch_form.select_convs arm_text.simps p_print e_print g_print)
  have start: "\<exists>c cs. rendered_branch_text ?f = c # cs \<and> \<not> lx_space c"
    using p_start by (auto simp: canonical_match_branch_def)
  have cost: "rendered_branch_steps ?f \<le> length (rendered_branch_text ?f)"
    using p_cost g_cost e_cost unfolding canonical_match_branch_def
    by (simp only: rendered_match_branch.select_convs length_append list.size; arith)
  have lex: "scans_as (rendered_branch_steps ?f) (rendered_branch_text ?f) (rendered_branch_tokens ?f)"
    unfolding scans_as_def
  proof (intro allI impI)
    fix n c xs a st
    assume stop: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
    let ?tail = "match_result_text e @ c # xs"
    let ?arrow = "'' => '' @ ?tail"
    let ?n = "match_result_steps e + n"
    let ?k = "Suc (Suc (Suc ?n))"
    let ?s = "match_guard_steps g + ?k"
    let ?asc = "rev (match_pattern_tokens p) @ a"
    let ?mid = "case_option [] (\<lambda>ts. token_name ''if'' # ts) (match_guard_tokens g)"
    let ?acc = "rev ?mid @ ?asc"
    obtain after where after: "match_guard_text g @ ?arrow = CHR '' '' # after"
      by (cases g; auto simp: match_guard_text_def)
    have pattern: "lx_scan (match_pattern_steps p + ?s)
          (match_pattern_text p @ match_guard_text g @ ?arrow) a st =
        lx_scan ?s (match_guard_text g @ ?arrow) ?asc st"
      unfolding after by (rule scans[OF p_lex space_ending])
    have guard: "lx_scan ?s (match_guard_text g @ ?arrow) ?asc st = lx_scan ?k ?arrow ?acc st"
      using scan_optional_guard[OF g, of ?k "''=> '' @ ?tail" ?asc st]
      by (simp only: append_Cons append_Nil)
    have arr: "lx_scan ?k ?arrow ?acc st = lx_scan ?n ?tail (ty_sym ''=>'' # ?acc) st"
      using scan_arrow_with_spaces[OF e_start(2), of ?n "tail @ c # xs" ?acc st]
      unfolding e_start(1) by (simp only: append_Cons append_Nil)
    have expr: "lx_scan ?n ?tail (ty_sym ''=>'' # ?acc) st =
         lx_scan n (c # xs) (rev (match_result_tokens e) @ ty_sym ''=>'' # ?acc) st"
      by (rule scans[OF e_lex stop])
    have budget: "rendered_branch_steps ?f + n = match_pattern_steps p + ?s"
      unfolding canonical_match_branch_def by (simp; arith)
    show "lx_scan (rendered_branch_steps ?f + n) (rendered_branch_text ?f @ c # xs) a st =
        lx_scan n (c # xs) (rev (rendered_branch_tokens ?f) @ a) st"
      apply (subst budget)
      using trans[OF pattern trans[OF guard trans[OF arr expr]]]
      by (simp only: rendered_branch_tokens_def printed_match_branch_tokens_def match_branch_tokens_def
        match_branch_head_tokens_def canonical_match_branch_def rendered_match_branch.select_convs
        match_branch_form.select_convs append_assoc rev_append rev.simps append_Cons append_Nil)
  qed
  show ?thesis unfolding rendered_branch_valid_def
    using canonical_match_read_valid[OF p g e] print start cost lex by blast
qed

end

end
