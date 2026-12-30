theory Roundtrip_Printed_Closures
  imports Roundtrip_Cast_Tails Roundtrip_Statements Roundtrip_Printed_Expression_Arguments
begin

context begin

definition closure_head_tokens where
  "closure_head_tokens moved =
    (if moved then [token_name ''move'', ty_sym ''||''] else [ty_sym ''||''])"

definition closure_head_text where
  "closure_head_text moved = (if moved then ''move || '' else ''|| '')"

definition closure_head_steps where
  "closure_head_steps moved = (if moved then 4 else 2)"

private lemma closure_operand:
  assumes valid: "printed_argument_valid tab b" and budget: "4 * weight (argument_tokens b) + 2 \<le> n"
    and edge: "operator_boundary 0 rest"
  shows "read_expr n tab True 0 (argument_tokens b @ rest) = Some (argument_ast b, rest)"
proof -
  have replay: "parses_operand tab 0 (argument_tokens b) (argument_ast b)"
    using valid unfolding printed_argument_valid_def by blast
  show ?thesis by (rule replay[unfolded parses_operand_def, rule_format, OF budget edge])
qed

private lemma closure_not_return_annotation:
  assumes valid: "printed_argument_valid tab b"
  shows "\<not> ty_starts (ty_sym ''->'') (argument_tokens b)"
proof
  assume "ty_starts (ty_sym ''->'') (argument_tokens b)"
  then obtain rest where ts: "argument_tokens b = Atom PunctTok ''->'' # rest"
    by (cases "argument_tokens b"; auto simp: ty_sym_def elim!: ty_same_atom.elims)
  let ?n = "4 * weight (argument_tokens b)"
  have fuel: "?n + 2 \<le> Suc (Suc ?n)" by simp
  have end_of_input: "operator_boundary 0 []" by simp
  have read: "read_expr (Suc (Suc ?n)) tab True 0 (argument_tokens b @ []) = Some (argument_ast b,[])"
    by (rule closure_operand[OF valid fuel end_of_input])
  have impossible: "read_expr (Suc (Suc k)) tab True 0 (Atom PunctTok ''->'' # rest) = None" for k
    by (simp add: read_lit_def Let_def)
  show False using read unfolding append_Nil2 ts impossible by simp
qed

private lemma closure_argument_facts:
  assumes "printed_argument_valid tab b"
  shows "expression_text tab 0 (argument_ast b) = argument_text b"
    "scans_as (argument_steps b) (argument_text b) (argument_tokens b)"
    "argument_steps b \<le> length (argument_text b)"
  using assms unfolding printed_argument_valid_def by blast+


definition closure_result_valid where
  "closure_result_valid tab t b =
    (printed_argument_valid tab b \<and> all_opt (compound_type_valid tab) t \<and>
      (t \<noteq> None \<longrightarrow> (\<exists>ts. argument_tokens b = [Group Curly ts])))"

definition closure_result_tokens where
  "closure_result_tokens t b =
    case_option [] (\<lambda>r. ty_sym ''->'' # compound_type_tokens r) t @ argument_tokens b"

definition closure_result_text where
  "closure_result_text t b =
    case_option [] (\<lambda>r. ''-> '' @ compound_type_text r @ '' '') t @ argument_text b"

definition closure_result_steps where
  "closure_result_steps t b = case_option 0 (\<lambda>r. 3 + compound_type_steps r) t + argument_steps b"

private lemma closure_result_facts:
  assumes valid: "closure_result_valid tab t b"
  shows "argument_steps b \<le> length (argument_text b)"
    "closure_result_steps t b \<le> length (closure_result_text t b)"
    "closure_result_text t b \<noteq> [] \<and> \<not> lx_space (hd (closure_result_text t b))"
    "weight (argument_tokens b) \<le> weight (closure_result_tokens t b)"
    "CHR '' '' # closure_result_text t b =
       optional_text '' -> '' (type_text tab) (map_option compound_type_ast t) @
          '' '' @ expression_text tab 0 (argument_ast b)"
proof -
  have b: "printed_argument_valid tab b" using valid by (simp add: closure_result_valid_def)
  have bound: "argument_steps b \<le> length (argument_text b)" by (rule closure_argument_facts(3)[OF b])
  have front: "argument_text b \<noteq> []" "\<not> lx_space (hd (argument_text b))"
    using b unfolding printed_argument_valid_def by blast+
  have ty: "compound_type_valid tab r" if "t = Some r" for r
    using valid that by (simp add: closure_result_valid_def all_opt_def)
  show "argument_steps b \<le> length (argument_text b)" by (rule bound)
  show "closure_result_steps t b \<le> length (closure_result_text t b)"
  proof (cases t)
    case None
    then show ?thesis using bound by (simp add: closure_result_steps_def closure_result_text_def)
  next
    case (Some r)
    show ?thesis using bound compound_type_text_fuel[OF ty[OF Some]] unfolding Some
      by (simp add: closure_result_steps_def closure_result_text_def; arith)
  qed
  show "closure_result_text t b \<noteq> [] \<and> \<not> lx_space (hd (closure_result_text t b))"
    using front by (cases t; simp add: closure_result_text_def lx_space_def)
  show "weight (argument_tokens b) \<le> weight (closure_result_tokens t b)"
    by (simp only: closure_result_tokens_def weight_append; arith)
  show "CHR '' '' # closure_result_text t b =
       optional_text '' -> '' (type_text tab) (map_option compound_type_ast t) @
          '' '' @ expression_text tab 0 (argument_ast b)"
  proof (cases t)
    case None
    then show ?thesis by (simp add: optional_text_def closure_result_text_def closure_argument_facts(1)[OF b])
  next
    case (Some r)
    show ?thesis unfolding Some
      by (simp add: optional_text_def closure_result_text_def closure_argument_facts(1)[OF b] print_compound_type[OF ty[OF Some]])
  qed
qed

private lemma scan_closure_result:
  assumes valid: "closure_result_valid tab t b"
  shows "scans_as (closure_result_steps t b) (closure_result_text t b) (closure_result_tokens t b)"
proof -
  have b: "printed_argument_valid tab b" using valid by (simp add: closure_result_valid_def)
  show ?thesis
  proof (cases t)
    case None
    show ?thesis using closure_argument_facts(2)[OF b] by (simp add: None closure_result_steps_def
      closure_result_text_def closure_result_tokens_def)
  next
    case (Some r)
    have ty: "compound_type_valid tab r" using valid Some by (simp add: closure_result_valid_def all_opt_def)
    obtain d ds where first: "compound_type_text r = d # ds" "\<not> lx_space d"
      using compound_type_start[OF ty] by blast
    obtain e es where next_char: "argument_text b = e # es" "\<not> lx_space e"
      using b unfolding printed_argument_valid_def by (cases "argument_text b"; auto)
    show ?thesis unfolding scans_as_def
    proof (intro allI impI)
      fix n c s a st
      assume end_char: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
      let ?body = "argument_text b @ c # s"
      let ?n = "argument_steps b + n"
      let ?k = "compound_type_steps r + Suc ?n"
      let ?acc = "ty_sym ''->'' # a"
      let ?a = "rev (compound_type_tokens r) @ ?acc"
      have header: "lx_scan (Suc (Suc ?k)) (''-> '' @ compound_type_text r @ CHR '' '' # ?body) a st =
           lx_scan ?k (compound_type_text r @ CHR '' '' # ?body) ?acc st"
        using scan_arrow[of "Suc ?k" "compound_type_text r @ CHR '' '' # ?body" a st]
        by (simp only: first(1) append_Cons scan_space[OF first(2)])
      have ty_read: "lx_scan ?k (compound_type_text r @ CHR '' '' # ?body) ?acc st =
           lx_scan (Suc ?n) (CHR '' '' # ?body) ?a st"
        by (rule scans[OF compound_type_lexes[OF ty] space_ending])
      have read: "lx_scan (Suc ?n) (CHR '' '' # ?body) ?a st =
           lx_scan n (c # s) (rev (argument_tokens b) @ ?a) st"
        using scans[OF closure_argument_facts(2)[OF b] end_char, of n s ?a st]
        by (simp only: next_char(1) append_Cons scan_space[OF next_char(2)])
      have steps: "closure_result_steps t b + n = Suc (Suc ?k)"
        by (simp add: Some closure_result_steps_def)
      show "lx_scan (closure_result_steps t b + n) (closure_result_text t b @ c # s) a st =
          lx_scan n (c # s) (rev (closure_result_tokens t b) @ a) st"
        using trans[OF header trans[OF ty_read read]]
        by (simp only: steps[unfolded Some] Some closure_result_text_def closure_result_tokens_def option.case
             append_assoc append_Cons append_Nil rev_append rev.simps)
    qed
  qed
qed

abbreviation closure_return_parse where
  "closure_return_parse n tab tail \<equiv>
    (if ty_starts (ty_sym ''->'') tail then map_option (apfst Some) (read_type n tab (tl tail))
       else Some (None,tail))"

private lemma read_closure_result:
  assumes valid: "closure_result_valid tab t b" and budget: "2 * weight (closure_result_tokens t b) \<le> n"
  shows "closure_return_parse n tab (closure_result_tokens t b @ rest) =
         Some (map_option compound_type_ast t,argument_tokens b @ rest)"
proof (cases t)
  case None
  have expr: "printed_argument_valid tab b" using valid by (simp add: closure_result_valid_def)
  have present: "argument_tokens b \<noteq> []" using expr unfolding printed_argument_valid_def by blast
  have no_arrow: "\<not> ty_starts (ty_sym ''->'') (argument_tokens b @ rest)"
    using closure_not_return_annotation[OF expr] present by (cases "argument_tokens b"; simp)
  show ?thesis by (simp add: closure_result_tokens_def None no_arrow)
next
  case (Some r)
  have ty: "compound_type_valid tab r" and curly: "\<exists>ts. argument_tokens b = [Group Curly ts]"
    using valid Some by (simp_all add: closure_result_valid_def all_opt_def)
  have enough: "2 * weight (compound_type_tokens r) \<le> n" using budget
    by (simp only: Some closure_result_tokens_def option.case append_Cons weight_nil_cons weight_append; arith)
  have read: "read_type n tab (compound_type_tokens r @ argument_tokens b @ rest) =
           Some (compound_type_ast r,argument_tokens b @ rest)"
    by (rule read_compound_type_at_boundary[OF ty enough]; use curly in auto)
  show ?thesis unfolding Some closure_result_tokens_def
    by (simp add: read ty_sym_def apfst_def)
qed

private lemma read_printed_closure_body:
  assumes valid: "closure_result_valid tab t b" and fuel: "4 * weight (argument_tokens b) + 2 \<le> n"
    and boundary: "operator_boundary 0 rest"
  shows "read_closure_body (read_expr n tab True 0) (map_option compound_type_ast t) (argument_tokens b @ rest) =
      Some (argument_ast b, rest)"
proof -
  have printed: "printed_argument_valid tab b" using valid by (simp add: closure_result_valid_def)
  show ?thesis
  proof (cases t)
    case None
    then show ?thesis by (simp add: read_closure_body_def closure_operand[OF printed fuel boundary]
      del: read_expr.simps)
  next
    case (Some r)
    obtain inner where inner: "argument_tokens b = [Group Curly inner]"
      using valid Some by (auto simp: closure_result_valid_def)
    have body: "read_expr n tab True 0 (argument_tokens b) = Some (argument_ast b, [])"
      using closure_operand[OF printed fuel, of "[]"] by simp
    show ?thesis using body unfolding Some inner
      by (simp add: read_closure_body_def whole_def del: read_expr.simps)
  qed
qed

definition closure_tail_tokens where
  "closure_tail_tokens moved t b = closure_head_tokens moved @ closure_result_tokens t b"

private lemma read_empty_closure:
  assumes body: "read_closure_body parse ret tokens = Some (e,rest)" and shape: "closure_return_parse fuel tab input = Some (ret,tokens)"
  shows "read_closure fuel tab parse moved (ty_sym ''||'' # input) =
      Some (expr_node (EClosure moved [] ret e),rest)"
  using body shape unfolding read_closure_def
  by (simp add: ty_sym_def ty_csv_def ty_parts_def)

lemma read_empty_closure_before:
  assumes expr: "closure_result_valid tab t b" and budget: "4 * weight (closure_tail_tokens moved t b) + 1 \<le> n"
    and boundary: "operator_boundary 0 rest"
  shows "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) (closure_tail_tokens moved t b @ rest) =
    Some (expr_node (EClosure moved [] (map_option compound_type_ast t) (argument_ast b)),rest)"
proof -
  let ?body = "closure_result_tokens t b"
  let ?out = "expr_node (EClosure moved [] (map_option compound_type_ast t) (argument_ast b))"
  obtain k where n: "n = Suc k" using budget by (cases n; auto)
  have k: "4 * weight ?body + 2 \<le> k" using budget unfolding n
    by (cases moved; simp add: closure_tail_tokens_def closure_head_tokens_def token_name_def ty_sym_def; arith)
  have bound: "4 * weight (argument_tokens b) + 2 \<le> k" using closure_result_facts(4)[OF expr] k by arith
  have body: "read_closure_body (read_expr k tab True 0) (map_option compound_type_ast t) (argument_tokens b @ rest) = Some (argument_ast b,rest)"
    by (rule read_printed_closure_body[OF expr bound boundary])
  let ?f = "ty_fuel (closure_tail_tokens moved t b @ rest)"
  have fuel: "2 * weight ?body \<le> ?f"
    unfolding closure_tail_tokens_def by (simp only: ty_fuel_def weight_def[symmetric] weight_append; arith)
  have result: "closure_return_parse ?f tab (?body @ rest) = Some (map_option compound_type_ast t,argument_tokens b @ rest)"
    by (rule read_closure_result[OF expr fuel])
  have prefix: "read_prefix n tab True (closure_tail_tokens moved t b @ rest) = Some (?out,rest)"
    using read_empty_closure[where parse="read_expr k tab True 0" and moved=moved, OF body result]
    unfolding n closure_tail_tokens_def closure_head_tokens_def
    by (cases moved; subst read_prefix.simps(2);
      simp add: read_lit_def token_name_def ty_sym_def Let_def append_assoc del: read_prefix.simps read_expr.simps)
  have tail: "read_suffix n tab True 0 ?out rest = Some (?out,rest)"
    by (rule operator_stop[OF boundary])
  show ?thesis unfolding read_statement_expr_def
    using prefix tail by (cases moved; simp add: closure_tail_tokens_def closure_head_tokens_def ty_sym_def token_name_def)
qed

lemma read_empty_closure_tail:
  assumes expr: "closure_result_valid tab t b" and budget: "4 * weight (closure_tail_tokens moved t b) + 2 \<le> n"
  shows "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) (closure_tail_tokens moved t b) =
    Some (expr_node (EClosure moved [] (map_option compound_type_ast t) (argument_ast b)),[])"
  by (rule read_empty_closure_before[where rest="[]", unfolded append_Nil2, OF expr]; use budget in simp)

private lemma scan_closure_bar:
  "lx_scan (Suc n) (''||'' @ rest) a st = lx_scan n rest (ty_sym ''||'' # a) st"
  by (cases rest; subst lx_scan.simps;
      simp add: lx_next_def lx_punctuation_def lx_space_def lx_name_start_def lx_digit_def
        lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

lemma scan_empty_closure:
  assumes expr: "closure_result_valid tab t b"
  shows "scans_as (closure_head_steps moved + closure_result_steps t b)
      (closure_head_text moved @ closure_result_text t b) (closure_tail_tokens moved t b)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n c s a st
  assume sep: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  let ?expr = "closure_result_text t b"
  let ?cost = "closure_result_steps t b + n"
  let ?ts = "closure_result_tokens t b"
  obtain d ds where written: "?expr = d # ds" and d: "\<not> lx_space d"
    using closure_result_facts(3)[OF expr] by (cases "closure_result_text t b"; auto)
  have scan: "lx_scan ?cost (?expr @ c # s) acc st = lx_scan n (c # s) (rev ?ts @ acc) st" for acc
    by (rule scans[OF scan_closure_result[OF expr] sep])
  have spaces: "lx_scan (Suc ?cost) (CHR '' '' # ?expr @ c # s) acc st =
      lx_scan ?cost (?expr @ c # s) acc st" for acc
    unfolding written by (simp only: append_Cons scan_space[OF d])
  have bars: "lx_scan (Suc (Suc ?cost)) (''|| '' @ ?expr @ c # s) acc st =
      lx_scan ?cost (?expr @ c # s) (ty_sym ''||'' # acc) st" for acc
    using scan_closure_bar[of "Suc ?cost" "CHR '' '' # ?expr @ c # s" acc st] spaces[of "ty_sym ''||'' # acc"]
    by (simp only: append_assoc append_Cons append_Nil)
  have name: "printed_identifier ''move''" by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have sep_word: "CHR '' '' = CHR ''('' \<or> CHR '' '' = CHR '' '' \<or> CHR '' '' = CHR '')'' \<or>
    CHR '' '' = CHR '';'' \<or> CHR '' '' = CHR '','' \<or> CHR '' '' = CHR '':''" by simp
  have no_pipe_space: "\<not> lx_space (CHR ''|'')" by (simp add: lx_space_def)
  have move: "lx_scan (Suc (Suc (Suc (Suc ?cost)))) (''move '' @ ''|| '' @ ?expr @ c # s) a st =
       lx_scan (Suc (Suc ?cost)) (''|| '' @ ?expr @ c # s) (token_name ''move'' # a) st"
    using scan_printed_identifier[OF name sep_word, of "Suc (Suc (Suc ?cost))" "''|| '' @ ?expr @ c # s" a st]
    by (simp only: append_assoc append_Cons append_Nil token_name_def scan_space[OF no_pipe_space])
  show "lx_scan (closure_head_steps moved + closure_result_steps t b + n)
      ((closure_head_text moved @ ?expr) @ c # s) a st =
      lx_scan n (c # s) (rev (closure_tail_tokens moved t b) @ a) st"
    using trans[OF bars[of a] scan] trans[OF move trans[OF bars[of "token_name ''move'' # a"] scan]]
    by (cases moved; simp add: closure_head_steps_def closure_head_text_def closure_tail_tokens_def closure_head_tokens_def
         append_assoc numeral_eq_Suc del: lx_scan.simps)
qed

lemma empty_closure_layout:
  assumes expr: "closure_result_valid tab t b"
  shows "expression_text tab p (expr_node (EClosure moved [] (map_option compound_type_ast t) (argument_ast b))) =
      parenthesize p 0 (closure_head_text moved @ closure_result_text t b)"
    "closure_head_steps moved + closure_result_steps t b \<le> length (closure_head_text moved @ closure_result_text t b)"
    "closure_head_text moved @ closure_result_text t b \<noteq> []"
    "\<not> lx_space (hd (closure_head_text moved @ closure_result_text t b))"
proof -
  show "expression_text tab p (expr_node (EClosure moved [] (map_option compound_type_ast t) (argument_ast b))) =
      parenthesize p 0 (closure_head_text moved @ closure_result_text t b)"
    by (cases moved; simp add: expr_node_def closure_head_text_def closure_result_facts(5)[OF expr] comma_join_def)
  show "closure_head_steps moved + closure_result_steps t b \<le> length (closure_head_text moved @ closure_result_text t b)"
    using closure_result_facts(2)[OF expr] by (cases moved; simp add: closure_head_steps_def closure_head_text_def)
  show "closure_head_text moved @ closure_result_text t b \<noteq> []"
    "\<not> lx_space (hd (closure_head_text moved @ closure_result_text t b))"
    by (cases moved; simp add: closure_head_text_def lx_space_def)+
qed

lemma empty_closure_tail_valid:
  assumes expr: "closure_result_valid tab t b"
  shows "printed_block_valid tab (printed_expression_tail
    (expr_node (EClosure moved [] (map_option compound_type_ast t) (argument_ast b)))
    (closure_head_text moved @ closure_result_text t b)
    (closure_tail_tokens moved t b)
    (closure_head_steps moved + closure_result_steps t b))"
proof (rule printed_expression_tail_valid)
  show "expression_text tab 0 (expr_node (EClosure moved [] (map_option compound_type_ast t) (argument_ast b))) =
      closure_head_text moved @ closure_result_text t b"
    by (cases moved; simp add: expr_node_def parenthesize_def closure_head_text_def closure_result_facts(5)[OF expr]
         comma_join_def)
  show "scans_as (closure_head_steps moved + closure_result_steps t b)
      (closure_head_text moved @ closure_result_text t b) (closure_tail_tokens moved t b)"
    by (rule scan_empty_closure[OF expr])
  show "closure_head_steps moved + closure_result_steps t b \<le> length (closure_head_text moved @ closure_result_text t b)"
    using closure_result_facts(2)[OF expr] by (cases moved; simp add: closure_head_steps_def closure_head_text_def)
  show "closure_head_text moved @ closure_result_text t b \<noteq> []"
    "\<not> lx_space (hd (closure_head_text moved @ closure_result_text t b))"
    by (cases moved; simp add: closure_head_text_def lx_space_def)+
  show "expression_tail_tokens (closure_tail_tokens moved t b)"
    by (cases moved; simp add: closure_tail_tokens_def closure_head_tokens_def expression_tail_tokens_def
        token_name_def ty_sym_def)
next
  fix n
  assume "4 * weight (closure_tail_tokens moved t b) + 2 \<le> n"
  then show "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
     (closure_tail_tokens moved t b) = Some (expr_node (EClosure moved [] (map_option compound_type_ast t) (argument_ast b)),[])"
    by (rule read_empty_closure_tail[OF expr])
qed

lemma closure_parameter_start:
  assumes "parameter_head_valid tab h"
  shows "\<exists>c cs. parameter_head_text h = c # cs \<and> lx_name_start c"
proof (cases h)
  case Anonymous
  show ?thesis unfolding Anonymous
    by (intro exI[of _ "CHR ''_''"] exI[of _ "[]"]; simp add: lx_name_start_def)
next
  case (Named mode name i)
  have name: "printed_identifier name" using assms unfolding Named by simp
  show ?thesis
  proof (cases mode)
    case Shared
    have starts: "lx_starts lx_name_start name"
      using name by (auto simp: printed_identifier_def simple_identifier_def lx_name_start_def)
    obtain c cs where word: "name = c # cs" and c: "lx_name_start c" using starts by (cases name; auto)
    show ?thesis unfolding Named Shared using word c
      by (intro exI[of _ c] exI[of _ cs]; simp)
  next
    case Mut
    show ?thesis unfolding Named Mut
      by (intro exI[of _ "CHR ''m''"] exI[of _ "''ut '' @ name"]; simp add: lx_name_start_def)
  qed
qed

private lemma scan_closure_parameter_bar:
  assumes valid: "parameter_head_valid tab h"
  shows "lx_scan (parameter_head_steps h + n) (parameter_head_text h @ CHR ''|'' # rest) a st =
    lx_scan n (CHR ''|'' # rest) (rev (parameter_head_tokens h) @ a) st"
proof (cases h)
  case Anonymous
  have word: "printed_identifier ''_''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  show ?thesis using scan_identifier_before_closure_bar[OF word, of n rest a st] unfolding Anonymous
    by (simp only: parameter_head_tokens.simps parameter_head_steps.simps parameter_head_text.simps
        One_nat_def add_Suc add_0 rev.simps append_Cons append_Nil)
next
  case (Named mode s i)
  have s: "printed_identifier s" using valid unfolding Named by simp
  show ?thesis
  proof (cases mode)
    case Shared
    show ?thesis unfolding Named Shared
      using scan_identifier_before_closure_bar[OF s, of n rest a st]
      by (simp only: parameter_head_tokens.simps parameter_head_steps.simps parameter_head_text.simps
          mut_text.simps One_nat_def add_Suc add_0 rev.simps append_Cons append_Nil)
  next
    case Mut
    have valid_shared: "parameter_head_valid tab (Named Shared s i)" using valid unfolding Named by simp
    have start: "\<exists>c cs. s = c # cs \<and> lx_name_start c"
      using closure_parameter_start[OF valid_shared] by simp
    then obtain c cs where word: "s = c # cs" "lx_name_start c" by blast

    have not_space: "\<not> lx_space c" using word(2) by (auto simp: lx_name_start_def lx_space_def)
    have mut: "printed_identifier ''mut''"
      by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
    have space: "CHR '' '' = CHR ''('' \<or> CHR '' '' = CHR '' '' \<or> CHR '' '' = CHR '')'' \<or>
        CHR '' '' = CHR '';'' \<or> CHR '' '' = CHR '','' \<or> CHR '' '' = CHR '':'' \<or> CHR '' '' = CHR '']''" by simp
    let ?ts = "s @ CHR ''|'' # rest"
    let ?acc = "Atom NameTok ''mut'' # a"
    have head: "lx_scan (Suc (Suc (Suc n))) (''mut '' @ ?ts) a st =
        lx_scan (Suc (Suc n)) (CHR '' '' # ?ts) ?acc st"
      using scan_printed_identifier_at_separator[OF mut space, of "Suc (Suc n)" ?ts a st]
      by (simp only: append_Cons append_Nil)
    have gap: "lx_scan (Suc (Suc n)) (CHR '' '' # ?ts) ?acc st = lx_scan (Suc n) ?ts ?acc st"
      unfolding word(1) by (simp only: append_Cons scan_space[OF not_space])
    have fuel: "3 + n = Suc (Suc (Suc n))" by simp
    show ?thesis unfolding Named Mut
      using trans[OF head trans[OF gap scan_identifier_before_closure_bar[OF s, of n rest ?acc st]]]
      by (simp only: parameter_head_tokens.simps parameter_head_steps.simps parameter_head_text.simps
          mut_text.simps fuel rev.simps append_Cons append_Nil append_assoc)
  qed
qed

definition closure_param_valid where
  "closure_param_valid tab x = let_form_valid tab (fst x) (snd x) None"

definition closure_param_text where
  "closure_param_text x = let_binding_text (fst x) (snd x)"

definition closure_param_tokens where
  "closure_param_tokens x = binder_tokens (fst x) @ annotation_tokens (snd x)"

definition closure_param_steps where
  "closure_param_steps x = let_binding_steps (fst x) (snd x)"

definition closure_param_ast where
  "closure_param_ast x = (binder_pattern (fst x),map_option compound_type_ast (snd x))"

definition closure_parameters_tokens where
  "closure_parameters_tokens hs = join_tokens (ty_sym '','') (map closure_param_tokens hs)"

definition closure_parameters_ast where
  "closure_parameters_ast hs = map closure_param_ast hs"

private lemma closure_binder_edges:
  assumes valid: "binder_valid tab x"
  shows "binder_tokens x \<noteq> []" "ty_sym ''|'' \<notin> set (binder_tokens x)" "binder_front (binder_text x)"
proof -
  have all: "binder_tokens x \<noteq> [] \<and> ty_sym ''|'' \<notin> set (binder_tokens x) \<and> binder_front (binder_text x)"
  proof (cases x)
    case (SimpleBinder h)
    have ok: "parameter_head_valid tab h" using valid unfolding SimpleBinder by simp
    from closure_parameter_start[OF ok] have front: "binder_front (binder_text x)"
      unfolding SimpleBinder by (auto simp: binder_front_def lx_name_start_def)
    have clean: "parameter_head_tokens h \<noteq> [] \<and> ty_sym ''|'' \<notin> set (parameter_head_tokens h)"
    proof (cases h)
      case Anonymous
      then show ?thesis by (simp add: ty_sym_def)
    next
      case (Named mode s i)
      then show ?thesis by (cases mode; simp add: ty_sym_def)
    qed
    show ?thesis using front clean unfolding SimpleBinder by simp
  next
    case PatternBinder
    then show ?thesis using valid by simp
  qed
  show "binder_tokens x \<noteq> []" "ty_sym ''|'' \<notin> set (binder_tokens x)" "binder_front (binder_text x)" using all by simp_all
qed

lemma closure_param_clean:
  assumes valid: "closure_param_valid tab x"
  shows "ty_sym ''|'' \<notin> set (closure_param_tokens x)" "ty_sym '';'' \<notin> set (closure_param_tokens x)" "ty_sym ''=>'' \<notin> set (closure_param_tokens x)"
proof -
  have p: "binder_valid tab (fst x)" and t: "case_option True (compound_type_valid tab) (snd x)"
    using valid by (simp_all add: closure_param_valid_def let_form_valid_def)
  have ann: "ty_sym sep \<notin> set (annotation_tokens (snd x))"
    if "sep = ''|'' \<or> sep = '';'' \<or> sep = ''=>''" for sep
  proof (cases "snd x")
    case None
    then show ?thesis by (simp add: annotation_tokens_def)
  next
    case (Some ty)
    have "compound_type_valid tab ty" using t unfolding Some by simp
    then have "ty_sym sep \<notin> set (compound_type_tokens ty)"
      by (rule compound_type_no_top_level_separator; use that in blast)
    then show ?thesis using that Some by (auto simp: annotation_tokens_def ty_sym_def)
  qed
  show "ty_sym ''|'' \<notin> set (closure_param_tokens x)" "ty_sym '';'' \<notin> set (closure_param_tokens x)" "ty_sym ''=>'' \<notin> set (closure_param_tokens x)"
    using closure_binder_edges(2)[OF p] binder_markers(1,4)[OF p] ann[of "''|''"] ann[of "'';''"] ann[of "''=>''"]
    by (simp_all add: closure_param_tokens_def)
qed

private lemma closure_param_front:
  assumes valid: "closure_param_valid tab x"
  shows "binder_front (closure_param_text x)"
proof -
  have p: "binder_valid tab (fst x)" using valid by (simp add: closure_param_valid_def let_form_valid_def)
  have front: "binder_front (binder_text (fst x))" by (rule closure_binder_edges(3)[OF p])
  show ?thesis using front by (cases "snd x"; simp add: closure_param_text_def let_binding_text_def
       parameter_text_def binder_front_def hd_append)
qed

private lemma scan_closure_param:
  assumes valid: "closure_param_valid tab x"
    and boundary: "c = CHR '','' \<or> c = CHR ''|''"
  shows "lx_scan (closure_param_steps x + n) (closure_param_text x @ c # rest) a st =
         lx_scan n (c # rest) (rev (closure_param_tokens x) @ a) st"
proof (cases "snd x")
  case (Some ty)
  have ok: "parameter_valid tab (fst x,ty)" using valid unfolding closure_param_valid_def Some
    by (simp add: parameter_valid_def let_form_valid_def)
  show ?thesis unfolding closure_param_steps_def closure_param_text_def closure_param_tokens_def
    let_binding_steps_def let_binding_text_def annotation_tokens_def Some option.case
    by (rule scan_parameter_at_end[OF ok, unfolded parameter_tokens_def prod.case]; use boundary in blast)
next
  case None
  have p: "binder_valid tab (fst x)" using valid by (simp add: closure_param_valid_def let_form_valid_def)
  have scan: "lx_scan (binder_steps (fst x) + n) (binder_text (fst x) @ c # rest) a st =
         lx_scan n (c # rest) (rev (binder_tokens (fst x)) @ a) st"
  proof (cases "fst x")
    case (SimpleBinder h)
    have ok: "parameter_head_valid tab h" using p unfolding SimpleBinder by simp
    show ?thesis
    proof (cases "c = CHR ''|''")
      case True
      show ?thesis unfolding True SimpleBinder binder_steps.simps binder_text.simps binder_tokens.simps by (rule scan_closure_parameter_bar[OF ok])
    next
      case False
      then have comma: "c = CHR '',''" using boundary by blast
      show ?thesis unfolding comma SimpleBinder binder_steps.simps binder_text.simps binder_tokens.simps by (rule scan_parameter_head[OF ok]; simp)
    qed
  next
    case PatternBinder
    show ?thesis using p boundary unfolding PatternBinder binder_valid.simps scans_as_def
      binder_steps.simps binder_text.simps binder_tokens.simps by blast
  qed
  show ?thesis using scan by (simp only: closure_param_steps_def closure_param_text_def closure_param_tokens_def
    let_binding_steps_def let_binding_text_def annotation_tokens_def None option.case append_Nil2)
qed

lemma closure_parameter_piece:
  assumes valid: "closure_param_valid tab h"
  shows "piece_valid_before (CHR ''|'') closure_param_steps closure_param_text closure_param_tokens h"
proof -
  have nonspace: "\<exists>c cs. closure_param_text h = c # cs \<and> \<not> lx_space c"
    unfolding closure_param_text_def by (rule let_binding_start[OF valid[unfolded closure_param_valid_def]])
  show ?thesis unfolding piece_valid_before_def
    by (intro conjI nonspace; unfold lexes_piece_before_def; intro allI impI; rule scan_closure_param[OF valid]; assumption)
qed

private lemma closure_param_chunk:
  assumes valid: "closure_param_valid tab x"
  shows "closure_param_tokens x \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 (closure_param_tokens x)"
proof (cases "snd x")
  case None
  have p: "binder_valid tab (fst x)" using valid by (simp add: closure_param_valid_def let_form_valid_def)
  show ?thesis using closure_binder_edges(1)[OF p] binder_delimiters(2)[OF p]
    by (simp add: None closure_param_tokens_def annotation_tokens_def)
next
  case (Some ty)
  have ok: "parameter_valid tab (fst x,ty)" using valid unfolding closure_param_valid_def Some
    by (simp add: parameter_valid_def let_form_valid_def)
  show ?thesis using opaque_parameter_before_comma[OF ok]
    by (simp add: Some closure_param_tokens_def annotation_tokens_def parameter_tokens_def)
qed

private lemma read_closure_param_form:
  assumes valid: "closure_param_valid tab x" and budget: "2 * weight (closure_param_tokens x) + 1 \<le> n"
  shows "read_closure_param n tab (closure_param_tokens x) = Some (closure_param_ast x)"
proof -
  obtain k where n: "n = Suc k" using budget by (cases n; auto)
  let ?p = "fst x"
  show ?thesis
  proof (cases "snd x")
    case None
    have p: "binder_valid tab ?p" using valid by (simp add: closure_param_valid_def let_form_valid_def)
    have tokens: "closure_param_tokens x = binder_tokens ?p" by (simp add: None closure_param_tokens_def annotation_tokens_def)
    have enough: "2 * weight (binder_tokens ?p) + 1 \<le> Suc k" using budget unfolding n tokens by arith
    have split: "ty_parts (ty_sym '':'') (binder_tokens ?p) = [binder_tokens ?p]"
      using split_angle_joined_parts[of "ty_sym '':''" "[binder_tokens ?p]"] binder_delimiters(1)[OF p]
      by (simp add: ty_sym_def)
    show ?thesis unfolding read_closure_param_def tokens closure_param_ast_def None n split
      by (simp only: list.case read_binder[OF p enough] option.map)
  next
    case (Some ty)
    have ok: "parameter_valid tab (?p,ty)" using valid unfolding closure_param_valid_def Some
      by (simp add: parameter_valid_def let_form_valid_def)
    have tokens: "closure_param_tokens x = parameter_tokens (?p,ty)"
      by (simp add: Some closure_param_tokens_def annotation_tokens_def parameter_tokens_def)
    have enough: "2 * weight (parameter_tokens (?p,ty)) \<le> Suc k" using budget unfolding n tokens by arith
    have read: "read_param n tab (closure_param_tokens x) = Some (parameter_ast (?p,ty))"
      unfolding n tokens by (rule read_parameter[OF ok enough])
    obtain left right where split: "ty_parts (ty_sym '':'') (closure_param_tokens x) = [left,right]"
      using read unfolding read_param_def by (auto split: list.splits)
    show ?thesis unfolding read_closure_param_def split closure_param_ast_def Some
      by (simp only: list.case read parameter_ast_def prod.case option.map apsnd_def map_prod_simp id_apply)
  qed
qed

lemma read_closure_parameters:
  assumes hs: "list_all (closure_param_valid tab) hs"
    and fuel: "2 * weight (closure_parameters_tokens hs) + 1 \<le> n"
  shows "ty_map_options (read_closure_param n tab) (ty_csv (closure_parameters_tokens hs)) =
    Some (closure_parameters_ast hs)"
proof -
  have flat: "list_all (\<lambda>ts. ts \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 ts) (map closure_param_tokens hs)"
    using hs unfolding list_all_iff by (auto dest: closure_param_chunk)
  have csv: "ty_csv (closure_parameters_tokens hs) = map closure_param_tokens hs"
    unfolding closure_parameters_tokens_def by (rule csv_of_angle_chunks[OF flat])
  have all: "list_all (\<lambda>h. read_closure_param n tab (closure_param_tokens h) = Some (closure_param_ast h)) hs"
    unfolding list_all_iff
  proof (intro ballI)
    fix h assume h: "h \<in> set hs"
    have valid: "closure_param_valid tab h" using hs h by (simp add: list_all_iff)
    have piece: "closure_param_tokens h \<in> set (map closure_param_tokens hs)" using h by simp
    have enough: "2 * weight (closure_param_tokens h) + 1 \<le> n"
      using weight_join_contains[OF piece, of "ty_sym '',''"] fuel unfolding closure_parameters_tokens_def by arith
    show "read_closure_param n tab (closure_param_tokens h) = Some (closure_param_ast h)"
      by (rule read_closure_param_form[OF valid enough])
  qed
  show ?thesis unfolding csv closure_parameters_ast_def
    by (rule read_complete_list[where reader="read_closure_param n tab" and encode=closure_param_tokens
          and expected=closure_param_ast, OF all])
qed

lemma closure_parameters_clean:
  assumes "list_all (closure_param_valid tab) hs"
  shows "ty_sym ''|'' \<notin> set (closure_parameters_tokens hs)" "ty_sym '';'' \<notin> set (closure_parameters_tokens hs)" "ty_sym ''=>'' \<notin> set (closure_parameters_tokens hs)"
proof -
  have safe: "Atom PunctTok ''|'' \<notin> set (closure_param_tokens h) \<and>
      Atom PunctTok '';'' \<notin> set (closure_param_tokens h) \<and> Atom PunctTok ''=>'' \<notin> set (closure_param_tokens h)" if "closure_param_valid tab h" for h
    using closure_param_clean[OF that] unfolding ty_sym_def by simp
  show "ty_sym ''|'' \<notin> set (closure_parameters_tokens hs)" "ty_sym '';'' \<notin> set (closure_parameters_tokens hs)" "ty_sym ''=>'' \<notin> set (closure_parameters_tokens hs)"
    using assms unfolding closure_parameters_tokens_def
    by (induction hs; auto simp: ty_sym_def dest: safe)+
qed

lemma read_nonempty_parameter_closure:
  assumes parameters: "list_all (closure_param_valid tab) hs" and fuel: "2 * weight (closure_parameters_tokens hs) + 1 \<le> n"
    and parse: "read_closure_body read ret input = Some (e,rest)" and result: "closure_return_parse n tab body = Some (ret,input)"
  shows "read_closure n tab read moved (ty_sym ''|'' # closure_parameters_tokens hs @ ty_sym ''|'' # body) =
    Some (expr_node (EClosure moved (closure_parameters_ast hs) ret e),rest)"
proof -
  have clean: "ty_sym ''|'' \<notin> set (closure_parameters_tokens hs)"
    by (rule closure_parameters_clean(1)[OF parameters])
  have split: "split_plain (ty_sym ''|'') (closure_parameters_tokens hs @ ty_sym ''|'' # body) =
    (closure_parameters_tokens hs,ty_sym ''|'' # body)"
    by (rule split_plain_before_separator[OF _ clean]; simp add: ty_sym_def)
  show ?thesis unfolding read_closure_def
    using split read_closure_parameters[OF parameters fuel] parse result
    by (simp add: ty_sym_def)
qed


definition parameter_closure_prefix where
  "parameter_closure_prefix moved = (if moved then [token_name ''move''] else [])"

definition parameter_closure_text where
  "parameter_closure_text moved hs t b =
    (if moved then ''move '' else []) @ ''|'' @ comma_join (map closure_param_text hs) @ ''| '' @ closure_result_text t b"

definition parameter_closure_tokens where
  "parameter_closure_tokens moved hs t b =
    parameter_closure_prefix moved @ ty_sym ''|'' # closure_parameters_tokens hs @ ty_sym ''|'' # closure_result_tokens t b"

definition parameter_closure_ast where
  "parameter_closure_ast moved hs t b = expr_node (EClosure moved (closure_parameters_ast hs) (map_option compound_type_ast t) (argument_ast b))"

definition parameter_closure_steps where
  "parameter_closure_steps moved hs t b =
    (if moved then 2 else 0) + 3 + comma_list_steps closure_param_steps hs + closure_result_steps t b"

private lemma scan_single_closure_bar:
  assumes "c \<noteq> CHR ''|''" "c \<noteq> CHR ''=''"
  shows "lx_scan (Suc n) (CHR ''|'' # c # rest) a st =
    lx_scan n (c # rest) (ty_sym ''|'' # a) st"
  using assms
  by (subst lx_scan.simps; simp add: lx_next_def lx_punctuation_def lx_space_def lx_name_start_def lx_digit_def
      lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

lemma read_parameter_closure_at:
  assumes expr: "closure_result_valid tab t b" and params: "list_all (closure_param_valid tab) hs"
    and budget: "4 * weight (parameter_closure_tokens moved hs t b) + 1 \<le> n"
    and boundary: "operator_boundary 0 rest" "stopped_suffix 0 rest"
  shows "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) (parameter_closure_tokens moved hs t b @ rest) =
    Some (parameter_closure_ast moved hs t b,rest)"
proof -
  let ?input = "parameter_closure_tokens moved hs t b @ rest"
  let ?body = "closure_result_tokens t b @ rest"
  let ?tokens = "ty_sym ''|'' # closure_parameters_tokens hs @ ty_sym ''|'' # ?body"
  let ?out = "parameter_closure_ast moved hs t b"
  obtain k where n: "n = Suc k" using budget by (cases n; auto)
  have k: "4 * weight (closure_result_tokens t b) + 2 \<le> k" using budget unfolding n
    by (cases moved; simp add: parameter_closure_tokens_def parameter_closure_prefix_def token_name_def ty_sym_def weight_append; arith)
  have bound: "4 * weight (argument_tokens b) + 2 \<le> k" using closure_result_facts(4)[OF expr] k by arith
  have body: "read_closure_body (read_expr k tab True 0) (map_option compound_type_ast t) (argument_tokens b @ rest) =
      Some (argument_ast b,rest)"
    by (rule read_printed_closure_body[OF expr bound boundary(1)])
  have ret_budget: "2 * weight (closure_result_tokens t b) \<le> ty_fuel ?input"
    by (simp only: ty_fuel_def weight_def[symmetric] parameter_closure_tokens_def weight_append weight_nil_cons; arith)
  have result: "closure_return_parse (ty_fuel ?input) tab ?body =
           Some (map_option compound_type_ast t,argument_tokens b @ rest)"
    by (rule read_closure_result[OF expr ret_budget])
  have positive: "2 * weight (closure_parameters_tokens hs) + 1 \<le> ty_fuel ?input"
    by (simp only: ty_fuel_def weight_def[symmetric] parameter_closure_tokens_def weight_append weight_nil_cons; arith)
  have replay: "read_closure (ty_fuel ?input) tab (read_expr k tab True 0) moved ?tokens = Some (?out,rest)"
    unfolding parameter_closure_ast_def
    by (rule read_nonempty_parameter_closure[where read="read_expr k tab True 0", OF params positive body result])
  have pref: "read_prefix n tab True ?input = Some (?out,rest)"
    using replay unfolding n parameter_closure_tokens_def parameter_closure_prefix_def
    by (cases moved; subst read_prefix.simps(2);
      simp add: read_lit_def token_name_def ty_sym_def Let_def append_assoc del: read_prefix.simps read_expr.simps)
  have after: "read_suffix n tab True 0 ?out rest = Some (?out,rest)"
    unfolding n by (rule stopped_read_suffix[OF boundary(2)])
  show ?thesis unfolding read_statement_expr_def
    using pref after by (cases moved; simp add: parameter_closure_tokens_def parameter_closure_prefix_def token_name_def ty_sym_def)
qed

lemma read_parameter_closure_before:
  assumes expr: "closure_result_valid tab t b" and params: "list_all (closure_param_valid tab) hs"
    and budget: "4 * weight (parameter_closure_tokens moved hs t b) + 2 \<le> n"
    and boundary: "operator_boundary 0 rest" "stopped_suffix 0 rest"
  shows "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) (parameter_closure_tokens moved hs t b @ rest) =
    Some (parameter_closure_ast moved hs t b,rest)"
  by (rule read_parameter_closure_at[OF expr params _ boundary]; use budget in simp)

lemma scan_parameter_closure:
  assumes expr: "closure_result_valid tab t b" and params: "list_all (closure_param_valid tab) hs"
      and nonempty: "hs \<noteq> []"
  shows "scans_as (parameter_closure_steps moved hs t b) (parameter_closure_text moved hs t b)
      (parameter_closure_tokens moved hs t b)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n c rest a st
  assume edge: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  let ?parameters = "comma_join (map closure_param_text hs)"
  let ?arg_steps = "comma_list_steps closure_param_steps hs"
  let ?params = "closure_parameters_tokens hs"
  let ?body = "closure_result_text t b"
  let ?b = "closure_result_steps t b + n"
  let ?tail = "?body @ c # rest"
  let ?after_parameters = "CHR ''|'' # CHR '' '' # ?tail"
  let ?heading = "CHR ''|'' # ?parameters @ ?after_parameters"
  let ?h = "Suc (?arg_steps + Suc (Suc ?b))"
  obtain h hs' where hs: "hs = h # hs'" using nonempty by (cases hs; auto)
  have h: "closure_param_valid tab h" using params unfolding hs by simp
  obtain d ds where front: "closure_param_text h = d # ds" "d \<noteq> CHR ''|''" "d \<noteq> CHR ''=''"
    using closure_param_front[OF h] by (cases "closure_param_text h"; auto simp: binder_front_def)
  obtain first_suffix where first: "?parameters = d # first_suffix"
    unfolding hs using front(1) by (cases hs'; auto simp: comma_join_def)
  have d: "d \<noteq> CHR ''|''" "d \<noteq> CHR ''=''" using front(2,3) by simp_all
  have first: "lx_scan ?h ?heading acc st =
      lx_scan (?arg_steps + Suc (Suc ?b)) (?parameters @ ?after_parameters) (ty_sym ''|'' # acc) st" for acc
    unfolding first by (simp only: append_Cons scan_single_closure_bar[OF d])
  have pieces: "list_all (piece_valid_before (CHR ''|'') closure_param_steps closure_param_text closure_param_tokens) hs"
    using params by (auto simp: list_all_iff intro: closure_parameter_piece)
  have arguments: "lx_scan (?arg_steps + Suc (Suc ?b)) (?parameters @ ?after_parameters) (ty_sym ''|'' # acc) st =
      lx_scan (Suc (Suc ?b)) ?after_parameters (rev ?params @ ty_sym ''|'' # acc) st" for acc
    unfolding closure_parameters_tokens_def by (rule scan_comma_list_before[OF pieces])
  have close: "lx_scan (Suc (Suc ?b)) ?after_parameters acc st =
      lx_scan (Suc ?b) (CHR '' '' # ?tail) (ty_sym ''|'' # acc) st" for acc
    by (rule scan_single_closure_bar; simp)
  obtain c' cs where body: "?body = c' # cs" "\<not> lx_space c'"
    using closure_result_facts(3)[OF expr] by (cases "closure_result_text t b"; auto)
  have gap: "lx_scan (Suc ?b) (CHR '' '' # ?tail) acc st = lx_scan ?b ?tail acc st" for acc
    unfolding body(1) by (simp only: append_Cons scan_space[OF body(2)])
  have body: "lx_scan ?b ?tail acc st = lx_scan n (c # rest) (rev (closure_result_tokens t b) @ acc) st" for acc
    by (rule scans[OF scan_closure_result[OF expr] edge])
  have lex: "lx_scan ?h ?heading acc st = lx_scan n (c # rest)
      (rev (closure_result_tokens t b) @ ty_sym ''|'' # rev ?params @ ty_sym ''|'' # acc) st" for acc
    by (rule trans[OF first trans[OF arguments trans[OF close trans[OF gap body]]]])
  have move: "lx_scan (Suc (Suc ?h)) (''move '' @ ?heading) a st =
      lx_scan ?h ?heading (token_name ''move'' # a) st"
  proof -
    have id: "printed_identifier ''move''"
      by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
    have space: "CHR '' '' = CHR ''('' \<or> CHR '' '' = CHR '' '' \<or> CHR '' '' = CHR '')'' \<or> CHR '' '' = CHR '';'' \<or>
        CHR '' '' = CHR '','' \<or> CHR '' '' = CHR '':'' \<or> CHR '' '' = CHR '']''" by simp
    have no_space: "\<not> lx_space (CHR ''|'')" by (simp add: lx_space_def)
    show ?thesis using scan_printed_identifier_at_separator[OF id space, of "Suc ?h" ?heading a st]
      by (simp only: append_assoc append_Cons append_Nil token_name_def scan_space[OF no_space])
  qed
  have fuel_true: "parameter_closure_steps True hs t b + n = Suc (Suc ?h)"
    and fuel_false: "parameter_closure_steps False hs t b + n = ?h"
    by (simp_all add: parameter_closure_steps_def)
  show "lx_scan (parameter_closure_steps moved hs t b + n) (parameter_closure_text moved hs t b @ c # rest) a st =
      lx_scan n (c # rest) (rev (parameter_closure_tokens moved hs t b) @ a) st"
    using lex[of a] trans[OF move lex[of "token_name ''move'' # a"]]
    by (cases moved; simp only: parameter_closure_text_def parameter_closure_tokens_def parameter_closure_prefix_def
        fuel_true fuel_false if_True if_False simp_thms append_Cons append_Nil append_assoc rev_append rev.simps)
qed

lemma print_parameter_closure:
  assumes expr: "closure_result_valid tab t b" and params: "list_all (closure_param_valid tab) hs"
  shows "expression_text tab 0 (parameter_closure_ast moved hs t b) = parameter_closure_text moved hs t b"
proof -
  have pieces:
    "map (\<lambda>(p,t). pattern_text_in tab True p @ optional_text '': '' (type_text tab) t)
      (closure_parameters_ast hs) = map closure_param_text hs"
    using params unfolding closure_parameters_ast_def
  proof (induction hs)
    case Nil
    show ?case by simp
  next
    case (Cons h hs)
    have valid: "closure_param_valid tab h" using Cons.prems by simp
    have pat: "binder_valid tab (fst h)" using valid by (simp add: closure_param_valid_def let_form_valid_def)
    have print: "case_prod (\<lambda>p t. pattern_text_in tab True p @ optional_text '': '' (type_text tab) t)
        (closure_param_ast h) = closure_param_text h"
    proof (cases "snd h")
      case None
      show ?thesis by (simp add: None closure_param_ast_def closure_param_text_def let_binding_text_def
        optional_text_def print_signature_binder[OF pat])
    next
      case (Some ty)
      have ok: "parameter_valid tab (fst h,ty)" using valid unfolding closure_param_valid_def Some
        by (simp add: parameter_valid_def let_form_valid_def)
      show ?thesis by (simp add: Some closure_param_ast_def closure_param_text_def let_binding_text_def
        optional_text_def parameter_text_agrees[OF ok, unfolded append_Cons append_Nil])
    qed
    show ?case using Cons.IH Cons.prems print by simp
  qed
  show ?thesis unfolding parameter_closure_ast_def parameter_closure_text_def expr_node_def
    by (simp add: parenthesize_def pieces closure_result_facts(5)[OF expr])
qed

lemma parameter_closure_width:
  assumes expr: "closure_result_valid tab t b" and params: "list_all (closure_param_valid tab) hs"
  shows "parameter_closure_steps moved hs t b \<le> length (parameter_closure_text moved hs t b)"
proof -
  have each: "list_all (\<lambda>h. closure_param_steps h \<le> length (closure_param_text h)) hs"
    unfolding list_all_iff
  proof (intro ballI)
    fix h assume "h \<in> set hs"
    then have valid: "closure_param_valid tab h" using params by (simp add: list_all_iff)
    show "closure_param_steps h \<le> length (closure_param_text h)"
      unfolding closure_param_steps_def closure_param_text_def
      by (rule binding_size[OF valid[unfolded closure_param_valid_def]])
  qed
  show ?thesis using comma_list_fuel[OF each] closure_result_facts(2)[OF expr]
    by (cases moved; simp add: parameter_closure_text_def parameter_closure_steps_def; arith)
qed

lemma parameter_closure_text_front:
  "parameter_closure_text moved hs t b \<noteq> []" "\<not> lx_space (hd (parameter_closure_text moved hs t b))"
  by (cases moved; simp add: parameter_closure_text_def lx_space_def)+

lemma parameter_closure_token_front:
  "expression_tail_tokens (parameter_closure_tokens moved hs t b)"
  by (cases moved; simp add: parameter_closure_tokens_def parameter_closure_prefix_def
      expression_tail_tokens_def token_name_def ty_sym_def)

lemma parameter_closure_tail_valid:
  assumes expr: "closure_result_valid tab t b" and params: "list_all (closure_param_valid tab) hs" and nonempty: "hs \<noteq> []"
  shows "printed_block_valid tab (printed_expression_tail (parameter_closure_ast moved hs t b)
    (parameter_closure_text moved hs t b) (parameter_closure_tokens moved hs t b) (parameter_closure_steps moved hs t b))"
proof -
  let ?ts = "parameter_closure_tokens moved hs t b"
  have parsed: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ?ts =
      Some (parameter_closure_ast moved hs t b,[])" if limit: "4 * weight ?ts + 2 \<le> n" for n
  proof -
    have stop: "operator_boundary 0 []" "stopped_suffix 0 []" by simp_all
    show ?thesis using read_parameter_closure_before[OF expr params limit stop] by simp
  qed
  show ?thesis
    by (rule printed_expression_tail_valid[OF print_parameter_closure[OF expr params]
        scan_parameter_closure[OF expr params nonempty] parameter_closure_width[OF expr params]
        parameter_closure_text_front(1,2) parameter_closure_token_front parsed])
qed


end

end
