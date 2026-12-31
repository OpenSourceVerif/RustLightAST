theory Roundtrip_Printed_Statements
  imports Roundtrip_Printed_Blocks
begin

context begin

definition prepend_statement_fragment where
  "prepend_statement_fragment s text tokens steps f =
    \<lparr>printed_block_ast = join_block_statement s (printed_block_ast f),
     printed_block_content = text @ '';'' @
       (if printed_block_content f = [] then [] else CHR '' '' # printed_block_content f),
     printed_block_tokens = tokens @ ty_sym '';'' # printed_block_tokens f,
     printed_block_steps = steps + 1 + printed_block_steps f +
      (if printed_block_content f = [] then 0 else 1)\<rparr>"

lemma prepend_statement_fragment_valid:
  assumes print: "statement_text tab s = text @ '';''"
    and start: "text \<noteq> []" "\<not> lx_space (hd text)"
    and fuel: "steps \<le> length text"
    and scan: "scans_as steps text tokens"
    and replay: "\<And>n after ss tail. 4 * weight tokens + 2 \<le> n \<Longrightarrow>
      read_rust_block n tab after = Some (Body ss tail) \<Longrightarrow>
      read_rust_block (Suc n) tab (tokens @ ty_sym '';'' # after) = Some (Body (s # ss) tail)"
    and body: "printed_block_valid tab f"
  shows "printed_block_valid tab (prepend_statement_fragment s text tokens steps f)"
proof -
  obtain ss tail where ast: "printed_block_ast f = Body ss tail"
    by (cases "printed_block_ast f"; auto)
  let ?text = "printed_block_content f"
  let ?toks = "printed_block_tokens f"
  let ?steps = "printed_block_steps f"
  let ?htext = "text"
  let ?htoks = "tokens"
  let ?all_text = "?htext @ '';'' @ (if ?text = [] then [] else CHR '' '' # ?text)"
  let ?all_toks = "?htoks @ ty_sym '';'' # ?toks"
  let ?all_steps = "steps + 1 + ?steps + (if ?text = [] then 0 else 1)"
  have start_f: "?text = [] \<or> (\<exists>c cs. ?text = c # cs \<and> \<not> lx_space c)"
    using body unfolding printed_block_valid_def by (cases ?text; auto)
  have start_all: "\<not> lx_space (hd ?all_text)"
    using start by auto
  have nonempty: "?all_text \<noteq> []" by simp
  have bound: "?all_steps \<le> length ?all_text"
    using fuel printed_block_fuel[OF body]
    by (cases "?text = []"; simp; arith)
  have scans_f: "scans_as ?steps ?text ?toks" using body unfolding printed_block_valid_def by simp
  have lex: "scans_as ?all_steps ?all_text ?all_toks"
    by (rule scans_as_statement[OF scan scans_f start_f])
  let ?ast = "Body (s # ss) tail"
  let ?tail_text = "map (statement_text tab) ss @ case_option [] (\<lambda>x. [expression_text tab 0 x]) tail"
  have wrapped: "braces (text_join '' '' ?tail_text) = braces ?text"
    using print_printed_block[OF body] unfolding ast by (cases tail; simp)
  have rest_text: "text_join '' '' ?tail_text = ?text" by (rule braces_injective[OF wrapped])
  have emptiness: "(?tail_text = []) = (?text = [])"
    using printed_block_empty[OF body] unfolding ast by (cases ss; cases tail; simp)
  have printed: "block_text tab ?ast = braces ?all_text"
    unfolding block_text.simps list.map append_Cons
    using rest_text emptiness print
    by (cases tail; auto split: list.splits)
  have parser: "read_rust_block n tab ?all_toks = Some ?ast"
    if budget: "4 * weight ?all_toks + 4 \<le> n" for n
  proof -
    obtain k where n: "n = Suc k" using budget by (cases n; auto)
    have total: "4 * (weight ?htoks + 1 + weight ?toks) + 4 \<le> Suc k"
      using budget by (simp add: n ty_sym_def add.assoc)
    have head_budget: "4 * weight ?htoks + 2 \<le> k" using total by arith
    have tail_budget: "4 * weight ?toks + 4 \<le> k" using total by arith
    have read: "read_rust_block k tab ?toks = Some (Body ss tail)"
      using body tail_budget unfolding printed_block_valid_def ast by simp
    show ?thesis unfolding n by (rule replay[OF head_budget read])
  qed
  show ?thesis unfolding printed_block_valid_def prepend_statement_fragment_def
    using ast start_all nonempty bound lex printed parser by (simp add: join_block_statement_def)
qed

private lemma prepended_statement_not_tail:
  "(case b of Body ss tail \<Rightarrow> Body (s # ss) tail) \<noteq> Body [] (Some e)"
  by (cases b; simp)

lemma statement_tail_reads_as_expression:
  assumes parsed: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ts = Some (e,[])"
  shows "read_expr (Suc n) tab True 0 ts = Some (e,[])"
proof -
  obtain lhs rest where prefix: "read_prefix n tab True ts = Some (lhs,rest)"
    using parsed unfolding read_statement_expr_def
    by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have "read_suffix n tab True 0 lhs rest = Some (e,[])"
  proof (cases "starts_block_expression ts \<and> \<not> ty_starts (ty_sym ''.'') rest")
    case True
    then have "lhs = e" "rest = []" using parsed prefix by (simp_all add: read_statement_expr_def)
    then show ?thesis by (simp add: stopped_read_suffix[of _ "[]"])
  next
    case False
    show ?thesis using parsed
      by (simp only: read_statement_expr_def prefix Option.bind.simps prod.case if_not_P[OF False])
  qed
  with prefix show ?thesis by (simp only: read_expr.simps(2) Option.bind.simps prod.case)
qed


private lemma read_tail_without_skipped_statement:
  assumes read: "read_rust_block (Suc n) tab ts = Some (Body [] (Some e))"
    and start: "\<not> ty_starts (ty_sym '';'') ts"
  shows "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ts = Some (e,[])"
proof -
  obtain t rest where ts: "ts = t # rest" using read
    by (cases ts; simp del: read_rust_block.simps add: read_rust_block.simps(2))
  have not_semi: "t \<noteq> ty_sym '';''" using start unfolding ts by (cases t; auto simp: ty_sym_def)
  show ?thesis using read unfolding ts
    apply (subst (asm) read_rust_block.simps(2))
    using not_semi
    by (auto simp: Let_def Option.bind_eq_Some_conv prepended_statement_not_tail
        split: prod.splits blk.splits if_splits del: read_rust_block.simps; metis surj_pair)
qed

lemma read_printed_expression_body:
  assumes body: "printed_block_valid tab f" and ast: "printed_block_ast f = Body [] (Some e)"
    and start: "\<not> ty_starts (ty_sym '';'') (printed_block_tokens f)"
    and enough: "4 * weight (printed_block_tokens f) + 4 \<le> fuel"
  shows "read_expr fuel tab True 0 (printed_block_tokens f) = Some (e,[])"
proof -
  obtain k where fuel: "fuel = Suc k" using enough by (cases fuel; auto)
  from body enough have "read_rust_block fuel tab (printed_block_tokens f) = Some (Body [] (Some e))"
    unfolding printed_block_valid_def ast by simp
  then have read: "read_rust_block (Suc k) tab (printed_block_tokens f) = Some (Body [] (Some e))"
    unfolding fuel .
  show ?thesis unfolding fuel
    by (rule statement_tail_reads_as_expression[OF read_tail_without_skipped_statement[OF read start]])
qed

definition printed_return_text where
  "printed_return_text f = ''return '' @ printed_block_content f"

definition printed_return_tokens where
  "printed_return_tokens f = token_name ''return'' # printed_block_tokens f"

definition printed_return_steps where
  "printed_return_steps f = 2 + printed_block_steps f"

private lemma scan_return_fragment:
  assumes lex: "scans_as k text tokens"
    and first: "text = d # ds" "\<not> lx_space d"
  shows "scans_as (2 + k) (''return '' @ text) (token_name ''return'' # tokens)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n c rest a st
  assume sep: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  have name: "printed_identifier ''return''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have space: "CHR '' '' = CHR ''('' \<or> CHR '' '' = CHR '' '' \<or> CHR '' '' = CHR '')'' \<or>
    CHR '' '' = CHR '';'' \<or> CHR '' '' = CHR '','' \<or> CHR '' '' = CHR '':''" by simp
  let ?tail = "text @ c # rest"
  let ?stack = "token_name ''return'' # a"
  have first_step: "lx_scan (Suc (Suc (k + n))) (''return'' @ CHR '' '' # ?tail) a st =
        lx_scan (Suc (k + n)) (CHR '' '' # ?tail) ?stack st"
    using scan_printed_identifier[OF name space, of "Suc (k+n)" ?tail a st] unfolding token_name_def .
  have layout: "lx_scan (Suc (k + n)) (CHR '' '' # ?tail) ?stack st =
        lx_scan (k + n) ?tail ?stack st"
    using scan_space[OF first(2), of "k+n" "ds @ c # rest" ?stack st] unfolding first(1) by simp
  show "lx_scan (2 + k + n) ((''return '' @ text) @ c # rest) a st =
      lx_scan n (c # rest) (rev (token_name ''return'' # tokens) @ a) st"
    using trans[OF first_step trans[OF layout scans[OF lex sep, of n rest ?stack st]]]
    by (simp only: append_assoc append_Cons append_Nil numeral_2_eq_2 add_Suc add_0 rev.simps)
qed

lemma prepend_printed_return:
  assumes expr: "printed_block_valid tab value" and ast: "printed_block_ast value = Body [] (Some e)"
    and clean: "ty_sym '';'' \<notin> set (printed_block_tokens value)"
    and body: "printed_block_valid tab more"
  shows "printed_block_valid tab (prepend_statement_fragment (SReturn (Some e))
    (printed_return_text value) (printed_return_tokens value) (printed_return_steps value) more)"
proof -
  let ?text = "printed_block_content value"
  let ?ts = "printed_block_tokens value"
  let ?head = "printed_return_text value"
  let ?head_tokens = "printed_return_tokens value"
  let ?steps = "printed_return_steps value"
  have expr_text: "expression_text tab 0 e = ?text"
  proof -
    have "braces (expression_text tab 0 e) = braces ?text" using print_printed_block[OF expr] unfolding ast by simp
    then show ?thesis by (rule braces_injective)
  qed
  have nonempty_text: "?text \<noteq> []" using printed_block_empty[OF expr] unfolding ast by simp
  obtain d ds where first: "?text = d # ds" "\<not> lx_space d"
    using expr nonempty_text unfolding printed_block_valid_def by (cases ?text; auto)
  have printed: "statement_text tab (SReturn (Some e)) = ?head @ '';''"
    unfolding printed_return_text_def by (simp add: expr_text optional_text_def)
  have start: "?head \<noteq> []" "\<not> lx_space (hd ?head)"
    by (simp_all add: printed_return_text_def lx_space_def)
  have width: "?steps \<le> length ?head"
    using printed_block_fuel[OF expr] unfolding printed_return_steps_def printed_return_text_def by simp
  have lex: "scans_as ?steps ?head ?head_tokens"
    unfolding printed_return_steps_def printed_return_text_def printed_return_tokens_def
    by (rule scan_return_fragment[OF _ first]; use expr in \<open>simp add: printed_block_valid_def\<close>)
  have replay: "read_rust_block (Suc n) tab (?head_tokens @ ty_sym '';'' # after) =
      Some (Body (SReturn (Some e) # ss) tail)"
    if budget: "4 * weight ?head_tokens + 2 \<le> n"
      and remain: "read_rust_block n tab after = Some (Body ss tail)"
    for n after ss tail
  proof -
    have valid: "4 * weight ?ts + 4 \<le> n"
      using budget unfolding printed_return_tokens_def by (simp add: token_name_def; arith)
    have non_semi: "\<not> ty_starts (ty_sym '';'') ?ts"
      using clean by (cases ?ts; auto simp: ty_sym_def elim!: ty_same_atom.elims)
    have read: "read_expr n tab True 0 ?ts = Some (e,[])"
      by (rule read_printed_expression_body[OF expr ast non_semi valid])
    have nil_prefix: "read_prefix k tab True [] = None" for k by (cases k; simp)
    have nonempty: "?ts \<noteq> []" using read by (cases n; auto simp: nil_prefix)
    have parsed: "(if ?ts = [] then Some None else map_option Some (whole (read_expr n tab True 0) ?ts)) = Some (Some e)"
      by (simp add: nonempty whole_def read)
    have split: "split_plain (ty_sym '';'') (?ts @ ty_sym '';'' # after) = (?ts,ty_sym '';'' # after)"
      by (rule split_plain_before_separator[OF _ clean]; simp add: ty_sym_def)
    show ?thesis unfolding printed_return_tokens_def
      by (simp only: append_Cons read_return_statement[OF split parsed remain])
  qed
  show ?thesis by (rule prepend_statement_fragment_valid[OF printed start width lex replay body])
qed

definition initialized_let_tokens where
  "initialized_let_tokens p t ts = let_form_tokens p t None @ ty_sym ''='' # ts"

lemma read_initialized_let:
  assumes valid: "let_form_valid tab p t None"
    and clean: "ty_sym '';'' \<notin> set value"
    and rhs: "read_expr k tab True 0 value = Some (e,[])"
    and rest: "read_rust_block k tab tail = Some (Body ss r)"
  shows "read_rust_block (Suc k) tab (initialized_let_tokens p t value @ ty_sym '';'' # tail) =
       Some (Body (SLet (binder_pattern p) (map_option compound_type_ast t) (Some e) # ss) r)"
proof -
  let ?p = "binder_tokens p"
  let ?t = "annotation_tokens t"
  let ?v = "ty_sym ''='' # value"
  let ?binding = "?p @ ?t @ ?v"
  let ?input = "token_name ''let'' # ?binding @ ty_sym '';'' # tail"
  have good: "binder_valid tab p" and types: "case_option True (compound_type_valid tab) t"
    using valid by (simp_all add: let_form_valid_def)
  have t_atoms: "ty_sym '';'' \<notin> set ?t \<and> ty_sym ''='' \<notin> set ?t"
  proof (cases t)
    case None
    then show ?thesis by (simp add: annotation_tokens_def)
  next
    case (Some ty)
    have ty: "compound_type_valid tab ty" using types unfolding Some by simp
    have separators: "ty_sym '';'' \<noteq> ty_sym '':''" "ty_sym ''='' \<noteq> ty_sym '':''"
      by (simp_all add: ty_sym_def)
    have no_semi: "ty_sym '';'' \<notin> set (compound_type_tokens ty)"
      and no_assign: "ty_sym ''='' \<notin> set (compound_type_tokens ty)"
      by (rule compound_type_no_top_level_separator[OF ty]; simp)+
    show ?thesis using no_semi no_assign separators
      by (simp only: Some annotation_tokens_def option.case set_simps; blast)
  qed
  have v_atoms: "ty_sym '';'' \<notin> set ?v" using clean by (simp add: ty_sym_def)
  have no_semi: "ty_sym '';'' \<notin> set ?binding"
    using binder_markers(1)[OF good] t_atoms[THEN conjunct1] v_atoms by simp
  have stmt: "split_plain (ty_sym '';'') (?binding @ ty_sym '';'' # tail) = (?binding,ty_sym '';'' # tail)"
    by (rule split_plain_before_separator[OF _ no_semi]; simp add: ty_sym_def)
  have lhs_no_eq: "ty_sym ''='' \<notin> set (?p @ ?t)"
    using t_atoms[THEN conjunct2] by (simp add: binder_markers(2)[OF good])
  have assignment: "split_plain (ty_sym ''='') ?binding = (?p @ ?t,?v)"
    using split_plain_before_separator[OF ty_sym_def[THEN fun_cong] lhs_no_eq]
    by (simp only: append_assoc)
  have colon: "split_plain (ty_sym '':'') (?p @ ?t) = (?p,?t)"
  proof (cases t)
    case None
    have "split_plain (ty_sym '':'') ?p = (?p,[])"
      by (rule split_plain_absent[OF _ binder_markers(3)[OF good]]; simp add: ty_sym_def)
    then show ?thesis unfolding None annotation_tokens_def option.case
      by (simp only: append_Nil2)
  next
    case (Some ty)
    have "split_plain (ty_sym '':'') (?p @ ty_sym '':'' # compound_type_tokens ty) =
      (?p,ty_sym '':'' # compound_type_tokens ty)"
      by (rule split_plain_before_separator[OF _ binder_markers(3)[OF good]]; simp add: ty_sym_def)
    then show ?thesis unfolding Some annotation_tokens_def option.case .
  qed
  obtain f where fuel: "ty_fuel ?input = Suc f"
    by (cases "ty_fuel ?input"; simp add: ty_fuel_def)
  have pat: "read_pattern (ty_fuel ?input) tab ?p = Some (binder_pattern p)"
  proof -
    have enough: "2 * weight ?p + 1 \<le> ty_fuel ?input"
      unfolding ty_fuel_def[folded weight_def] by (simp add: weight_append; arith)
    show ?thesis unfolding fuel by (rule read_binder[OF good enough[unfolded fuel]])
  qed
  have ty: "(if ?t = [] then Some None
      else map_option Some (whole (read_type (ty_fuel ?input) tab) (tl ?t))) = Some (map_option compound_type_ast t)"
  proof (cases t)
    case None
    then show ?thesis by (simp add: annotation_tokens_def)
  next
    case (Some e)
    then have good: "compound_type_valid tab e" using types by simp
    have budget: "2 * weight (compound_type_tokens e) \<le> ty_fuel ?input"
      unfolding Some ty_fuel_def[folded weight_def] by (simp add: annotation_tokens_def; arith)
    have read: "whole (read_type (ty_fuel ?input) tab) (compound_type_tokens e) =
        Some (compound_type_ast e)"
      unfolding whole_def using read_compound_type_at_boundary[OF good budget, of "[]"] by simp
    show ?thesis using read[unfolded Some annotation_tokens_def option.case]
      unfolding Some annotation_tokens_def option.case
      by (simp only: list.distinct if_False list.sel option.map)
  qed
  have value_read: "(if ?v = [] then Some None else map_option Some (whole (read_expr k tab True 0) (tl ?v))) =
        Some (Some e)" by (simp add: whole_def rhs)
  show ?thesis unfolding initialized_let_tokens_def let_form_tokens_def initializer_tokens_def option.case
    using read_let_statement[OF stmt assignment colon pat ty value_read rest]
    by (simp only: append_Cons append_assoc append_Nil2)
qed


definition printed_let_text where
  "printed_let_text p t f = let_form_text p t None @ '' = '' @ printed_block_content f"

definition printed_let_steps where
  "printed_let_steps p t f = let_form_steps p t None + printed_block_steps f + 3"

lemma prepend_printed_let:
  assumes head: "let_form_valid tab p t None" and expr: "printed_block_valid tab value"
    and ast: "printed_block_ast value = Body [] (Some e)"
    and clean: "ty_sym '';'' \<notin> set (printed_block_tokens value)" and body: "printed_block_valid tab more"
  shows "printed_block_valid tab (prepend_statement_fragment
    (SLet (binder_pattern p) (map_option compound_type_ast t) (Some e))
    (printed_let_text p t value) (initialized_let_tokens p t (printed_block_tokens value))
    (printed_let_steps p t value) more)"
proof -
  let ?ts = "printed_block_tokens value"
  let ?expr = "printed_block_content value"
  let ?mid = "let_form_text p t None"
  let ?head = "printed_let_text p t value"
  let ?tokens = "initialized_let_tokens p t ?ts"
  let ?s = "SLet (binder_pattern p) (map_option compound_type_ast t) (Some e)"
  have expr_text: "expression_text tab 0 e = ?expr"
  proof -
    have "braces (expression_text tab 0 e) = braces ?expr" using print_printed_block[OF expr] unfolding ast by simp
    then show ?thesis by (rule braces_injective)
  qed
  have head_text: "pattern_text_in tab True (binder_pattern p) @
     optional_text '': '' (type_text tab) (map_option compound_type_ast t) = let_binding_text p t"
    using print_let_form[OF head] by (simp add: let_form_ast_def let_form_text_def)
  have written: "statement_text tab ?s = ?head @ '';''"
    unfolding statement_text.simps printed_let_text_def let_form_text_def expr_text
    by (simp only: option.map option.case append_Nil2 append_assoc[symmetric] head_text expr_text)
  have start: "?head \<noteq> []" "\<not> lx_space (hd ?head)"
    by (simp_all add: printed_let_text_def let_form_text_def lx_space_def)
  have head_steps: "let_form_steps p t None \<le> length ?mid"
    by (rule let_form_fuel[OF head])
  have budget: "printed_let_steps p t value \<le> length ?head"
    using head_steps printed_block_fuel[OF expr]
    by (simp add: printed_let_steps_def printed_let_text_def)
  have not_empty: "?expr \<noteq> []" using printed_block_empty[OF expr] unfolding ast by simp
  have right: "\<exists>c cs. ?expr = c # cs \<and> \<not> lx_space c"
    using expr not_empty unfolding printed_block_valid_def by (cases ?expr; auto)
  have scans: "scans_as (printed_let_steps p t value) ?head ?tokens"
    unfolding printed_let_steps_def printed_let_text_def initialized_let_tokens_def
    using scans_as_operator[OF scan_let_form[OF head], where b="AssignmentInfix None" and
      r="printed_block_steps value" and y="?expr" and ys="?ts"]
      expr right by (simp add: printed_block_valid_def)
  have replay: "read_rust_block (Suc n) tab (?tokens @ ty_sym '';'' # after) = Some (Body (?s # ss) tail)"
    if fuel: "4 * weight ?tokens + 2 \<le> n" and rest: "read_rust_block n tab after = Some (Body ss tail)"
    for n after ss tail
  proof -
    have enough: "4 * weight ?ts + 4 \<le> n"
      using fuel unfolding initialized_let_tokens_def by (simp add: ty_sym_def; arith)
    have no_semi: "\<not> ty_starts (ty_sym '';'') ?ts"
      using clean by (cases ?ts; auto simp: ty_sym_def elim!: ty_same_atom.elims)
    have read: "read_expr n tab True 0 ?ts = Some (e,[])"
      by (rule read_printed_expression_body[OF expr ast no_semi enough])
    show ?thesis by (rule read_initialized_let[OF head clean read rest])
  qed
  show ?thesis by (rule prepend_statement_fragment_valid[OF written start budget scans replay body])
qed

end

end
