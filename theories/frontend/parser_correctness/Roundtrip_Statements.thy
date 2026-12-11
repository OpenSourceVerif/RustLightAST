theory Roundtrip_Statements
  imports Roundtrip_Binary_Expressions Roundtrip_Parameters
begin

context begin

lemma split_plain_before_separator:
  assumes atom: "sep = Atom k text" and absent: "sep \<notin> set head"
  shows "split_plain sep (head @ sep # tail) = (head, sep # tail)"
  using absent
proof (induction head)
  case Nil
  show ?case using atom by simp
next
  case (Cons a head)
  have different: "\<not> ty_same_atom sep a"
    using Cons.prems by (cases a; auto simp: atom)
  show ?case using Cons.IH Cons.prems by (simp add: different)
qed

lemma read_return_statement:
  assumes split: "split_plain (ty_sym '';'') (value @ ty_sym '';'' # rest) =
       (value, ty_sym '';'' # rest)"
    and parsed: "(if value = [] then Some None
      else map_option Some (whole (read_expr k tab True 0) value)) = Some e"
    and remaining: "read_rust_block k tab rest = Some (Body statements tail)"
  shows "read_rust_block (Suc k) tab (token_name ''return'' # value @ ty_sym '';'' # rest) =
       Some (Body (SReturn e # statements) tail)"
  by (subst read_rust_block.simps(2); simp add: split[unfolded ty_sym_def] parsed remaining token_name_def ty_sym_def
      del: read_rust_block.simps split_plain.simps)

lemma read_loop_transfer_statement:
  assumes remaining: "read_rust_block k tab rest = Some (Body statements tail)"
  shows "read_rust_block (Suc k) tab (token_name ''break'' # ty_sym '';'' # rest) =
       Some (Body (SBreak # statements) tail)"
    and "read_rust_block (Suc k) tab (token_name ''continue'' # ty_sym '';'' # rest) =
       Some (Body (SContinue # statements) tail)"
  by (subst read_rust_block.simps(2); simp add: remaining token_name_def ty_sym_def after_token_def
      del: read_rust_block.simps)+

lemma read_let_statement:
  assumes statement: "split_plain (ty_sym '';'') (binding @ ty_sym '';'' # rest) =
       (binding,ty_sym '';'' # rest)"
    and split_value: "split_plain (ty_sym ''='') binding = (lhs,rhs)"
    and split_type: "split_plain (ty_sym '':'') lhs = (pattern,annotation)"
    and pattern: "read_pattern (ty_fuel (token_name ''let'' # binding @ ty_sym '';'' # rest)) tab pattern = Some p"
    and annotation: "(if annotation = [] then Some None
      else map_option Some (whole (read_type (ty_fuel (token_name ''let'' # binding @ ty_sym '';'' # rest)) tab)
        (tl annotation))) = Some t"
    and value_read: "(if rhs = [] then Some None
      else map_option Some (whole (read_expr k tab True 0) (tl rhs))) = Some e"
    and remaining: "read_rust_block k tab rest = Some (Body statements tail)"
  shows "read_rust_block (Suc k) tab (token_name ''let'' # binding @ ty_sym '';'' # rest) =
       Some (Body (SLet p t e # statements) tail)"
proof -
  have not_empty: "token_name ''let'' \<noteq> ty_sym '';''" by (simp add: token_name_def ty_sym_def)
  have after_semi: "after_token (ty_sym '';'') (ty_sym '';'' # rest) = Some rest"
    by (simp add: ty_sym_def after_token_def)
  show ?thesis
    by (subst read_rust_block.simps(2); simp only: Let_def list.case not_empty if_False refl if_True
        statement split_value split_type after_semi pattern annotation value_read remaining prod.case
        Option.bind.simps blk.case option.map)
qed

private lemma statement_operator_not_semi [simp]:
  "fst (write_operator op) \<noteq> '';''" "'';'' \<noteq> fst (write_operator op)"
  by (cases op; simp)+

private lemma unary_text_not_semicolon [simp]:
  "unary_text op \<noteq> '';''" "'';'' \<noteq> unary_text op"
  by (cases op; simp)+

private lemma no_semicolon_in_expression_path [simp]:
  "Atom PunctTok '';'' \<notin> set (expression_path_tokens p)"
  using expression_path_other_punctuation[of "'';''" p] by (simp add: ty_sym_def)

private lemma infix_has_no_semicolon [simp]:
  "infix_spelling op \<noteq> '';''"
proof (cases op)
  case (OrdinaryInfix b)
  show ?thesis unfolding OrdinaryInfix by (cases b; simp)
next
  case (AssignmentInfix opt)
  show ?thesis
  proof (cases opt)
    case None
    show ?thesis unfolding AssignmentInfix None by simp
  next
    case (Some b)
    show ?thesis unfolding AssignmentInfix Some by (cases b; simp)
  qed
qed

private lemma semicolon_not_infix [simp]:
  "'';'' \<noteq> infix_spelling op"
  using infix_has_no_semicolon[of op] by (simp add: eq_commute)

private lemma expression_no_semicolons:
  "ty_sym '';'' \<notin> set (binary_tokens p t)"
  by (induction t arbitrary: p; auto simp: Let_def panic_value_tokens_def token_name_def ty_sym_def borrow_mode_tokens_def split: if_splits)

definition annotation_tokens where
  "annotation_tokens t = case_option [] (\<lambda>ty. ty_sym '':'' # compound_type_tokens ty) t"

definition initializer_tokens where
  "initializer_tokens init_expr = case_option [] (\<lambda>e. ty_sym ''='' # binary_tokens 0 e) init_expr"

definition let_form_tokens where
  "let_form_tokens p t init_expr = token_name ''let'' #
     parameter_head_tokens p @ annotation_tokens t @ initializer_tokens init_expr"

definition let_form_valid where
  "let_form_valid tab p t init_expr =
    (parameter_head_valid tab p \<and> case_option True (compound_type_valid tab) t
      \<and> case_option True (binary_tree_valid tab) init_expr)"

definition let_form_ast where
  "let_form_ast p t init_expr = SLet (parameter_pattern p) (map_option compound_type_ast t) (map_option binary_ast init_expr)"

private lemma split_plain_absent:
  assumes atom: "sep = Atom k text" and absent: "sep \<notin> set head"
  shows "split_plain sep head = (head,[])"
  using absent
proof (induction head)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have d: "\<not> ty_same_atom sep x"
    using Cons.prems by (cases x; auto simp: atom)
  show ?case using Cons.IH Cons.prems by (simp add: d)
qed

private lemma pattern_head_no_sep:
  "ty_sym s \<notin> set (parameter_head_tokens h)"
proof (cases h)
  case Anonymous
  then show ?thesis by (simp add: ty_sym_def)
next
  case (Named m s i)
  then show ?thesis by (cases m; simp add: ty_sym_def)
qed

lemma read_let_form:
  assumes valid: "let_form_valid tab p t v"
      and budget: "4 * weight (let_form_tokens p t v) + 2 \<le> k"
      and rest: "read_rust_block k tab tail = Some (Body ss r)"
  shows "read_rust_block (Suc k) tab (let_form_tokens p t v @ ty_sym '';'' # tail) =
        Some (Body (let_form_ast p t v # ss) r)"
proof -
  let ?p = "parameter_head_tokens p"
  let ?t = "annotation_tokens t"
  let ?v = "initializer_tokens v"
  let ?binding = "?p @ ?t @ ?v"
  let ?input = "token_name ''let'' # ?binding @ ty_sym '';'' # tail"
  have good: "parameter_head_valid tab p" and types: "case_option True (compound_type_valid tab) t"
    and expr: "case_option True (binary_tree_valid tab) v"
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
  have v_atoms: "ty_sym '';'' \<notin> set ?v"
  proof (cases v)
    case None
    then show ?thesis by (simp add: initializer_tokens_def)
  next
    case (Some e)
    have "ty_sym '';'' \<noteq> ty_sym ''=''" by (simp add: ty_sym_def)
    then show ?thesis using expression_no_semicolons[of 0 e]
      by (simp only: Some initializer_tokens_def option.case set_simps; blast)
  qed
  have no_semi: "ty_sym '';'' \<notin> set ?binding"
    using pattern_head_no_sep t_atoms[THEN conjunct1] v_atoms by simp
  have stmt: "split_plain (ty_sym '';'') (?binding @ ty_sym '';'' # tail) = (?binding,ty_sym '';'' # tail)"
    by (rule split_plain_before_separator[OF _ no_semi]; simp add: ty_sym_def)
  have lhs_no_eq: "ty_sym ''='' \<notin> set (?p @ ?t)"
    using t_atoms[THEN conjunct2] by (simp add: pattern_head_no_sep)
  have assignment: "split_plain (ty_sym ''='') ?binding = (?p @ ?t,?v)"
  proof (cases v)
    case None
    then show ?thesis using split_plain_absent[OF ty_sym_def[THEN fun_cong] lhs_no_eq]
      by (simp only: initializer_tokens_def option.case append_Nil2)
  next
    case (Some e)
    then show ?thesis using split_plain_before_separator[OF ty_sym_def[THEN fun_cong] lhs_no_eq]
      by (simp only: initializer_tokens_def option.case append_assoc)
  qed
  have colon: "split_plain (ty_sym '':'') (?p @ ?t) = (?p,?t)"
  proof (cases t)
    case None
    have "split_plain (ty_sym '':'') ?p = (?p,[])"
      by (rule split_plain_absent[OF _ pattern_head_no_sep]; simp add: ty_sym_def)
    then show ?thesis unfolding None annotation_tokens_def option.case
      by (simp only: append_Nil2)
  next
    case (Some ty)
    have "split_plain (ty_sym '':'') (?p @ ty_sym '':'' # compound_type_tokens ty) =
      (?p,ty_sym '':'' # compound_type_tokens ty)"
      by (rule split_plain_before_separator[OF _ pattern_head_no_sep]; simp add: ty_sym_def)
    then show ?thesis unfolding Some annotation_tokens_def option.case .
  qed
  obtain f where fuel: "ty_fuel ?input = Suc f"
    by (cases "ty_fuel ?input"; simp add: ty_fuel_def)
  have pat: "read_pattern (ty_fuel ?input) tab ?p = Some (parameter_pattern p)"
    unfolding fuel by (rule read_parameter_head[OF good])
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
        Some (map_option binary_ast v)"
  proof (cases v)
    case None
    then show ?thesis by (simp add: initializer_tokens_def)
  next
    case (Some e)
    then have valid: "binary_tree_valid tab e" using expr by simp
    have n: "4 * weight (binary_tokens 0 e) + 2 \<le> k"
      using budget by (simp add: Some let_form_tokens_def initializer_tokens_def token_name_def ty_sym_def add.assoc; arith)
    have parsed: "read_expr k tab True 0 (binary_tokens 0 e @ []) = Some (binary_ast e, [])"
      by (rule read_binary_tokens[OF valid n]; simp)
    show ?thesis using parsed
      by (simp add: Some initializer_tokens_def whole_def)
  qed
  show ?thesis unfolding let_form_tokens_def let_form_ast_def
    using read_let_statement[OF stmt assignment colon pat ty value_read rest]
    by (simp only: append_Cons append_assoc)
qed

definition let_binding_text where
  "let_binding_text p t = case_option (parameter_head_text p) (\<lambda>ty. parameter_text (p,ty)) t"

definition let_binding_steps where
  "let_binding_steps p t = case_option (parameter_head_steps p) (\<lambda>ty. parameter_steps (p,ty)) t"

definition let_form_text where
  "let_form_text p t init_expr =
    ''let '' @ let_binding_text p t @ case_option [] (\<lambda>e. '' = '' @ binary_text 0 e) init_expr"

definition let_form_steps where
  "let_form_steps p t init_expr = 2 + let_binding_steps p t +
    case_option 0 (\<lambda>e. 3 + binary_steps 0 e) init_expr"

private lemma parameter_head_start:
  assumes valid: "parameter_head_valid tab p"
  shows "\<exists>c cs. parameter_head_text p = c # cs \<and> \<not> lx_space c"
proof (cases p)
  case Anonymous
  then show ?thesis by (simp add: lx_space_def)
next
  case (Named m n i)
  have name: "printed_identifier n" using valid unfolding Named by simp
  have starts: "\<exists>c cs. n = c # cs \<and> \<not> lx_space c"
    using name by (cases n; auto simp: printed_identifier_def simple_identifier_def lx_space_def lx_name_start_def)
  show ?thesis
  proof (cases m)
    case Shared
    show ?thesis unfolding Named Shared by (simp only: parameter_head_text.simps mut_text.simps append_Nil starts)
  next
    case Mut
    then show ?thesis unfolding Named by (simp add: lx_space_def)
  qed
qed

private lemma let_binding_start:
  assumes "let_form_valid tab p t init_expr"
  shows "\<exists>c cs. let_binding_text p t = c # cs \<and> \<not> lx_space c"
proof (cases t)
  case None
  have "parameter_head_valid tab p" using assms by (simp add: let_form_valid_def)
  then show ?thesis unfolding None let_binding_text_def option.case by (rule parameter_head_start)
next
  case (Some ty)
  have "parameter_valid tab (p, ty)"
    using assms unfolding Some by (simp add: let_form_valid_def parameter_valid_def)
  then show ?thesis unfolding Some let_binding_text_def option.case by (rule parameter_nonspace)
qed

private lemma scan_binding:
  assumes valid: "let_form_valid tab p t v" and ending: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  shows "lx_scan (let_binding_steps p t + n) (let_binding_text p t @ c # rest) a st =
    lx_scan n (c # rest) (rev (parameter_head_tokens p @ annotation_tokens t) @ a) st"
proof (cases t)
  case None
  have good: "parameter_head_valid tab p" using valid by (simp add: let_form_valid_def)
  have boundary: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or>
    c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']''" using ending by blast
  show ?thesis using scan_parameter_head[OF good boundary, of n rest a st]
    by (simp only: None let_binding_steps_def let_binding_text_def annotation_tokens_def option.case append_Nil2)
next
  case (Some ty)
  have good: "parameter_valid tab (p,ty)"
    using valid unfolding Some by (simp add: let_form_valid_def parameter_valid_def)
  have boundary: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '','' \<or> c = CHR '';'' \<or> c = CHR '']''" using ending by blast
  show ?thesis using scan_parameter[OF good boundary, of n rest a st]
    by (simp only: Some let_binding_steps_def let_binding_text_def annotation_tokens_def
        parameter_tokens_def prod.case option.case)
qed

private lemma scan_let_keyword:
  assumes "let_form_valid tab p t v"
  shows "lx_scan (Suc (Suc n)) (''let '' @ let_binding_text p t @ rest) a st =
       lx_scan n (let_binding_text p t @ rest) (token_name ''let'' # a) st"
proof -
  have word: "printed_identifier ''let''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have space: "CHR '' '' = CHR ''('' \<or> CHR '' '' = CHR '' '' \<or> CHR '' '' = CHR '')'' \<or>
    CHR '' '' = CHR '';'' \<or> CHR '' '' = CHR '','' \<or> CHR '' '' = CHR '':''" by simp
  obtain c cs where body: "let_binding_text p t = c # cs" and c: "\<not> lx_space c"
    using let_binding_start[OF assms] by blast
  have gap: "lx_scan (Suc n) (CHR '' '' # let_binding_text p t @ rest) (token_name ''let'' # a) st =
        lx_scan n (let_binding_text p t @ rest) (token_name ''let'' # a) st"
    unfolding body by (simp only: append_Cons scan_space[OF c])
  have head: "lx_scan (Suc (Suc n)) (''let '' @ let_binding_text p t @ rest) a st =
    lx_scan (Suc n) (CHR '' '' # let_binding_text p t @ rest) (token_name ''let'' # a) st"
    using scan_printed_identifier[OF word space, of "Suc n" "let_binding_text p t @ rest" a st]
    by (simp only: append_Cons append_Nil token_name_def append_assoc)
  show ?thesis by (rule trans[OF head gap])
qed

lemma scan_assignment_separator:
  assumes "\<not> lx_space c"
  shows "lx_scan (Suc (Suc (Suc n))) ('' = '' @ c # rest) a st =
      lx_scan n (c # rest) (ty_sym ''='' # a) st"
proof -
  have eq: "lx_scan (Suc k) (CHR ''='' # CHR '' '' # s) acc stk =
      lx_scan k (CHR '' '' # s) (ty_sym ''='' # acc) stk" for k s acc stk
    by (subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def
        lx_punctuation_def lx_delim_def ty_sym_def spelling_view_def Let_def del: lx_scan.simps)
  have e: "\<not> lx_space (CHR ''='')" by (simp add: lx_space_def)
  show ?thesis by (simp only: append_Cons append_Nil scan_space[OF e] eq scan_space[OF assms])
qed

lemma scan_let_form:
  assumes valid: "let_form_valid tab p t init_expr"
  shows "scans_as (let_form_steps p t init_expr) (let_form_text p t init_expr) (let_form_tokens p t init_expr)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n :: nat and c s a st
  assume ending: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  let ?text = "let_binding_text p t"
  let ?n = "let_binding_steps p t"
  let ?field = "parameter_head_tokens p @ annotation_tokens t"
  let ?acc = "token_name ''let'' # a"
  let ?rest = "c # s"
  show "lx_scan (let_form_steps p t init_expr + n) (let_form_text p t init_expr @ ?rest) a st =
    lx_scan n ?rest (rev (let_form_tokens p t init_expr) @ a) st"
  proof (cases init_expr)
    case None
    have bound: "2 + ?n + 0 + n = Suc (Suc (?n + n))" by simp
    from trans[OF scan_let_keyword[OF valid, where n="?n+n" and rest="?rest" and a=a and st=st]
        scan_binding[OF valid ending, of n s ?acc st]]
    show ?thesis by (simp only: None let_form_steps_def let_form_text_def let_form_tokens_def initializer_tokens_def
        option.case append_Nil2 add_0 bound rev.simps append_assoc append_Cons append_Nil)
  next
    case (Some e)
    from Some valid have tree: "binary_tree_valid tab e" by (simp add: let_form_valid_def)
    let ?expr = "binary_text 0 e @ ?rest"
    let ?input = "'' = '' @ ?expr"
    let ?k = "binary_steps 0 e + n"
    let ?after = "rev ?field @ ?acc"
    have after_kw: "lx_scan (Suc (Suc (?n + Suc (Suc (Suc ?k))))) (''let '' @ ?text @ ?input) a st =
          lx_scan (?n + Suc (Suc (Suc ?k))) (?text @ ?input) ?acc st"
      by (rule scan_let_keyword[OF valid])
    have tail: "lx_scan (?n + Suc (Suc (Suc ?k))) (?text @ ?input) ?acc st =
         lx_scan (Suc (Suc (Suc ?k))) ?input ?after st"
      using scan_binding[OF valid space_ending, of "Suc (Suc (Suc ?k))" "''= '' @ ?expr" ?acc st]
      by (simp only: append_Cons append_assoc)
    obtain x xs where begin_expr: "?expr = x # xs" and ns: "\<not> lx_space x"
      using binary_start[OF tree, of 0] by auto
    have eq: "lx_scan (Suc (Suc (Suc ?k))) ?input ?after st =
          lx_scan ?k ?expr (ty_sym ''='' # ?after) st"
      unfolding begin_expr by (rule scan_assignment_separator[OF ns])
    have read: "lx_scan ?k ?expr (ty_sym ''='' # ?after) st =
        lx_scan n ?rest (rev (binary_tokens 0 e) @ ty_sym ''='' # ?after) st"
      by (rule scans[OF binary_lexes[OF tree] ending])
    have fuel: "2 + ?n + (3 + binary_steps 0 e) + n = Suc (Suc (?n + Suc (Suc (Suc ?k))))"
      by (simp add: add.assoc)
    show ?thesis using trans[OF after_kw trans[OF tail trans[OF eq read]]]
      by (simp only: Some let_form_steps_def let_form_text_def let_form_tokens_def initializer_tokens_def
          option.case fuel rev.simps append_assoc append_Cons append_Nil rev_append)
  qed
qed

private lemma binding_size:
  assumes "let_form_valid tab p t init_expr"
  shows "let_binding_steps p t \<le> length (let_binding_text p t)"
proof (cases t)
  case None
  have valid: "parameter_head_valid tab p" using assms by (simp add: let_form_valid_def)
  have len: "1 \<le> length (parameter_head_text p)"
    using parameter_head_start[OF valid] by auto
  show ?thesis
  proof (cases p)
    case Anonymous
    then show ?thesis using None by (simp add: let_binding_steps_def let_binding_text_def)
  next
    case (Named m name i)
    show ?thesis using len[unfolded Named] None unfolding Named
      by (cases m; simp_all add: let_binding_steps_def let_binding_text_def)
  qed
next
  case (Some ty)
  have "list_all (parameter_valid tab) [(p,ty)]"
    using assms unfolding Some by (simp add: let_form_valid_def parameter_valid_def)
  from parameter_list_steps_bound[OF this] show ?thesis
    by (simp add: Some let_binding_steps_def let_binding_text_def comma_join_def)
qed

lemma let_form_fuel:
  assumes "let_form_valid tab p t init_expr"
  shows "let_form_steps p t init_expr \<le> length (let_form_text p t init_expr)"
proof (cases init_expr)
  case None
  show ?thesis using binding_size[OF assms]
    unfolding None let_form_steps_def let_form_text_def option.case by simp
next
  case (Some e)
  have valid: "binary_tree_valid tab e" using assms by (simp add: Some let_form_valid_def)
  show ?thesis using binding_size[OF assms] binary_fuel[OF valid, of 0]
    unfolding Some let_form_steps_def let_form_text_def option.case
    by (simp only: length_append list.size; arith)
qed

private lemma print_binding_head:
  assumes "parameter_head_valid tab p"
  shows "pattern_text_in tab True (parameter_pattern p) = parameter_head_text p"
proof (cases p)
  case Anonymous
  then show ?thesis by simp
next
  case (Named m name i)
  then have lookup: "symbol tab name = Some i" using assms by simp
  show ?thesis unfolding Named by (cases m; simp add: printed_name[OF lookup])
qed

lemma print_let_form:
  assumes valid: "let_form_valid tab p t init_expr"
  shows "statement_text tab (let_form_ast p t init_expr) = let_form_text p t init_expr @ '';''"
proof -
  have head: "parameter_head_valid tab p" and type_ok: "case_option True (compound_type_valid tab) t"
    and expr: "case_option True (binary_tree_valid tab) init_expr"
    using valid unfolding let_form_valid_def by simp_all
  have binding: "pattern_text_in tab True (parameter_pattern p) @ optional_text '': '' (type_text tab) (map_option compound_type_ast t) =
       let_binding_text p t"
    using type_ok print_binding_head[OF head]
    by (cases t; simp add: let_binding_text_def parameter_text_def optional_text_def print_compound_type)
  have init: "case_option [] (append '' = '') (map_option (expression_text tab 0) (map_option binary_ast init_expr)) =
       case_option [] (\<lambda>e. '' = '' @ binary_text 0 e) init_expr"
    using expr by (cases init_expr; simp add: print_binary)
  show ?thesis unfolding let_form_ast_def statement_text.simps let_form_text_def
    by (simp only: init binding[symmetric] append_assoc)
qed

datatype block_statement = ExprStatement binary_tree
  | ReturnStatement "binary_tree option" | BreakStatement | ContinueStatement
  | LetStatement parameter_head "compound_type_form option" "binary_tree option"

fun statement_ast where
  "statement_ast (ExprStatement e) = SExpr (binary_ast e) True"
| "statement_ast (ReturnStatement e) = SReturn (map_option binary_ast e)"
| "statement_ast BreakStatement = SBreak"
| "statement_ast ContinueStatement = SContinue"
| "statement_ast (LetStatement p t e) = let_form_ast p t e"

fun statement_head_tokens where
  "statement_head_tokens (ExprStatement e) = binary_tokens 0 e"
| "statement_head_tokens (ReturnStatement e) = token_name ''return'' # case_option [] (binary_tokens 0) e"
| "statement_head_tokens BreakStatement = [token_name ''break'']"
| "statement_head_tokens ContinueStatement = [token_name ''continue'']"
| "statement_head_tokens (LetStatement p t e) = let_form_tokens p t e"

fun statement_head_text where
  "statement_head_text (ExprStatement e) = binary_text 0 e"
| "statement_head_text (ReturnStatement e) = ''return'' @ case_option [] (append '' '') (map_option (binary_text 0) e)"
| "statement_head_text BreakStatement = ''break''"
| "statement_head_text ContinueStatement = ''continue''"
| "statement_head_text (LetStatement p t e) = let_form_text p t e"

fun statement_head_steps where
  "statement_head_steps (ExprStatement e) = binary_steps 0 e"
| "statement_head_steps (ReturnStatement e) = case_option 1 (\<lambda>t. 2 + binary_steps 0 t) e"
| "statement_head_steps BreakStatement = 1"
| "statement_head_steps ContinueStatement = 1"
| "statement_head_steps (LetStatement p t e) = let_form_steps p t e"

fun statement_valid where
  "statement_valid tab (ExprStatement e) = binary_tree_valid tab e"
| "statement_valid tab (ReturnStatement e) = case_option True (binary_tree_valid tab) e"
| "statement_valid tab BreakStatement = True"
| "statement_valid tab ContinueStatement = True"
| "statement_valid tab (LetStatement p t e) = let_form_valid tab p t e"

lemma read_nonexpression_statement:
  assumes kind: "\<forall>e. s \<noteq> ExprStatement e"
    and good: "statement_valid tab s" and budget: "4 * weight (statement_head_tokens s) + 2 \<le> k"
    and remaining: "read_rust_block k tab rest = Some (Body ss tail)"
  shows "read_rust_block (Suc k) tab (statement_head_tokens s @ ty_sym '';'' # rest) =
       Some (Body (statement_ast s # ss) tail)"
proof (cases s)
  case ExprStatement
  then show ?thesis using kind by blast
next
  case (ReturnStatement ret_value)
  let ?values = "case_option [] (binary_tokens 0) ret_value"
  have none: "ty_sym '';'' \<notin> set ?values" by (cases ret_value; simp add: expression_no_semicolons)
  have split: "split_plain (ty_sym '';'') (?values @ ty_sym '';'' # rest) = (?values, ty_sym '';'' # rest)"
    by (rule split_plain_before_separator[OF ty_sym_def[THEN fun_cong] none])
  have parsed: "(if ?values = [] then Some None else
    map_option Some (whole (read_expr k tab True 0) ?values)) = Some (map_option binary_ast ret_value)"
  proof (cases ret_value)
    case None
    then show ?thesis by simp
  next
    case (Some t)
    have valid: "binary_tree_valid tab t" using good by (simp add: ReturnStatement Some)
    have k: "4 * weight (binary_tokens 0 t) + 2 \<le> k"
      using budget by (simp add: ReturnStatement Some token_name_def)
    have "read_expr k tab True 0 (binary_tokens 0 t @ []) = Some (binary_ast t, [])"
      by (rule read_binary_tokens[OF valid k]; simp)
    then show ?thesis by (simp add: Some tokens_split whole_def)
  qed
  from read_return_statement[OF split parsed remaining] show ?thesis
    by (simp only: ReturnStatement statement_head_tokens.simps statement_ast.simps append_Cons)
next
  case BreakStatement
  from read_loop_transfer_statement(1)[OF remaining] show ?thesis
    by (simp only: BreakStatement statement_head_tokens.simps statement_ast.simps append_Cons append_Nil)
next
  case ContinueStatement
  from read_loop_transfer_statement(2)[OF remaining] show ?thesis
    by (simp only: ContinueStatement statement_head_tokens.simps statement_ast.simps append_Cons append_Nil)
next
  case (LetStatement p t e)
  have valid: "let_form_valid tab p t e" and enough: "4 * weight (let_form_tokens p t e) + 2 \<le> k"
    using good budget unfolding LetStatement statement_valid.simps statement_head_tokens.simps by simp_all
  show ?thesis unfolding LetStatement statement_head_tokens.simps statement_ast.simps
    by (rule read_let_form[OF valid enough remaining])
qed

private lemma statement_word:
  assumes word: "printed_identifier word"
  shows "scans_as 1 word [token_name word]"
  unfolding scans_as_def
proof (intro allI impI)
  fix n :: nat and c s a st
  assume ending: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  have boundary: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or>
      c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']''"
    using ending by blast
  have one: "1 + n = Suc n" by simp
  show "lx_scan (1 + n) (word @ c # s) a st =
      lx_scan n (c # s) (rev [token_name word] @ a) st"
    using scan_printed_identifier_at_separator[OF word boundary, of n s a st]
    by (simp only: one token_name_def rev.simps append_Cons append_Nil)
qed

private lemma statement_word_known:
  "printed_identifier ''return''" "printed_identifier ''break''" "printed_identifier ''continue''"
  by (simp_all add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)

private lemma scans_as_return:
  assumes valid: "binary_tree_valid tab t"
  shows "scans_as (2 + binary_steps 0 t) (''return '' @ binary_text 0 t) (token_name ''return'' # binary_tokens 0 t)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n :: nat and c s a st
  assume boundary: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  let ?input = "binary_text 0 t @ c # s"
  obtain x xs where x: "?input = x # xs" and ns: "\<not> lx_space x"
    using binary_start[OF valid, of 0] by auto
  let ?k = "binary_steps 0 t + n"
  have fuel: "2 + binary_steps 0 t + n = Suc (Suc ?k)" by simp
  have layout: "(''return '' @ binary_text 0 t) @ c # s = ''return'' @ CHR '' '' # ?input" by simp
  have skip: "lx_scan (Suc ?k) (CHR '' '' # ?input) (token_name ''return'' # a) st =
      lx_scan ?k ?input (token_name ''return'' # a) st"
    unfolding x by (rule scan_space[OF ns])
  have word: "lx_scan (Suc (Suc ?k)) (''return'' @ CHR '' '' # ?input) a st =
      lx_scan (Suc ?k) (CHR '' '' # ?input) (token_name ''return'' # a) st"
    unfolding token_name_def by (rule scan_printed_identifier_at_separator[OF statement_word_known(1)]; simp)
  show "lx_scan (2 + binary_steps 0 t + n) ((''return '' @ binary_text 0 t) @ c # s) a st =
        lx_scan n (c # s) (rev (token_name ''return'' # binary_tokens 0 t) @ a) st"
    using trans[OF word trans[OF skip scans[OF binary_lexes[OF valid, of 0] boundary]]]
    by (simp only: layout fuel rev.simps append_assoc append_Cons append_Nil)
qed

lemma scan_statement_head:
  assumes "statement_valid tab s"
  shows "scans_as (statement_head_steps s) (statement_head_text s) (statement_head_tokens s)"
  using assms
proof (cases s)
  case (ExprStatement e)
  then show ?thesis using assms by (simp only: statement_head_steps.simps statement_head_text.simps
      statement_head_tokens.simps statement_valid.simps binary_lexes)
next
  case (ReturnStatement e)
  show ?thesis
  proof (cases e)
    case None
    show ?thesis using statement_word[OF statement_word_known(1)]
      by (simp only: ReturnStatement None statement_head_steps.simps statement_head_text.simps
          statement_head_tokens.simps option.map option.case append_Nil2)
  next
    case (Some t)
    with assms ReturnStatement have valid: "binary_tree_valid tab t" by simp
    have spelling: "''return'' @ '' '' = ''return ''" by simp
    show ?thesis using scans_as_return[OF valid]
      by (simp only: ReturnStatement Some statement_head_steps.simps statement_head_text.simps
          statement_head_tokens.simps option.map option.case append_assoc[symmetric] spelling)
  qed
next
  case BreakStatement
  then show ?thesis using statement_word[OF statement_word_known(2)]
    by (simp only: statement_head_steps.simps statement_head_text.simps statement_head_tokens.simps)
next
  case ContinueStatement
  then show ?thesis using statement_word[OF statement_word_known(3)]
    by (simp only: statement_head_steps.simps statement_head_text.simps statement_head_tokens.simps)
next
  case (LetStatement p t e)
  have valid: "let_form_valid tab p t e" using assms unfolding LetStatement statement_valid.simps .
  show ?thesis unfolding LetStatement statement_head_steps.simps statement_head_text.simps statement_head_tokens.simps
    by (rule scan_let_form[OF valid])
qed

lemma statement_head_start:
  assumes "statement_valid tab s"
  shows "\<exists>c cs. statement_head_text s = c # cs \<and> \<not> lx_space c"
proof (cases s)
  case (ExprStatement e)
  with assms have "binary_tree_valid tab e" by simp
  from binary_start[OF this, of 0] show ?thesis unfolding ExprStatement statement_head_text.simps .
qed (simp_all add: lx_space_def let_form_text_def)

lemma statement_head_fuel:
  assumes "statement_valid tab s"
  shows "statement_head_steps s \<le> length (statement_head_text s)"
proof (cases s)
  case (ExprStatement e)
  with assms have "binary_tree_valid tab e" by simp
  from binary_fuel[OF this, of 0] show ?thesis
    unfolding ExprStatement statement_head_steps.simps statement_head_text.simps .
next
  case (ReturnStatement e)
  show ?thesis
  proof (cases e)
    case None
    then show ?thesis unfolding ReturnStatement by simp
  next
    case (Some t)
    with assms ReturnStatement have valid: "binary_tree_valid tab t" by simp
    show ?thesis using binary_fuel[OF valid, of 0] unfolding ReturnStatement Some
      by (simp; arith)
  qed
next
  case (LetStatement p t e)
  have valid: "let_form_valid tab p t e" using assms unfolding LetStatement statement_valid.simps .
  show ?thesis unfolding LetStatement statement_head_steps.simps statement_head_text.simps
    by (rule let_form_fuel[OF valid])
qed simp_all

lemma print_statement_head:
  assumes "statement_valid tab s"
  shows "statement_text tab (statement_ast s) = statement_head_text s @ '';''"
  using assms by (cases s; simp add: print_binary print_let_form split: option.splits)

end

end
