theory Roundtrip_Functions
  imports Roundtrip_Statements Roundtrip_Parameters Roundtrip_Function_Prefix
begin

context begin

definition binary_block_ast where
  "binary_block_ast statements tail =
    Body (map statement_ast statements) (map_option binary_ast tail)"

definition binary_block_tokens where
  "binary_block_tokens statements tail =
    concat (map (\<lambda>t. statement_head_tokens t @ [ty_sym '';'']) statements)
      @ case_option [] (binary_tokens 0) tail"

lemma binary_block_tokens_simps [simp]:
  "binary_block_tokens [] None = []"
  "binary_block_tokens [] (Some t) = binary_tokens 0 t"
  "binary_block_tokens (s # ss) tail =
    statement_head_tokens s @ ty_sym '';'' # binary_block_tokens ss tail"
  by (simp_all add: binary_block_tokens_def)

definition binary_block_valid where
  "binary_block_valid tab ts tail =
    (list_all (statement_valid tab) ts \<and> case_option True (binary_tree_valid tab) tail)"

private definition ordinary_statement_head where
  "ordinary_statement_head tok =
     ((\<forall>ts. \<not> starts_block_expression (tok # ts)) \<and>
      tok \<noteq> ty_sym '';'' \<and> tok \<notin> set (map token_name [''let'', ''return'', ''break'', ''continue'', ''fn'']))"

private lemma ordinary_atom [simp]:
  "ordinary_statement_head (Atom LiteralTok s)"
  "ordinary_statement_head (Group Round ts)"
  "ordinary_statement_head (Group Square ts)"
  "ty_ident s \<Longrightarrow> ordinary_statement_head (Atom NameTok s)"
  by (simp_all add: ordinary_statement_head_def ty_sym_def token_name_def ty_ident_def)

private lemma ordinary_boolean [simp]:
  "ordinary_statement_head (boolean_tok b)"
  by (cases b; simp add: ordinary_statement_head_def ty_sym_def token_name_def)

private lemma ordinary_unary [simp]:
  "ordinary_statement_head (ty_sym (unary_text op))"
  by (cases op; simp add: ordinary_statement_head_def ty_sym_def token_name_def)

private lemma ordinary_borrow [simp]:
  "ordinary_statement_head (ty_sym ''&'')"
  by (simp add: ordinary_statement_head_def ty_sym_def token_name_def)

private lemma ordinary_absolute_path [simp]:
  "ordinary_statement_head (ty_sym ''::'')"
  by (simp add: ordinary_statement_head_def ty_sym_def token_name_def)

private lemma binary_ordinary_statement_head:
  assumes "binary_tree_valid tab t"
  shows "ordinary_statement_head (first_token p t)"
  using assms
proof (induction t arbitrary: p)
  case (UnaryValue op e)
  show ?case
  proof (cases "unary_precedence < p")
    case True
    then show ?thesis by (simp add: first_token_def Let_def)
  next
    case False
    then show ?thesis by (simp add: first_token_def Let_def)
  qed
next
  case (BorrowValue mode e)
  show ?case by (cases "unary_precedence < p"; simp add: first_token_def Let_def)
next
  case (PathValue path)
  have ready: "expression_path_valid tab path" using PathValue.prems by simp
  show ?case using expression_path_first_token[OF ready] by (auto simp: first_token_def)
next
  case (InfixValue op l r)
  have left: "binary_tree_valid tab l" using InfixValue.prems by simp
  have start: "ordinary_statement_head (first_token (left_binding op) l)"
    using InfixValue.IH(1)[OF left] .
  show ?case
  proof (cases "infix_strength op < p")
    case True
    then show ?thesis by (simp add: first_token_def)
  next
    case False
    then show ?thesis using start by (simp only: first_token_def prefix_tokens.simps if_False)
  qed
next
  case (BooleanValue b)
  show ?case by (simp only: first_token_def prefix_tokens.simps list.sel ordinary_boolean)
next
  case (PanicValue m)
  show ?case
    by (simp add: first_token_def panic_value_tokens_def ordinary_statement_head_def token_name_def ty_sym_def)

qed (simp_all add: first_token_def decl_name_def del: decimal_text.simps)

lemma binary_first_token:
  assumes "binary_tree_valid tab t"
  shows "\<not> starts_block_expression (binary_tokens p t @ rest)"
  "first_token p t \<noteq> ty_sym '';''"
  "first_token p t \<noteq> token_name ''let''"
  "first_token p t \<noteq> token_name ''return''"
  "first_token p t \<noteq> token_name ''break''"
  "first_token p t \<noteq> token_name ''continue''"
  "first_token p t \<noteq> token_name ''fn''"
  using binary_ordinary_statement_head[OF assms, of p]
  unfolding ordinary_statement_head_def binary_tokens_head
  by auto

lemma read_binary_statement_expression:
  assumes valid: "binary_tree_valid tab t" and budget: "4 * weight (binary_tokens 0 t) + 2 \<le> n"
    and stop: "operator_boundary 0 rest"
  shows "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
       (binary_tokens 0 t @ rest) = Some (binary_ast t, rest)"
proof -
  have "read_expr (Suc n) tab True 0 (binary_tokens 0 t @ rest) = Some (binary_ast t, rest)"
    by (rule read_binary_tokens[OF valid _ stop]; use budget in arith)
  then show ?thesis
    by (simp only: read_expr.simps(2) read_statement_expr_def binary_first_token(1)[OF valid] simp_thms if_False split: prod.splits)
qed

lemma read_binary_statement_block:
  assumes "binary_block_valid tab statements tail" and "4 * weight (binary_block_tokens statements tail) + 4 \<le> n"
  shows "read_rust_block n tab (binary_block_tokens statements tail) = Some (binary_block_ast statements tail)"
  using assms
proof (induction statements arbitrary: n)
  case Nil
  show ?case
  proof (cases tail)
    case None
    then show ?thesis by (cases n; simp add: binary_block_ast_def)
  next
    case (Some t)
    have valid: "binary_tree_valid tab t" using Nil.prems(1) by (simp add: Some binary_block_valid_def)
    obtain k where n: "n = Suc k" using Nil.prems by (cases n) auto
    have budget: "4 * weight (binary_tokens 0 t) + 2 \<le> k"
      using Nil.prems by (simp add: Some n)
    have read: "read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0)
         (first_token 0 t # (tl (prefix_tokens 0 t) @ spine_tokens (binary_spine 0 t))) = Some (binary_ast t,[])"
      using read_binary_statement_expression[OF valid budget, of "[]"]
      by (simp only: operator_boundary.simps True_implies_equals binary_tokens_head[of 0 t "[]", simplified append_Nil2] append_Nil2)
    show ?thesis
      unfolding n Some binary_block_tokens_simps binary_block_ast_def binary_tokens_head[of 0 t "[]", simplified append_Nil2]
      by (subst read_rust_block.simps(2); simp only: Let_def list.case binary_first_token(2-7)[OF valid]
          if_False simp_thms read Option.bind.simps prod.case if_True list.map option.map)
  qed
next
  case (Cons t ts)
  have valid: "statement_valid tab t" and tail_valid: "binary_block_valid tab ts tail"
    using Cons.prems(1) by (simp_all add: binary_block_valid_def)
  let ?rest = "binary_block_tokens ts tail"
  let ?semi = "ty_sym '';''"
  obtain k where n: "n = Suc k" using Cons.prems by (cases n) auto
  have total: "4 * (weight (statement_head_tokens t) + 1 + weight ?rest) + 4 \<le> Suc k"
    using Cons.prems by (simp add: n ty_sym_def add.assoc)
  have head_budget: "4 * weight (statement_head_tokens t) + 2 \<le> k" using total by arith
  have tail_budget: "4 * weight ?rest + 4 \<le> k" using total by arith
  have more: "read_rust_block k tab ?rest = Some (binary_block_ast ts tail)"
    by (rule Cons.IH[OF tail_valid tail_budget])
  show ?case
  proof (cases "\<exists>e. t = ExprStatement e")
    case True
    then obtain e where t: "t = ExprStatement e" by blast
    have expr: "binary_tree_valid tab e" using valid unfolding t by simp
    have budget: "4 * weight (binary_tokens 0 e) + 2 \<le> k"
      using head_budget unfolding t by simp
    have boundary: "operator_boundary 0 (?semi # ?rest)" by (simp add: ty_sym_def)
    have read: "read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0)
          (first_token 0 e # (tl (prefix_tokens 0 e) @ spine_tokens (binary_spine 0 e) @ ?semi # ?rest)) =
           Some (binary_ast e, ?semi # ?rest)"
      using read_binary_statement_expression[OF expr budget boundary]
      by (simp only: binary_tokens_head append_Cons)
    have semi: "ty_starts ?semi (?semi # ?rest)" by (simp add: ty_sym_def)
    show ?thesis unfolding n t binary_block_tokens_simps statement_head_tokens.simps binary_tokens_head[of 0 e] append_Cons
      by (subst read_rust_block.simps(2); simp only: Let_def list.case binary_first_token(2-7)[OF expr]
          if_False simp_thms read Option.bind.simps prod.case semi if_True list.sel more binary_block_ast_def
          statement_ast.simps blk.case option.map list.map list.distinct)
  next
    case False
    then have kind: "\<forall>e. t \<noteq> ExprStatement e" by blast
    have rest: "read_rust_block k tab ?rest = Some (Body (map statement_ast ts) (map_option binary_ast tail))"
      using more by (simp only: binary_block_ast_def)
    show ?thesis using read_nonexpression_statement[OF kind valid head_budget rest]
      by (simp only: n binary_block_tokens_simps binary_block_ast_def list.map)
  qed
qed


fun binary_block_content where
  "binary_block_content [] tail = case_option [] (binary_text 0) tail"
| "binary_block_content (t # ts) tail =
    (let more = binary_block_content ts tail in
      statement_head_text t @ '';'' @ (if more = [] then [] else CHR '' '' # more))"

fun binary_block_steps where
  "binary_block_steps [] tail = case_option 0 (binary_steps 0) tail"
| "binary_block_steps (t # ts) tail =
    statement_head_steps t + 1 + binary_block_steps ts tail + (if binary_block_content ts tail = [] then 0 else 1)"

lemma scan_semicolon:
  "lx_scan (Suc n) (CHR '';'' # s) a st = lx_scan n s (ty_sym '';'' # a) st"
  by (cases s; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def ty_sym_def spelling_view_def Let_def del: lx_scan.simps)

lemma scans_as_statement:
  assumes body: "scans_as k body bs" and tail: "scans_as m tail ts"
    and tail_start: "tail = [] \<or> (\<exists>c cs. tail = c # cs \<and> \<not> lx_space c)"
  shows "scans_as (k + 1 + m + (if tail = [] then 0 else 1))
    (body @ '';'' @ (if tail = [] then [] else CHR '' '' # tail)) (bs @ ty_sym '';'' # ts)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n c s a st
  assume ending: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  let ?gap = "if tail = [] then [] else '' ''"
  let ?k = "m + (if tail = [] then 0 else 1)"
  let ?input = "?gap @ tail @ c # s"
  have amount: "k + 1 + m + (if tail = [] then 0 else 1) + n = k + Suc (?k + n)" by simp
  have first: "lx_scan (k + Suc (?k + n)) (body @ CHR '';'' # ?input) a st =
        lx_scan (Suc (?k + n)) (CHR '';'' # ?input) (rev bs @ a) st"
    using scans[OF body, where c="CHR '';''" and n="Suc (?k + n)" and s="?input" and a=a and st=st]
    by (simp only: simp_thms)
  have skip: "lx_scan (?k + n) ?input (ty_sym '';'' # rev bs @ a) st =
      lx_scan (m + n) (tail @ c # s) (ty_sym '';'' # rev bs @ a) st"
  proof (cases "tail = []")
    case True
    then show ?thesis by (simp del: lx_scan.simps)
  next
    case False
    then obtain x xs where t: "tail = x # xs" and x: "\<not> lx_space x" using tail_start by blast
    show ?thesis using False scan_space[OF x, of "m + n" "xs @ c # s" "ty_sym '';'' # rev bs @ a" st]
      by (simp add: t add.assoc del: lx_scan.simps)
  qed
  have rest: "lx_scan (m + n) (tail @ c # s) (ty_sym '';'' # rev bs @ a) st =
      lx_scan n (c # s) (rev ts @ ty_sym '';'' # rev bs @ a) st"
    by (rule scans[OF tail ending])
  show "lx_scan (k + 1 + m + (if tail = [] then 0 else 1) + n)
        ((body @ '';'' @ (if tail = [] then [] else CHR '' '' # tail)) @ c # s) a st =
      lx_scan n (c # s) (rev (bs @ ty_sym '';'' # ts) @ a) st"
    unfolding amount using trans[OF first trans[OF scan_semicolon trans[OF skip rest]]]
    by (cases "tail = []"; simp only: append_assoc append_Cons append_Nil
        if_True if_False rev_append rev.simps simp_thms)
qed

lemma binary_block_start:
  assumes valid: "binary_block_valid tab ss tail"
  shows "binary_block_content ss tail = [] \<or>
    (\<exists>c cs. binary_block_content ss tail = c # cs \<and> \<not> lx_space c)"
proof (cases ss)
  case Nil
  show ?thesis
  proof (cases tail)
    case None
    then show ?thesis using Nil by simp
  next
    case (Some t)
    have "binary_tree_valid tab t" using valid by (simp add: Nil Some binary_block_valid_def)
    from binary_start[OF this, of 0] show ?thesis using Nil Some by simp
  qed
next
  case (Cons t ts)
  have "statement_valid tab t" using valid by (simp add: Cons binary_block_valid_def)
  from statement_head_start[OF this] obtain c cs where "statement_head_text t = c # cs" "\<not> lx_space c" by blast
  then show ?thesis unfolding Cons by (simp add: Let_def)
qed

lemma scan_binary_block:
  assumes valid: "binary_block_valid tab ss tail"
  shows "scans_as (binary_block_steps ss tail) (binary_block_content ss tail) (binary_block_tokens ss tail)"
  using valid
proof (induction ss)
  case Nil
  then show ?case by (cases tail; simp add: scans_as_empty binary_block_valid_def binary_lexes)
next
  case (Cons t ss)
  have first: "statement_valid tab t" and rest: "binary_block_valid tab ss tail"
    using Cons.prems by (simp_all add: binary_block_valid_def)
  show ?case
    using scans_as_statement[OF scan_statement_head[OF first] Cons.IH[OF rest] binary_block_start[OF rest]]
    by (simp add: Let_def)
qed

lemma block_fuel:
  assumes valid: "binary_block_valid tab ss tail"
  shows "binary_block_steps ss tail \<le> length (binary_block_content ss tail)"
  using valid
proof (induction ss)
  case Nil
  then show ?case by (cases tail; simp add: binary_fuel binary_block_valid_def)
next
  case (Cons t ss)
  have first: "statement_valid tab t" and rest: "binary_block_valid tab ss tail"
    using Cons.prems by (simp_all add: binary_block_valid_def)
  have lhs: "statement_head_steps t \<le> length (statement_head_text t)" by (rule statement_head_fuel[OF first])
  have rhs: "binary_block_steps ss tail \<le> length (binary_block_content ss tail)" by (rule Cons.IH[OF rest])
  show ?case using lhs rhs
    by (cases "binary_block_content ss tail = []"; simp add: Let_def; arith)
qed

lemma empty_block_contents:
  assumes valid: "binary_block_valid tab ss tail"
  shows "binary_block_content ss tail = [] \<longleftrightarrow> ss = [] \<and> tail = None"
proof -
  have "binary_tree_valid tab t \<Longrightarrow> binary_text 0 t \<noteq> []" for t
    using binary_start[of tab t 0] by auto
  then show ?thesis using valid by (cases ss; cases tail; simp add: Let_def binary_block_valid_def)
qed

lemma block_content_print:
  assumes valid: "binary_block_valid tab ss tail"
  shows "block_text tab (binary_block_ast ss tail) = braces (binary_block_content ss tail)"
proof -
  have joined: "text_join '' '' (map (\<lambda>t. statement_head_text t @ '';'') ss @ case_option [] (\<lambda>x. [binary_text 0 x]) tail)
        = binary_block_content ss tail" using valid
  proof (induction ss)
    case Nil
    then show ?case by (cases tail; simp)
  next
    case (Cons t ss)
    have rest: "binary_block_valid tab ss tail" using Cons.prems by (simp add: binary_block_valid_def)
    show ?case using Cons.IH[OF rest] empty_block_contents[OF rest] by (cases tail; simp add: Let_def)
  qed
  have statements: "map (statement_text tab \<circ> statement_ast) ss =
      map (\<lambda>t. statement_head_text t @ '';'') ss"
    using valid by (intro map_cong[OF refl]; simp add: binary_block_valid_def list_all_iff comp_def print_statement_head)
  show ?thesis
  proof (cases tail)
    case None
    then show ?thesis using joined by (simp add: binary_block_ast_def statements)
  next
    case (Some t)
    have "binary_tree_valid tab t" using valid unfolding Some binary_block_valid_def by simp
    from print_binary[OF this, of 0] show ?thesis
      using Some joined by (simp add: binary_block_ast_def statements)
  qed
qed

lemma scan_function_opening:
  assumes name: "printed_identifier s"
  shows "lx_scan (4 + n) (''fn '' @ s @ CHR ''('' # rest) a stk =
    lx_scan n rest [] ((Round, Atom NameTok s # Atom NameTok ''fn'' # a) # stk)"
proof -
  let ?tail = "s @ CHR ''('' # rest"
  have starts: "lx_starts (\<lambda>x. \<not> lx_space x) s"
    using name
    by (cases s; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)
  obtain x xs where shape: "s = x # xs" and x: "\<not> lx_space x"
    using starts by (cases s) auto
  have skip_fn_space: "lx_scan (Suc (Suc (Suc n))) (CHR '' '' # ?tail) (Atom NameTok ''fn'' # a) stk =
      lx_scan (Suc (Suc n)) ?tail (Atom NameTok ''fn'' # a) stk"
    using scan_space[OF x, of "Suc (Suc n)" "xs @ CHR ''('' # rest" "Atom NameTok ''fn'' # a" stk]
    by (simp only: shape append_Cons)
  have head: "lx_scan (Suc (Suc (Suc (Suc n)))) (''fn '' @ ?tail) a stk =
      lx_scan (Suc (Suc n)) ?tail (Atom NameTok ''fn'' # a) stk"
    apply (simp only: append_Cons append_Nil)
    by (subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_name_char_def lx_digit_def
        lx_word_def lx_span_def lx_delim_def spelling_view_def Let_def skip_fn_space[unfolded append_Cons append_Nil]
        del: lx_scan.simps)
  have read_name: "lx_scan (Suc (Suc n)) ?tail (Atom NameTok ''fn'' # a) stk =
       lx_scan (Suc n) (CHR ''('' # rest) (Atom NameTok s # Atom NameTok ''fn'' # a) stk"
    using scan_printed_identifier[OF name, where c="CHR ''(''" and cs=rest
        and n="Suc n" and a="Atom NameTok ''fn'' # a" and st=stk]
    by (simp only: append_Cons append_Nil simp_thms)

  have scan: "lx_scan (Suc n) (CHR ''('' # rest) (Atom NameTok s # Atom NameTok ''fn'' # a) stk =
    lx_scan n rest [] ((Round, Atom NameTok s # Atom NameTok ''fn'' # a) # stk)"
    by (rule scan_open)
  have steps: "4 + n = Suc (Suc (Suc (Suc n)))" by simp
  show ?thesis unfolding steps using trans[OF head trans[OF read_name scan]] by (simp only: append_assoc)
qed


definition function_parameter_tokens where
  "function_parameter_tokens ps = join_tokens (ty_sym '','') (map parameter_tokens ps)"

lemma scan_function_arguments:
  assumes name: "printed_identifier s" and params: "list_all (parameter_valid tab) ps"
  shows "lx_scan (5 + parameter_list_steps ps + n)
      (''fn '' @ s @ parens (comma_join (map parameter_text ps)) @ rest) a stk =
    lx_scan n rest (Group Round (function_parameter_tokens ps) # Atom NameTok s # Atom NameTok ''fn'' # a) stk"
proof -
  let ?args = "comma_join (map parameter_text ps)"
  let ?out = "Group Round (function_parameter_tokens ps) # Atom NameTok s # Atom NameTok ''fn'' # a"
  let ?outer = "Atom NameTok s # Atom NameTok ''fn'' # a"
  let ?frame = "(Round, ?outer) # stk"
  let ?remaining = "parameter_list_steps ps + Suc n"
  have after_open: "lx_scan (4 + ?remaining) (''fn '' @ s @ CHR ''('' # ?args @ CHR '')'' # rest) a stk =
       lx_scan ?remaining (?args @ CHR '')'' # rest) [] ?frame"
    by (rule scan_function_opening[OF name])
  have arguments: "lx_scan ?remaining (?args @ CHR '')'' # rest) [] ?frame =
        lx_scan (Suc n) (CHR '')'' # rest) (rev (function_parameter_tokens ps)) ?frame"
    using scan_parameter_list[OF params, of "Suc n" rest "[]" "?frame"]
    by (simp only: function_parameter_tokens_def append_Nil2)
  have closing: "lx_scan (Suc n) (CHR '')'' # rest) (rev (function_parameter_tokens ps)) ?frame =
        lx_scan n rest ?out stk" by (simp only: scan_close rev_rev_ident)
  have budget: "5 + parameter_list_steps ps + n = 4 + ?remaining" by simp
  show ?thesis
    unfolding budget parens_def enclosure_def
    using trans[OF after_open trans[OF arguments closing]]
    by (simp only: append_assoc append_Cons append_Nil)
qed

definition return_form_tokens where
  "return_form_tokens = case_option [] (\<lambda>t. ty_sym ''->'' # compound_type_tokens t)"

definition return_form_steps where
  "return_form_steps = case_option 0 (\<lambda>t. 3 + compound_type_steps t)"

definition return_form_text where
  "return_form_text ret = optional_text '' -> '' compound_type_text ret"

definition return_form_valid where
  "return_form_valid tab ret = case_option True (compound_type_valid tab) ret"

lemma scan_return_form:
  assumes "return_form_valid tab ret"
  shows "lx_scan (return_form_steps ret + n) (return_form_text ret @ CHR '' '' # rest) a st =
    lx_scan n (CHR '' '' # rest) (rev (return_form_tokens ret) @ a) st"
  using assms
proof (cases ret)
  case None
  then show ?thesis by (simp add: return_form_steps_def return_form_text_def return_form_tokens_def optional_text_def del: lx_scan.simps)
next
  case (Some t)
  have valid: "compound_type_valid tab t" using assms Some by (simp add: return_form_valid_def)
  let ?ty = "compound_type_text t"
  let ?n = "compound_type_steps t + n"
  obtain x xs where first: "?ty = x # xs" and x: "\<not> lx_space x" using compound_type_start[OF valid] by blast
  have after_space: "lx_scan (Suc ?n) (CHR '' '' # ?ty @ CHR '' '' # rest) (ty_sym ''->'' # a) st =
       lx_scan ?n (?ty @ CHR '' '' # rest) (ty_sym ''->'' # a) st"
    using scan_space[OF x, of ?n "xs @ CHR '' '' # rest" "ty_sym ''->'' # a" st]
    by (simp only: first append_Cons)
  have ty: "lx_scan ?n (?ty @ CHR '' '' # rest) (ty_sym ''->'' # a) st =
       lx_scan n (CHR '' '' # rest) (rev (compound_type_tokens t) @ ty_sym ''->'' # a) st"
    by (rule scans[OF compound_type_lexes[OF valid] space_ending])
  have arrow: "lx_scan (Suc (Suc (Suc ?n))) ('' -> '' @ ?ty @ CHR '' '' # rest) a st =
      lx_scan (Suc ?n) (CHR '' '' # ?ty @ CHR '' '' # rest) (ty_sym ''->'' # a) st"
  proof -
    have lex: "lx_scan (Suc (Suc ?n)) (''-> '' @ ?ty @ CHR '' '' # rest) a st =
         lx_scan (Suc ?n) (CHR '' '' # ?ty @ CHR '' '' # rest) (ty_sym ''->'' # a) st"
      by (rule scan_arrow)
    show ?thesis using lex[unfolded append_Cons append_Nil]
      by (subst lx_scan.simps; simp add: lx_space_def del: lx_scan.simps)
  qed
  have steps: "3 + compound_type_steps t + n = Suc (Suc (Suc ?n))" by simp
  show ?thesis unfolding Some return_form_steps_def return_form_text_def return_form_tokens_def optional_text_def
    using trans[OF arrow trans[OF after_space ty]]
    by (simp only: steps option.case rev.simps append_Cons append_Nil append_assoc)
qed

lemma scan_curly_open:
  "lx_scan (Suc n) (CHR ''{'' # s) a st = lx_scan n s [] ((Curly, a) # st)"
  by (cases s; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def spelling_view_def Let_def del: lx_scan.simps)

lemma scan_typed_fn_opening:
  assumes name: "printed_identifier s" and ret: "return_form_valid tab r"
      and params: "list_all (parameter_valid tab) ps"
  shows "lx_scan (7 + parameter_list_steps ps + return_form_steps r + n)
          (''fn '' @ s @ parens (comma_join (map parameter_text ps)) @ return_form_text r @ '' {'' @ rest) a st =
    lx_scan n rest [] ((Curly, rev (return_form_tokens r) @ Group Round (function_parameter_tokens ps) # Atom NameTok s # Atom NameTok ''fn'' # a) # st)"
proof -
  let ?stack = "Group Round (function_parameter_tokens ps) # Atom NameTok s # Atom NameTok ''fn'' # a"
  let ?tail = "CHR ''{'' # rest"
  let ?acc = "rev (return_form_tokens r) @ ?stack"
  have fuel: "7 + parameter_list_steps ps + return_form_steps r + n = 5 + parameter_list_steps ps + (return_form_steps r + Suc (Suc n))" by simp
  have after_name: "lx_scan (5 + parameter_list_steps ps + (return_form_steps r + Suc (Suc n)))
       (''fn '' @ s @ parens (comma_join (map parameter_text ps)) @ return_form_text r @ CHR '' '' # ?tail) a st =
       lx_scan (return_form_steps r + Suc (Suc n)) (return_form_text r @ CHR '' '' # ?tail) ?stack st"
    by (simp only: append_assoc scan_function_arguments[OF name params])
  have after_ret: "lx_scan (return_form_steps r + Suc (Suc n))
      (return_form_text r @ CHR '' '' # ?tail) ?stack st =
      lx_scan (Suc (Suc n)) (CHR '' '' # ?tail) ?acc st"
    by (rule scan_return_form[OF ret])
  have nonspace: "\<not> lx_space (CHR ''{'')" by (simp add: lx_space_def)
  have after_block: "lx_scan (Suc (Suc n)) (CHR '' '' # ?tail) ?acc st =
       lx_scan n rest [] ((Curly, ?acc) # st)"
    by (simp only: scan_space[OF nonspace] scan_curly_open)
  show ?thesis unfolding fuel using trans[OF after_name trans[OF after_ret after_block]]
    by (simp only: append_Cons append_Nil append_assoc)
qed

end

end
