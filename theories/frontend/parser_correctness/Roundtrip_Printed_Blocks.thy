theory Roundtrip_Printed_Blocks
  imports Roundtrip_Source_Blocks
begin

text \<open>A block's printed content may begin with a block expression or
  an ordinary statement. The certificate records its canonical tokens.\<close>
record printed_block_form =
  printed_block_ast :: blk
  printed_block_content :: string
  printed_block_tokens :: "lexeme list"
  printed_block_steps :: nat

hide_const (open) printed_block_form.fields printed_block_form.more

context begin

definition printed_block_valid :: "symtab \<Rightarrow> printed_block_form \<Rightarrow> bool" where
  "printed_block_valid tab form =
    (block_text tab (printed_block_ast form) = braces (printed_block_content form) \<and>
     (\<forall>fuel. 4 * weight (printed_block_tokens form) + 4 \<le> fuel \<longrightarrow>
       read_rust_block fuel tab (printed_block_tokens form) = Some (printed_block_ast form)) \<and>
     scans_as (printed_block_steps form) (printed_block_content form) (printed_block_tokens form) \<and>
     printed_block_steps form \<le> length (printed_block_content form) \<and>
     (if printed_block_content form = [] then printed_block_steps form = 0 \<and> printed_block_tokens form = []
      else \<not> lx_space (hd (printed_block_content form))))"

definition ordinary_printed_block :: "block_statement list \<Rightarrow> binary_tree option \<Rightarrow> printed_block_form" where
  "ordinary_printed_block statements tail =
      \<lparr>printed_block_ast = binary_block_ast statements tail,
       printed_block_content = binary_block_content statements tail,
       printed_block_tokens = binary_block_tokens statements tail,
       printed_block_steps = binary_block_steps statements tail\<rparr>"

lemma ordinary_printed_block_valid:
  assumes body: "binary_block_valid tab statements tail"
  shows "printed_block_valid tab (ordinary_printed_block statements tail)"
proof -
  have start: "binary_block_content statements tail \<noteq> [] \<Longrightarrow>
        \<not> lx_space (hd (binary_block_content statements tail))"
    using binary_block_start[OF body] by auto
  have empty: "binary_block_content statements tail = [] \<Longrightarrow>
         binary_block_steps statements tail = 0 \<and> binary_block_tokens statements tail = []"
    using empty_block_contents[OF body] by auto
  show ?thesis unfolding printed_block_valid_def ordinary_printed_block_def
    using block_content_print[OF body] read_binary_statement_block[OF body]
      scan_binary_block[OF body] block_fuel[OF body] start empty
    by simp
qed

lemma print_printed_block:
  "printed_block_valid tab form \<Longrightarrow>
    block_text tab (printed_block_ast form) = braces (printed_block_content form)"
  by (simp add: printed_block_valid_def)

lemma printed_block_fuel:
  "printed_block_valid tab form \<Longrightarrow> printed_block_steps form \<le> length (printed_block_content form)"
  by (simp add: printed_block_valid_def)

lemma read_ordinary_statement_before_block:
  assumes valid: "statement_valid tab form"
    and budget: "4 * weight (statement_head_tokens form) + 2 \<le> n"
    and rest: "read_rust_block n tab rest = Some (Body ss tail)"
  shows "read_rust_block (Suc n) tab (statement_head_tokens form @ ty_sym '';'' # rest) =
      Some (Body (statement_ast form # ss) tail)"
proof (cases "\<exists>e. form = ExprStatement e")
  case False
  then have kind: "\<forall>e. form \<noteq> ExprStatement e" by blast
  show ?thesis by (rule read_nonexpression_statement[OF kind valid budget rest])
next
  case True
  then obtain e where form: "form = ExprStatement e" by blast
  let ?semi = "ty_sym '';''"
  have expr: "binary_tree_valid tab e" using valid unfolding form by simp
  have budget: "4 * weight (binary_tokens 0 e) + 2 \<le> n" using budget unfolding form by simp
  have boundary: "operator_boundary 0 (?semi # rest)" by (simp add: ty_sym_def)
  have read: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
      (first_token 0 e # (tl (prefix_tokens 0 e) @ spine_tokens (binary_spine 0 e) @ ?semi # rest)) =
        Some (binary_ast e, ?semi # rest)"
    using read_binary_statement_expression[OF expr budget boundary]
    by (simp only: binary_tokens_head append_Cons)
  have semi: "ty_starts ?semi (?semi # rest)" by (simp add: ty_sym_def)
  show ?thesis unfolding form statement_head_tokens.simps binary_tokens_head[of 0 e] append_Cons
    by (subst read_rust_block.simps(2); simp only: Let_def list.case binary_first_token(2-7)[OF expr]
        if_False simp_thms read Option.bind.simps prod.case semi if_True list.sel rest
        statement_ast.simps blk.case option.map list.distinct)
qed

definition join_block_statement where
  "join_block_statement s body =
    (case body of Body ss tail \<Rightarrow> Body (s # ss) tail)"

definition prepend_printed_statement where
  "prepend_printed_statement s f =
    \<lparr>printed_block_ast = join_block_statement (statement_ast s) (printed_block_ast f),
     printed_block_content = statement_head_text s @ '';'' @
       (if printed_block_content f = [] then [] else CHR '' '' # printed_block_content f),
     printed_block_tokens = statement_head_tokens s @ ty_sym '';'' # printed_block_tokens f,
     printed_block_steps = statement_head_steps s + 1 + printed_block_steps f +
      (if printed_block_content f = [] then 0 else 1)\<rparr>"

private lemma braces_injective:
  assumes "braces a = braces b"
  shows "a = b"
  using assms
  unfolding braces_def
  by (cases "a = []"; cases "b = []"; simp)

lemma printed_block_empty:
  assumes valid: "printed_block_valid tab f"
  shows "printed_block_content f = [] \<longleftrightarrow> printed_block_ast f = Body [] None"
proof
  assume empty: "printed_block_content f = []"
  have tokens: "printed_block_tokens f = []" using valid empty unfolding printed_block_valid_def by simp
  have "read_rust_block (Suc (Suc (Suc (Suc 0)))) tab [] = Some (printed_block_ast f)"
    using valid tokens unfolding printed_block_valid_def by (simp del: read_rust_block.simps)
  then show "printed_block_ast f = Body [] None" by simp
next
  assume body: "printed_block_ast f = Body [] None"
  have "braces [] = braces (printed_block_content f)" using print_printed_block[OF valid] unfolding body by simp
  from braces_injective[OF this] show "printed_block_content f = []" by simp
qed

lemma prepend_printed_statement_valid:
  assumes s: "statement_valid tab s" and body: "printed_block_valid tab f"
  shows "printed_block_valid tab (prepend_printed_statement s f)"
proof -
  obtain ss tail where ast: "printed_block_ast f = Body ss tail"
    by (cases "printed_block_ast f"; auto)
  let ?text = "printed_block_content f"
  let ?toks = "printed_block_tokens f"
  let ?steps = "printed_block_steps f"
  let ?htext = "statement_head_text s"
  let ?htoks = "statement_head_tokens s"
  let ?all_text = "?htext @ '';'' @ (if ?text = [] then [] else CHR '' '' # ?text)"
  let ?all_toks = "?htoks @ ty_sym '';'' # ?toks"
  let ?all_steps = "statement_head_steps s + 1 + ?steps + (if ?text = [] then 0 else 1)"
  have start_f: "?text = [] \<or> (\<exists>c cs. ?text = c # cs \<and> \<not> lx_space c)"
    using body unfolding printed_block_valid_def by (cases ?text; auto)
  have start: "\<not> lx_space (hd ?all_text)"
    using statement_head_start[OF s] by auto
  have nonempty: "?all_text \<noteq> []" by simp
  have bound: "?all_steps \<le> length ?all_text"
    using statement_head_fuel[OF s] printed_block_fuel[OF body]
    by (cases "?text = []"; simp; arith)
  have scans_f: "scans_as ?steps ?text ?toks" using body unfolding printed_block_valid_def by simp
  have lex: "scans_as ?all_steps ?all_text ?all_toks"
    by (rule scans_as_statement[OF scan_statement_head[OF s] scans_f start_f])
  let ?ast = "Body (statement_ast s # ss) tail"
  let ?tail_text = "map (statement_text tab) ss @ case_option [] (\<lambda>x. [expression_text tab 0 x]) tail"
  have wrapped: "braces (text_join '' '' ?tail_text) = braces ?text"
    using print_printed_block[OF body] unfolding ast by (cases tail; simp)
  have rest_text: "text_join '' '' ?tail_text = ?text" by (rule braces_injective[OF wrapped])
  have emptiness: "(?tail_text = []) = (?text = [])"
    using printed_block_empty[OF body] unfolding ast by (cases ss; cases tail; simp)
  have printed: "block_text tab ?ast = braces ?all_text"
    unfolding block_text.simps list.map append_Cons
    using rest_text emptiness print_statement_head[OF s]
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
    show ?thesis unfolding n by (rule read_ordinary_statement_before_block[OF s head_budget read])
  qed
  show ?thesis unfolding printed_block_valid_def prepend_printed_statement_def
    using ast start nonempty bound lex printed parser by (simp add: join_block_statement_def)
qed

end

end
