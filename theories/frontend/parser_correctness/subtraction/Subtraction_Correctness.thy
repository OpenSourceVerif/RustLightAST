theory Subtraction_Correctness
  imports Roundtrip_Module
begin

context begin

text \<open>This proof-local function connects induction over input shapes to the
  declarative grammar. The executable entry point remains parse_module.\<close>
private fun expected :: "fragment \<Rightarrow> expr option" where
  "expected ZeroDigit = Some (digit_expr 0)"
| "expected OneDigit = Some (digit_expr 1)"
| "expected BadOperand = None"
| "expected (Difference l r) = do {
     a \<leftarrow> expected l; b \<leftarrow> expected r; Some (sub_expr a b) }"

private lemma grammar_cases:
  "derives (operand_token q) e \<longleftrightarrow> expected q = Some e"
  by (induction q arbitrary: e; auto elim: derives.cases intro: derives.intros
      simp: Option.bind_eq_Some_conv)

private lemma digit_read:
  "read_lit (Atom LiteralTok ''0'') = Some (LInt 0 None) \<and>
   read_lit (Atom LiteralTok ''1'') = Some (LInt 1 None)"
  by eval

private lemma minus_read: "read_operator ''-'' = Some (OpSub, 9)"
  by eval

private lemma suffix_empty [simp]: "read_suffix k tab rec p e [] = Some (e, [])"
  by (cases k) simp_all

private lemma atom_not_comma [simp]: "operand_token q \<noteq> Atom PunctTok '',''"
  by (cases q) (simp_all add: ty_sym_def)

private lemma enough_prefix:
  assumes "4 * ty_node_count (operand_token q) \<le> k"
  shows "read_prefix k tab rec (operand_token q # rest) =
         map_option (\<lambda>e. (e, rest)) (expected q)"
  using assms
proof (induction q arbitrary: k tab rec rest)
  case ZeroDigit
  then show ?case by (cases k) (simp_all add: digit_read expr_node_def)
next
  case OneDigit
  then show ?case by (cases k) (simp_all add: digit_read expr_node_def)
next
  case BadOperand
  then show ?case by (cases k) (simp_all add: read_lit_def Let_def)
next
  case (Difference l r)
  define j where "j = k - 5"
  have k: "k = Suc (Suc (Suc (Suc (Suc j))))"
    using Difference.prems unfolding j_def by (simp; arith)
  have bound: "4 * (2 + ty_node_count (operand_token l) + ty_node_count (operand_token r)) \<le> j + 5"
    using Difference.prems by (simp add: k algebra_simps)
  have left: "4 * ty_node_count (operand_token l) \<le> Suc (Suc (Suc j))"
    and right: "4 * ty_node_count (operand_token r) \<le> Suc j"
    using bound by (arith)+
  show ?case
    unfolding operand_token.simps expected.simps k
    apply (subst read_prefix.simps(2))
    apply (simp only: Let_def list.case lexeme.case read_lit_def delim.case list.distinct
      list.simps prod.case option.case)
    apply (cases "expected l"; cases "expected r")
    apply (simp_all add: whole_def Let_def minus_read expr_node_def ty_sym_def
      Difference.IH(1)[OF left] Difference.IH(2)[OF right]
      del: read_prefix.simps split: option.splits)
    done
qed

private lemma operand_not_keyword [simp]:
  "operand_token q \<noteq> token_name s" "operand_token q \<noteq> ty_sym '';''"
  by (cases q; simp add: token_name_def ty_sym_def)+

private lemma body_result:
  "read_rust_block (expression_fuel [operand_token q]) tab [operand_token q] =
   map_option (\<lambda>e. Body [] (Some e)) (expected q)"
proof -
  let ?n = "ty_node_count (operand_token q)"
  have start: "\<not> starts_block_expression [operand_token q]" by (cases q) simp_all
  have fuel: "expression_fuel [operand_token q] = Suc (Suc (4 * ?n + 2))"
    by (simp add: expression_fuel_def ty_fuel_def)
  show ?thesis
    unfolding fuel
    apply (subst read_rust_block.simps(2))
    apply (cases "expected q")
    apply (simp_all add: read_statement_expr_def start enough_prefix Let_def del: read_prefix.simps split: option.splits)
    done
qed

private lemma names_empty [simp]: "token_names (operand_token q) = []"
  by (induction q) auto

private definition fixed_table where
  "fixed_table = the (intern_tokens initial_symtab (function_tokens ZeroDigit))"

private lemma table_reference:
  "intern_tokens initial_symtab (function_tokens ZeroDigit) = Some fixed_table \<and>
   symbol fixed_table ''f'' = Some 7 \<and> decl_name ''f'' \<and> ty_csv [] = []"
  by eval

private lemma intern_function:
  "intern_tokens initial_symtab (function_tokens q) = Some fixed_table"
proof -
  have "intern_tokens initial_symtab (function_tokens q) =
        intern_tokens initial_symtab (function_tokens ZeroDigit)"
    by (simp add: intern_tokens_def function_tokens_def)
  with table_reference show ?thesis by simp
qed

private lemma item_result:
  "read_item (Suc k) fixed_table (function_tokens q) =
   map_option (\<lambda>e. (IFn (FnDecl [] Priv (FnSig 7 [] [] None []) (Body [] (Some e))), []))
      (expected q)"
  by (cases "expected q"; simp add: take_block_def function_tokens_def read_vis_def token_name_def ty_sym_def read_fn_decl_def
       read_fn_sig_def read_generics_def read_where_def table_reference body_result Let_def
       del: read_rust_block.simps split: option.splits)

theorem parse_module_subtraction_iff:
  assumes lexed: "lex_text (source_chars src) = Some (function_tokens q)"
  shows "parse_module initial_symtab src = Some (T, m) \<longleftrightarrow>
    T = fixed_table \<and> (\<exists>e. derives (operand_token q) e \<and> m = function_module 7 e)"
proof -
  have empty: "read_many k f [] = Some []" for k and f :: "item reader"
    by (cases k) simp_all
  have nonempty: "function_tokens q \<noteq> []" by (simp add: function_tokens_def)
  have items: "read_module_items k f (function_tokens q) = read_many k f (function_tokens q)"
    for k and f :: "item reader"
    by (simp add: read_module_items_def function_tokens_def)
  have names: "token_names (operand_token q) = []" by (induction q; simp)
  have no_sugar: "generated_tokens initial_symtab (function_tokens q) = None"
    by (simp add: generated_tokens_def function_tokens_def names)
  show ?thesis
    by (cases "expected q"; simp add: parse_module_def parse_text_def no_sugar parse_tokens_def items lexed intern_function Let_def
          item_result empty grammar_cases function_module_def nonempty
          del: read_item.simps split: option.splits; blast)
qed

text \<open>The main theorem starts at bytes and uses the production parser.
  Quantification over the table and the function's internal name keeps
  allocation details out of the grammar.\<close>

theorem subtraction_parser_correct:
  "(\<exists>T n. parse_module initial_symtab (file_bytes q) = Some (T, function_module n e))
    \<longleftrightarrow> derives (operand_token q) e"
  by (simp add: parse_module_subtraction_iff[OF lex_file_bytes] function_module_def)

corollary subtraction_parser_rejects:
  "parse_module initial_symtab (file_bytes q) = None \<longleftrightarrow>
   \<not> (\<exists>e. derives (operand_token q) e)"
  using parse_module_subtraction_iff[OF lex_file_bytes, of q]
  by (cases "parse_module initial_symtab (file_bytes q)") auto

text \<open>A conventional spelling can use the token-level entry theorem directly.\<close>
lemma nested_subtraction_example:
  "(\<exists>T n. parse_module initial_symtab (source_bytes ''fn f() { (1 - (0 - 1)) }'') =
    Some (T, function_module n (sub_expr (digit_expr 1)
      (sub_expr (digit_expr 0) (digit_expr 1)))))"
proof -
  let ?q = "Difference OneDigit (Difference ZeroDigit OneDigit)"
  have lexed: "lex_text (source_chars (source_bytes ''fn f() { (1 - (0 - 1)) }'')) =
      Some (function_tokens ?q)" by eval
  show ?thesis by (simp add: parse_module_subtraction_iff[OF lexed] function_module_def; intro derives.intros)
qed

private fun binary_subtraction where
  "binary_subtraction ZeroDigit = Number 0"
| "binary_subtraction OneDigit = Number 1"
| "binary_subtraction BadOperand = Number 0"
| "binary_subtraction (Difference l r) = Binary OpSub (binary_subtraction l) (binary_subtraction r)"

private lemma binary_subtraction_ast:
  "expected q = Some e \<Longrightarrow> e = binary_ast (binary_subtraction q)"
  by (induction q arbitrary: e; auto simp: expr_node_def Option.bind_eq_Some_conv)

text \<open>The subtraction grammar embeds in binary expressions. The round trip
  uses the production parser and printer on exact module trees.\<close>

theorem subtraction_roundtrip:
  assumes tokens: "lex_text (source_chars src) = Some (function_tokens q)"
      and parsed: "parse_module initial_symtab src = Some (tab, m)"
  shows "\<exists>tab'. parse_module tab (print_module tab m) = Some (tab', m)"
proof -
  from parsed obtain e where tab: "tab = fixed_table"
      and ast: "expected q = Some e" and m: "m = function_module 7 e"
    using parse_module_subtraction_iff[OF tokens, of tab m] grammar_cases by blast
  have table_names: "symbol fixed_table [] \<noteq> None" "symbol fixed_table ''fn'' \<noteq> None"
    by eval+
  let ?tree = "binary_subtraction q"
  have no_names: "concat (map token_names (binary_tokens p (binary_subtraction q))) = []" for p
    by (induction q arbitrary: p; auto simp: Let_def ty_sym_def)
  have known: "list_all (\<lambda>n. symbol fixed_table n \<noteq> None)
      (concat (map token_names (binary_tokens 0 ?tree)))"
    by (subst no_names[of 0]; simp)
  have valid: "binary_tree_valid fixed_table ?tree" by (induction q; simp_all)
  have block: "binary_block_valid fixed_table [] (Some ?tree)"
    using valid by (simp add: binary_block_valid_def)
  let ?form = "FunctionForm [] Priv ''f'' 7 [] [] None [] (ordinary_printed_block [] (Some ?tree))"
  have eligible: "list_all (item_form_valid fixed_table) [?form]"
    using table_reference ordinary_printed_block_valid[OF block]
    by (simp add: item_name_valid_def printed_identifier_def simple_identifier_def
        lx_name_start_def lx_name_char_def return_form_valid_def)
  have known: "list_all (\<lambda>s. symbol fixed_table s \<noteq> None)
      (concat (map token_names (binary_tokens 0 ?tree)))"
    by (subst no_names[of 0]; simp)
  have names: "list_all (\<lambda>s. symbol fixed_table s \<noteq> None)
    ([] # concat (map token_names (module_attribute_tokens [] @ concat (map item_form_tokens [?form]))))"
    using table_reference table_names known
    by (simp add: module_attribute_tokens_def generic_qualified_printed_function_tokens_def generic_printed_body_function_tokens_def ordinary_printed_block_def
        function_prefix_tokens_def outer_attribute_tokens_def function_parameter_tokens_def return_form_tokens_def)
  have "parse_module fixed_table (print_module fixed_table (function_module 7 (binary_ast ?tree))) =
      Some (fixed_table, function_module 7 (binary_ast ?tree))"
    using mixed_module_roundtrip[OF _ eligible names]
    by (simp add: mixed_module_items_def linted_items_def ordinary_printed_block_def binary_block_ast_def function_module_def)
  then show ?thesis unfolding tab m binary_subtraction_ast[OF ast] by blast
qed

end

end
