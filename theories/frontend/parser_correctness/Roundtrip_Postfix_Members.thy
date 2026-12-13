theory Roundtrip_Postfix_Members
  imports Roundtrip_Postfix_Tails
begin

context begin

private lemma scan_dot_before_member:
  assumes "c \<noteq> CHR ''.''"
  shows "lx_scan (Suc n) (CHR ''.'' # c # rest) a st =
     lx_scan n (c # rest) (ty_sym ''.'' # a) st"
  using assms
  by (cases rest; subst lx_scan.simps;
      simp add: lx_next_def lx_space_def lx_punctuation_def lx_delim_def lx_name_start_def lx_digit_def
         ty_sym_def spelling_view_def Let_def del: lx_scan.simps)

datatype canonical_member = WrittenMember string sym_id | NumericMember ast_index

fun canonical_member_ast where
  "canonical_member_ast (WrittenMember s i) = NamedField i"
| "canonical_member_ast (NumericMember i) = TupleIdx i"

fun canonical_member_tok where
  "canonical_member_tok (WrittenMember s i) = Atom NameTok s"
| "canonical_member_tok (NumericMember i) = Atom LiteralTok (decimal_text (index_value i))"

fun canonical_member_text where
  "canonical_member_text (WrittenMember s i) = s"
| "canonical_member_text (NumericMember i) = decimal_text (index_value i)"

fun canonical_member_valid where
  "canonical_member_valid tab recv (WrittenMember s i) =
     (decl_name s \<and> printed_identifier s \<and> symbol tab s = Some i)"
| "canonical_member_valid tab recv (NumericMember i) = tuple_index_receiver recv"

lemma canonical_member_token:
  assumes "canonical_member_valid tab recv m"
  shows "member_of tab (canonical_member_tok m) = Some (canonical_member_ast m)"
proof (cases m)
  case (WrittenMember s i)
  then show ?thesis using assms by simp
next
  case (NumericMember i)
  have form: "checked_index (index_value i) = Some i"
  proof (cases i)
    case (AstIndex w)
    have bound: "(unsigned w :: integer) < 2 ^ LENGTH(64)" by (rule unsigned_less)
    show ?thesis unfolding AstIndex index_value_def checked_index_def
      using bound by (simp add: integer_of_nat_eq_of_nat)
  qed
  show ?thesis unfolding NumericMember canonical_member_tok.simps canonical_member_ast.simps
    by (simp add: decode_decimal form del: decimal_text.simps)
qed

lemma canonical_member_print:
  "canonical_member_valid tab recv m \<Longrightarrow>
   member_text tab (canonical_member_ast m) = canonical_member_text m"
  by (cases m; simp add: printed_name)

private lemma canonical_member_start:
  assumes "canonical_member_valid tab recv m"
  obtains c cs where "canonical_member_text m = c # cs" "c \<noteq> CHR ''.''"
proof (cases m)
  case (WrittenMember s i)
  then have good: "printed_identifier s" using assms by simp
  have begins: "lx_starts lx_name_start s"
    using good by (auto simp: printed_identifier_def simple_identifier_def lx_name_start_def)
  obtain c cs where s: "s = c # cs" and lead: "lx_name_start c" using begins by (cases s; auto)
  from lead have clear: "c \<noteq> CHR ''.''" by (auto simp: lx_name_start_def)
  have chars: "canonical_member_text m = c # cs" by (simp only: WrittenMember canonical_member_text.simps s)
  show thesis by (rule that[OF chars clear])
next
  case (NumericMember i)
  obtain c cs where chars: "decimal_text (index_value i) = c # cs" and lead: "lx_digit c"
    using decimal_starts_digit[of "index_value i"] by blast
  from lead have clear: "c \<noteq> CHR ''.''" by (auto simp: lx_digit_def)
  have m: "canonical_member_text m = c # cs" by (simp only: NumericMember canonical_member_text.simps chars)
  show thesis by (rule that[OF m clear])
qed

lemma canonical_member_scans:
  assumes "canonical_member_valid tab recv m"
    and boundary: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  shows "lx_scan (Suc n) (canonical_member_text m @ c # rest) a st =
     lx_scan n (c # rest) (canonical_member_tok m # a) st"
proof (cases m)
  case (WrittenMember s i)
  then have good: "printed_identifier s" using assms by simp
  have sep: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or>
    c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''['' \<or> c = CHR ''.''"
    using boundary by blast
  show ?thesis unfolding WrittenMember canonical_member_tok.simps canonical_member_text.simps
    by (rule scan_identifier_before_postfix[OF good sep])
next
  case (NumericMember i)
  show ?thesis unfolding NumericMember canonical_member_tok.simps canonical_member_text.simps
    by (rule scan_decimal_before_postfix; use boundary in blast)
qed

definition binary_field_text where
  "binary_field_text e m = binary_text postfix_precedence e @ ''.'' @ canonical_member_text m"

definition binary_field_tokens where
  "binary_field_tokens e m = binary_tokens postfix_precedence e @
     [ty_sym ''.'', canonical_member_tok m]"

definition binary_field_steps where
  "binary_field_steps e = binary_steps postfix_precedence e + 2"

lemma binary_field_scans:
  assumes recv: "binary_tree_valid tab e"
    and member: "canonical_member_valid tab (binary_ast e) m"
  shows "scans_as (binary_field_steps e) (binary_field_text e m) (binary_field_tokens e m)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n c rest a st
  assume sep: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  let ?head = "binary_text postfix_precedence e"
  let ?hts = "binary_tokens postfix_precedence e"
  let ?size = "binary_steps postfix_precedence e"
  let ?text = "canonical_member_text m"
  let ?target = "ty_sym ''.'' # rev ?hts @ a"
  obtain d ds where chars: "?text = d # ds" and start: "d \<noteq> CHR ''.''" by (rule canonical_member_start[OF member])
  have dot: "CHR ''.'' = CHR ''.'' \<or> CHR ''.'' = CHR ''['' \<or> CHR ''.'' = CHR ''(''" by simp
  have head: "lx_scan (?size + Suc (Suc n)) (?head @ CHR ''.'' # ?text @ c # rest) a st =
    lx_scan (Suc (Suc n)) (CHR ''.'' # ?text @ c # rest) (rev ?hts @ a) st"
    by (rule scan_binary_receiver[OF recv dot])
  have tail: "lx_scan (Suc (Suc n)) (CHR ''.'' # ?text @ c # rest) (rev ?hts @ a) st =
      lx_scan (Suc n) (?text @ c # rest) ?target st"
    using scan_dot_before_member[OF start, of "Suc n" "ds @ c # rest" "rev ?hts @ a" st]
    unfolding chars by (simp only: append_Cons)
  show "lx_scan (binary_field_steps e + n) (binary_field_text e m @ c # rest) a st =
     lx_scan n (c # rest) (rev (binary_field_tokens e m) @ a) st"
    using trans[OF head trans[OF tail canonical_member_scans[OF member sep, of n rest ?target st]]]
    unfolding binary_field_steps_def binary_field_text_def binary_field_tokens_def
    by (simp del: lx_scan.simps)
qed

lemma read_binary_field_as_statement:
  assumes recv: "binary_tree_valid tab e"
    and member: "canonical_member_valid tab (binary_ast e) m"
    and budget: "4 * weight (binary_field_tokens e m) + 2 \<le> n"
  shows "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
      (binary_field_tokens e m) = Some (expr_node (EField (binary_ast e) (canonical_member_ast m)),[])"
proof -
  let ?recv = "binary_ast e"
  let ?head = "binary_tokens postfix_precedence e"
  let ?tail = "[ty_sym ''.'', canonical_member_tok m]"
  let ?node = "expr_node (EField ?recv (canonical_member_ast m))"
  have edge: "postfix_prefix_boundary ?tail" unfolding postfix_prefix_boundary_def by blast
  have enough: "4 * weight ?head \<le> n" using budget unfolding binary_field_tokens_def weight_append by arith
  have head: "read_prefix n tab True (?head @ ?tail) = Some (?recv,?tail)"
    by (rule read_binary_receiver[OF recv enough edge])
  obtain k where n: "n = Suc k" using budget by (cases n; auto)
  have token: "member_of tab (canonical_member_tok m) = Some (canonical_member_ast m)"
    by (rule canonical_member_token[OF member])
  have stop: "read_suffix k tab True 0 ?node [] = Some (?node,[])"
    by (rule stopped_read_suffix; simp)
  have prec: "0 \<le> postfix_precedence" by simp
  have suffix: "read_suffix n tab True 0 ?recv ?tail = Some (?node,[])"
  proof (cases m)
    case (WrittenMember s i)
    have named: "member_of tab (canonical_member_tok m) = Some (NamedField i)" using token unfolding WrittenMember by simp
    have types: "generic_args (ty_fuel ?tail) tab [] = Some ([],[])"
      by (simp add: generic_args_def)
    show ?thesis unfolding n using named_field_suffix_step[OF prec named types, of k True ?recv]
      stop unfolding WrittenMember canonical_member_ast.simps by simp
  next
    case (NumericMember i)
    have tuple: "member_of tab (canonical_member_tok m) = Some (TupleIdx i)" using token unfolding NumericMember by simp
    have admissible: "tuple_index_receiver ?recv" using member unfolding NumericMember by simp
    show ?thesis unfolding n using tuple_projection_suffix_step[OF prec tuple admissible, of k True "[]"]
      stop unfolding NumericMember canonical_member_ast.simps by simp
  qed
  show ?thesis unfolding binary_field_tokens_def read_statement_expr_def
    using binary_receiver_is_nonblock[OF recv, of ?tail] head suffix
    by (simp only: Option.bind.simps prod.case simp_thms if_False)
qed


lemma binary_field_tail_valid:
  assumes recv: "binary_tree_valid tab e" and member: "canonical_member_valid tab (binary_ast e) m"
  shows "printed_block_valid tab (printed_expression_tail
    (expr_node (EField (binary_ast e) (canonical_member_ast m)))
    (binary_field_text e m) (binary_field_tokens e m) (binary_field_steps e))"
proof -
  let ?e = "expr_node (EField (binary_ast e) (canonical_member_ast m))"
  have rendered: "expression_text tab 0 ?e = binary_field_text e m"
    by (simp add: binary_field_text_def expr_node_def parenthesize_def print_binary[OF recv]
         canonical_member_print[OF member])
  obtain d ds where m: "canonical_member_text m = d # ds" using canonical_member_start[OF member] by blast
  have size: "binary_field_steps e \<le> length (binary_field_text e m)"
    using binary_fuel[OF recv, of postfix_precedence]
    unfolding binary_field_steps_def binary_field_text_def m by simp
  obtain c cs where head: "binary_text postfix_precedence e = c # cs" "\<not> lx_space c"
    using binary_start[OF recv, of postfix_precedence] by blast
  have begins: "binary_field_text e m \<noteq> []" "\<not> lx_space (hd (binary_field_text e m))"
    using head by (simp_all add: binary_field_text_def)
  have tokens: "expression_tail_tokens (binary_field_tokens e m)"
    unfolding binary_field_tokens_def by (rule binary_receiver_tail_tokens[OF recv])
  show ?thesis by (rule printed_expression_tail_valid[OF rendered binary_field_scans[OF recv member] size
        begins tokens read_binary_field_as_statement[OF recv member]])
qed

end

end
