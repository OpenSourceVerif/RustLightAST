theory Roundtrip_Decimals
  imports RustLight_Syntax.Parser RustLight_Syntax.Printer
begin

context begin

private lemma digit_value:
  assumes "n < 10"
  shows "lx_hex_value (''0123456789'' ! n) = n"
proof -
  have "list_all (\<lambda>i. lx_hex_value (''0123456789'' ! i) = i) [0..<10]" by eval
  with assms show ?thesis by (simp add: list_all_iff)
qed

private lemma digit_ok:
  "lx_digit (''0123456789'' ! (n mod 10))"
  using nth_mem[of "n mod 10" "''0123456789''"] by (simp add: lx_digit_def)

private lemma digit_ok_small: "n < 10 \<Longrightarrow> lx_digit (''0123456789'' ! n)"
  using digit_ok[of n] by simp

private lemma decimal_nonempty_digits:
  "decimal_text n \<noteq> [] \<and> list_all lx_digit (decimal_text n)"
proof (induction n rule: less_induct)
  case (less n)
  show ?case
  proof (cases "n < 10")
    case True
    then show ?thesis by (subst (1 2) decimal_text.simps; simp add: digit_ok_small Let_def)
  next
    case False
    have "n div 10 < n" using False by simp
    from less.IH[OF this] False show ?thesis
      by (subst (1 2) decimal_text.simps; simp add: digit_ok list_all_append Let_def)
  qed
qed

private lemma decimal_value:
  "foldl (\<lambda>v c. v * 10 + lx_hex_value c) 0 (decimal_text n) = n"
proof (induction n rule: less_induct)
  case (less n)
  show ?case
  proof (cases "n < 10")
    case True
    then show ?thesis by (subst decimal_text.simps; simp add: digit_value)
  next
    case False
    have "n div 10 < n" using False by simp
    from less.IH[OF this] False show ?thesis
      by (subst decimal_text.simps; simp add: digit_value div_mult_mod_eq mult.commute)
  qed
qed

lemma decode_decimal: "decode_integer (decimal_text n) = Some (int n, None)"
proof -
  let ?text = "decimal_text n"
  let ?digit = "\<lambda>c. c \<in> set ''0123456789''"
  have digits: "list_all ?digit ?text" and nonempty: "?text \<noteq> []"
    using decimal_nonempty_digits[of n] by (simp_all add: lx_digit_def list_all_iff del: decimal_text.simps)
  have numeric: "set (take 2 ?text) \<subseteq> set ''0123456789''"
  proof -
    have "set ?text \<subseteq> set ''0123456789''" using digits by (simp add: list_all_iff subset_iff)
    then show ?thesis using set_take_subset[of 2 ?text] by (rule subset_trans[rotated])
  qed
  have bad_radix: "take 2 ?text \<noteq> [CHR ''0'', c]" if bad: "c \<notin> set ''0123456789''" for c
  proof
    assume eq: "take 2 ?text = [CHR ''0'',c]"
    have "c \<in> set (take 2 ?text)" unfolding eq by simp
    from subsetD[OF numeric this] bad show False by contradiction
  qed
  have forbidden: "take 2 ?text \<noteq> ''0x''" "take 2 ?text \<noteq> ''0o''" "take 2 ?text \<noteq> ''0b''"
    by (rule bad_radix; simp)+
  have accepted: "\<forall>c\<in>set ?text. ?digit c \<or> c = CHR ''_''"
    using digits by (simp only: list_all_iff; blast)
  have take_digits: "takeWhile (\<lambda>c. ?digit c \<or> c = CHR ''_'') ?text = ?text"
    by (rule takeWhile_eq_all_conv[THEN iffD2, OF accepted])
  have drop_digits: "dropWhile (\<lambda>c. ?digit c \<or> c = CHR ''_'') ?text = []"
    by (rule dropWhile_eq_Nil_conv[THEN iffD2, OF accepted])
  have all_digits: "filter ?digit ?text = ?text"
    using digits by (simp only: filter_id_conv list_all_iff)
  obtain first more where first: "?text = first # more"
    using nonempty by (cases ?text; auto)
  have digit: "?digit first" using digits unfolding first by (simp only: list_all_simps)
  have exists_digit: "list_ex ?digit ?text" unfolding first using digit by (simp only: list_ex_simps; blast)
  have allowed: "take 10 ''0123456789abcdef'' = ''0123456789''" by eval
  have radix: "(10::nat) \<noteq> 16" by simp
  show ?thesis
    unfolding decode_integer_def
    by (simp only: Let_def forbidden if_False simp_thms allowed radix lx_span_def take_digits drop_digits
         all_digits exists_digit decimal_value prod.case not_False_eq_True if_True)
qed


lemma decimal_starts_digit:
  "\<exists>c rest. decimal_text n = c # rest \<and> lx_digit c"
  using decimal_nonempty_digits[of n] by (cases "decimal_text n"; simp del: decimal_text.simps)

private lemma digit_not_name: "lx_digit c \<Longrightarrow> \<not> lx_name_start c"
  by (auto simp: lx_digit_def lx_name_start_def)

private lemma digit_not_space: "lx_digit c \<Longrightarrow> \<not> lx_space c"
  by (auto simp: lx_digit_def lx_space_def)

private lemma scan_decimal_next:
  assumes sep: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''['' \<or> c = CHR ''.'' \<or> c = CHR ''|''"
  shows "lx_next (decimal_text value @ c # rest) =
    Some (LiteralTok, decimal_text value, c # rest)"
proof -
  let ?digits = "decimal_text value"
  let ?input = "?digits @ c # rest"
  from decimal_starts_digit[of "value"] obtain head tail where shape: "?digits = head # tail"
    and digit: "lx_digit head" by blast
  have any: "list_all lx_digit ?digits" using decimal_nonempty_digits[of "value"] by blast
  have sep_digit: "\<not> lx_num_char c" and sep_name: "\<not> lx_name_char c"
    using sep by (auto simp: lx_num_char_def lx_name_char_def lx_digit_def lx_name_start_def)
  have subseq: "list_all lx_num_char ?digits" using any by (auto simp: lx_num_char_def list_all_iff)
  have take_digits: "list_all lx_num_char ds \<Longrightarrow>
      lx_span lx_num_char (ds @ c # rest) = (ds,c # rest)" for ds
    using sep_digit by (induction ds; simp add: lx_span_def)
  have span: "lx_span lx_num_char ?input = (?digits,c # rest)"
    by (rule take_digits[OF subseq])
  have suffix: "lx_span lx_name_char (c # rest) = ([],c # rest)"
    using sep_name by (simp add: lx_span_def)
  have not_radix: "take 2 ?input \<notin> set [''0b'', ''0o'', ''0x'']"
    using any sep shape
  proof (cases tail)
    case Nil
    then show ?thesis using sep shape by (auto simp del: decimal_text.simps)
  next
    case (Cons a as)
    then have "lx_digit a" using any shape by (simp del: decimal_text.simps)
    with Cons shape show ?thesis by (auto simp: lx_digit_def del: decimal_text.simps)
  qed
  have decimal: "lx_decimal ?input = Some (?digits,c # rest)"
    unfolding lx_decimal_def span lx_number_suffix_def
    by (simp add: suffix del: decimal_text.simps)
  have number: "lx_numeric ?input = Some (?digits,c # rest)"
    unfolding lx_numeric_def Let_def
    by (simp only: not_radix if_False decimal)
  show ?thesis
    unfolding lx_next_def shape append_Cons
    using number[unfolded shape append_Cons] digit_not_name[OF digit] digit
    by (simp del: lx_numeric_def)
qed

lemma scan_decimal_before_punctuation:
  assumes "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''['' \<or> c = CHR ''.'' \<or> c = CHR ''|''"
  shows "lx_scan (Suc n) (decimal_text value @ c # rest) a st =
    lx_scan n (c # rest) (Atom LiteralTok (decimal_text value) # a) st"
proof -
  from decimal_starts_digit[of "value"] obtain head tail where shape: "decimal_text value = head # tail"
    and digit: "lx_digit head" by blast
  have token: "lx_next (head # tail @ c # rest) = Some (LiteralTok, head # tail, c # rest)"
    using scan_decimal_next[OF assms, of "value" rest, unfolded shape append_Cons] .
  show ?thesis
    unfolding shape append_Cons
    by (subst lx_scan.simps; simp add: digit_not_space[OF digit] token spelling_view_def del: lx_scan.simps)
qed

lemma scan_decimal_before_postfix:
  assumes "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''['' \<or> c = CHR ''.''"
  shows "lx_scan (Suc n) (decimal_text value @ c # rest) a st =
    lx_scan n (c # rest) (Atom LiteralTok (decimal_text value) # a) st"
  by (rule scan_decimal_before_punctuation; use assms in \<open>elim disjE; simp\<close>)

lemma scan_decimal:
  assumes "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  shows "lx_scan (Suc n) (decimal_text value @ c # rest) a st =
    lx_scan n (c # rest) (Atom LiteralTok (decimal_text value) # a) st"
  using scan_decimal_before_postfix assms by blast

lemma read_decimal:
  "read_lit (Atom LiteralTok (decimal_text value)) = Some (LInt (int value) None)"
proof -
  from decimal_starts_digit[of "value"] obtain head tail where shape: "decimal_text value = head # tail"
    and digit: "lx_digit head" by blast
  have "head \<noteq> CHR ''b''" "head \<noteq> CHR ''r''" "head \<noteq> CHR 0x22" "head \<noteq> CHR 0x27"
    using digit by (auto simp: lx_digit_def)
  then show ?thesis
    unfolding read_lit_def read_literal_text_def
    using decode_decimal[of "value"]
    by (simp add: Let_def shape del: decimal_text.simps)
qed

private lemma integer_suffix:
  "integer_type_text t \<noteq> []"
  "lx_starts (Not \<circ> lx_num_char) (integer_type_text t)"
  "list_all lx_name_char (integer_type_text t)"
  "set (integer_type_text t) \<subseteq> set ''0123456789izues''"
  "map_of int_types (integer_type_text t) = Some t"
  "integer_type_text t \<in> set [''u8'',''u16'',''u32'',''u64'',''u128'',''usize'',
                            ''i8'',''i16'',''i32'',''i64'',''i128'',''isize'']"
  by (cases t; simp add: integer_type_text_def int_types_def lx_num_char_def lx_name_char_def
      lx_name_start_def lx_digit_def subset_iff)+

lemma typed_decimal_layout:
  "literal_text (LInt (int n) (Some t)) = decimal_text n @ integer_type_text t"
  by (simp add: integer_text_def optional_text_def del: decimal_text.simps)

private lemma span_before_suffix:
  assumes "list_all p xs" "lx_starts (Not \<circ> p) ys"
  shows "lx_span p (xs @ ys) = (xs,ys)"
  using assms by (induction xs; cases ys; simp_all add: lx_span_def)

private lemma typed_decimal_span:
  "lx_span lx_num_char (decimal_text n @ integer_type_text t @ rest) =
    (decimal_text n,integer_type_text t @ rest)"
proof -
  have items: "list_all lx_num_char (decimal_text n)"
    using decimal_nonempty_digits[of n] by (auto simp: list_all_iff lx_num_char_def)
  have start: "lx_starts (Not \<circ> lx_num_char) (integer_type_text t @ rest)"
    using integer_suffix(2)[of t] by (cases "integer_type_text t") simp_all
  show ?thesis by (rule span_before_suffix[OF items start])
qed

private lemma typed_decimal_no_radix:
  "take 2 (decimal_text n @ integer_type_text t @ rest) \<notin> set [''0b'', ''0o'', ''0x'']"
proof -
  let ?digits = "decimal_text n"
  let ?tail = "integer_type_text t"
  have members: "set (?digits @ ?tail) \<subseteq> set ''0123456789izues''"
  proof -
    have all_digits: "list_all lx_digit ?digits" using decimal_nonempty_digits[of n] by (rule conjunct2)
    have digits: "set ?digits \<subseteq> set ''0123456789''"
      using all_digits unfolding list_all_iff lx_digit_def subset_iff by blast
    have "set ''0123456789'' \<subseteq> set ''0123456789izues''" by eval
    with digits have "set ?digits \<subseteq> set ''0123456789izues''" by (rule subset_trans)
    then show ?thesis using integer_suffix(4)[of t]
      by (simp only: set_append Un_subset_iff)
  qed
  have seen: "set (take 2 (?digits @ ?tail)) \<subseteq> set ''0123456789izues''"
    using set_take_subset[of 2 "?digits @ ?tail"] members by (rule subset_trans)
  have not_radix: "CHR ''b'' \<notin> set ''0123456789izues''" "CHR ''o'' \<notin> set ''0123456789izues''"
    "CHR ''x'' \<notin> set ''0123456789izues''" by eval+
  have impossible: "take 2 (?digits @ ?tail @ rest) \<noteq> [CHR ''0'', c]"
      if excluded: "c \<notin> set ''0123456789izues''" and "2 \<le> length (?digits @ ?tail)" for c
  proof
    assume eq: "take 2 (?digits @ ?tail @ rest) = [CHR ''0'', c]"
    have diff: "2 - length (?digits @ ?tail) = 0" using that(2) by arith
    have "take 2 ((?digits @ ?tail) @ rest) = take 2 (?digits @ ?tail)"
      by (simp only: take_append diff take_0 append_Nil2)
    then have take: "take 2 (?digits @ ?tail) = [CHR ''0'', c]" using eq by (simp only: append_assoc)
    have "c \<in> set (take 2 (?digits @ ?tail))" unfolding take by simp
    then show False using seen excluded by blast
  qed
  have enough: "2 \<le> length (?digits @ ?tail)"
    using decimal_nonempty_digits[of n] integer_suffix(1)[of t]
    by (cases ?digits; cases ?tail; simp del: decimal_text.simps)
  show ?thesis using impossible[OF not_radix(1) enough] impossible[OF not_radix(2) enough]
      impossible[OF not_radix(3) enough]
    by (simp only: list.set empty_iff insert_iff; blast)
qed

lemma read_printed_typed_decimal:
  "read_lit (Atom LiteralTok (literal_text (LInt (int n) (Some t)))) = Some (LInt (int n) (Some t))"
proof -
  let ?text = "decimal_text n @ integer_type_text t"
  let ?digits = "decimal_text n"
  let ?digit = "\<lambda>c. c \<in> set ''0123456789''"
  from decimal_starts_digit[of n] obtain c cs where number: "?digits = c # cs" and digit: "lx_digit c" by blast
  have not_num: "\<not> lx_digit (CHR ''b'')" "\<not> lx_digit (CHR ''r'')"
    "\<not> lx_digit (CHR 0x22)" "\<not> lx_digit (CHR 0x27)" by eval+
  have flags: "c \<noteq> CHR ''b''" "c \<noteq> CHR ''r''" "c \<noteq> CHR 0x22" "c \<noteq> CHR 0x27"
    using digit not_num by blast+
  have allowed: "take 10 ''0123456789abcdef'' = ''0123456789''" by eval
  have radix: "(10::nat) \<noteq> 16" by simp
  have no: "take 2 ?text \<noteq> ''0x''" "take 2 ?text \<noteq> ''0o''" "take 2 ?text \<noteq> ''0b''"
    using typed_decimal_no_radix[of n t "[]"] by (simp_all del: decimal_text.simps)
  have span: "lx_span (\<lambda>x. ?digit x \<or> x = CHR ''_'') ?text = (?digits,integer_type_text t)"
    using typed_decimal_span[of n t "[]", unfolded lx_num_char_def lx_digit_def append_Nil2] .
  have all_digits: "list_all ?digit ?digits" and nonempty: "?digits \<noteq> []"
    using decimal_nonempty_digits[of n, unfolded lx_digit_def] by blast+
  have keep: "filter ?digit ?digits = ?digits"
    using all_digits by (simp only: filter_id_conv list_all_iff)
  have some: "list_ex ?digit ?digits"
    using all_digits nonempty by (cases ?digits; simp only: list_all_simps list_ex_simps simp_thms)
  have decoded: "decode_integer ?text = Some (int n, Some t)"
    unfolding decode_integer_def
    by (simp only: Let_def no if_False if_True simp_thms allowed radix span prod.case keep some
        decimal_value integer_suffix(1,5) option.map not_False_eq_True)
  have first: "?text = c # cs @ integer_type_text t" unfolding number append_Cons by (rule refl)
  have bytes: "take 1 ?text \<noteq> ''b''" unfolding first using flags(1) by simp
  have quote: "\<not> (c = CHR 0x22 \<or> c = CHR 0x27)" using flags(3,4) by blast
  note body = bytes[unfolded first] decoded[unfolded first]
  show ?thesis unfolding typed_decimal_layout read_lit_def read_literal_text_def first
    by (simp only: lexeme.case lex_kind.case Let_def if_not_P[OF body(1)] body(2) list.case
        if_not_P[OF quote] if_not_P[OF flags(2)] option.map prod.case)
qed

lemma scan_printed_typed_decimal:
  assumes boundary: "\<not> lx_name_char c"
  shows "lx_scan (Suc k) (literal_text (LInt (int n) (Some t)) @ c # rest) a st =
      lx_scan k (c # rest) (Atom LiteralTok (literal_text (LInt (int n) (Some t))) # a) st"
proof -
  let ?digits = "decimal_text n"
  let ?suffix = "integer_type_text t"
  let ?text = "?digits @ ?suffix"
  let ?input = "?text @ c # rest"
  from decimal_starts_digit[of n] obtain h hs where hs: "?digits = h # hs" and h: "lx_digit h" by blast
  have suffix: "lx_span lx_name_char (?suffix @ c # rest) = (?suffix,c # rest)"
    by (rule span_before_suffix[OF integer_suffix(3)]; simp add: boundary)
  have span: "lx_span lx_num_char ?input = (?digits,?suffix @ c # rest)"
    using typed_decimal_span[of n t "c # rest"] by (simp only: append_assoc)
  have valid: "lx_number_suffix False (?digits,?suffix @ c # rest) = Some (?text,c # rest)"
    unfolding lx_number_suffix_def Let_def prod.case suffix
    using integer_suffix(6)[of t] by (simp del: decimal_text.simps)
  have decimal: "lx_decimal ?input = Some (?text,c # rest)"
    unfolding lx_decimal_def span by (rule valid)
  have numeric: "lx_numeric ?input = Some (?text,c # rest)"
    unfolding lx_numeric_def Let_def
    using typed_decimal_no_radix[of n t "c # rest"] decimal
    by (simp only: append_assoc if_False)
  have token: "lx_next ?input = Some (LiteralTok,?text,c # rest)"
    unfolding lx_next_def hs append_Cons
    using numeric[unfolded hs append_Cons] h digit_not_name[OF h] by (simp del: lx_numeric_def)
  show ?thesis unfolding typed_decimal_layout hs append_Cons
    using token[unfolded hs append_Cons]
    by (subst lx_scan.simps; simp add: digit_not_space[OF h] spelling_view_def del: lx_scan.simps)
qed

end

end
