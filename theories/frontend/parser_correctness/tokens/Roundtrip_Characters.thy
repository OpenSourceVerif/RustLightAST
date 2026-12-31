theory Roundtrip_Characters
  imports RustLight_Syntax.Parser RustLight_Syntax.Printer
begin

context begin

private abbreviation apo where "apo \<equiv> CHR 0x27"
private abbreviation slash where "slash \<equiv> CHR 0x5C"

private datatype ascii_piece = RawAscii char | ShortAscii char | HexAscii char char

private fun ascii_piece_text where
  "ascii_piece_text (RawAscii c) = [c]"
| "ascii_piece_text (ShortAscii c) = [slash,c]"
| "ascii_piece_text (HexAscii h l) = [slash,CHR ''x'',h,l]"

private fun ascii_piece_valid where
  "ascii_piece_valid (RawAscii c) = (c \<noteq> apo \<and> c \<noteq> slash \<and> lx_char_body False [c])"
| "ascii_piece_valid (ShortAscii c) = (c \<in> set [apo,CHR 0x22,slash,CHR ''n'',CHR ''r'',CHR ''t'',CHR ''0''])"
| "ascii_piece_valid (HexAscii h l) = (lx_hex h \<and> lx_hex l \<and> h \<in> set ''01234567'' \<and>
      h \<noteq> apo \<and> h \<noteq> slash \<and> l \<noteq> apo \<and> l \<noteq> slash)"

private fun ascii_piece_of_chars where
  "ascii_piece_of_chars [a] = RawAscii a"
| "ascii_piece_of_chars [_,b] = ShortAscii b"
| "ascii_piece_of_chars [_,_,a,b] = HexAscii a b"
| "ascii_piece_of_chars _ = RawAscii apo"

private lemma print_ascii_char_checked:
  assumes "of_char c < (128::nat)"
  obtains piece where "ascii_piece_valid piece" "ascii_piece_text piece = escaped_char False apo c"
    "read_literal_text (apo # ascii_piece_text piece @ [apo]) = Some (LChar (of_char c))"
proof -
  let ?chars = "escaped_char False apo c"
  let ?piece = "ascii_piece_of_chars ?chars"
  let ?P = "\<lambda>c. let chunk = escaped_char False apo c; piece = ascii_piece_of_chars chunk in
      of_char c < (128::nat) \<longrightarrow>
      ascii_piece_valid piece \<and> ascii_piece_text piece = chunk \<and>
      read_literal_text (apo # ascii_piece_text piece @ [apo]) = Some (LChar (of_char c))"
  have "list_all ?P (Enum.enum :: char list)" by eval
  then have "?P c" by (simp add: list_all_iff UNIV_enum[symmetric])
  from this assms show thesis by (intro that[of ?piece]; simp add: Let_def)
qed

private lemma ascii_piece_quote_scan:
  assumes "ascii_piece_valid piece"
  shows "lx_quoted False apo (ascii_piece_text piece @ apo # rest) =
      Some (ascii_piece_text piece @ [apo],rest)"
    and "lx_char_body False (ascii_piece_text piece)"
proof -
  have paired: "lx_quoted False apo (ascii_piece_text piece @ apo # rest) =
      Some (ascii_piece_text piece @ [apo],rest) \<and> lx_char_body False (ascii_piece_text piece)"
    using assms
  proof (cases piece)
    case (RawAscii c)
    then show ?thesis using assms by (simp add: lx_prepend_def)
  next
    case (ShortAscii c)
    have good: "ascii_piece_valid (ShortAscii c)" using assms unfolding ShortAscii .
    have scan: "lx_escape False apo (c # tail) = Some ([c],tail)" for tail
      using good by (simp add: lx_escape_def)
    show ?thesis unfolding ShortAscii using scan[of "apo # rest"] scan[of "[]"]
      by (simp add: lx_prepend_def lx_char_body_def)
  next
    case (HexAscii h l)
    have good: "ascii_piece_valid (HexAscii h l)" using assms unfolding HexAscii .
    have scan: "lx_escape False apo (CHR ''x'' # h # l # tail) = Some ([CHR ''x'',h,l],tail)" for tail
      using good by (simp add: lx_escape_def Let_def)
    show ?thesis unfolding HexAscii using good scan[of "apo # rest"] scan[of "[]"]
      by (simp add: lx_prepend_def lx_char_body_def)
  qed
  then show "lx_quoted False apo (ascii_piece_text piece @ apo # rest) =
      Some (ascii_piece_text piece @ [apo],rest)" and "lx_char_body False (ascii_piece_text piece)" by simp_all
qed

private lemma ascii_piece_apo_scan:
  assumes piece: "ascii_piece_valid piece" and boundary: "\<not> lx_name_start sep"
  shows "lx_apo (ascii_piece_text piece @ apo # sep # rest) =
    Some (LiteralTok,(apo # ascii_piece_text piece @ [apo],sep # rest))"
proof -
  let ?cs = "ascii_piece_text piece"
  have scan: "lx_char_literal False (?cs @ apo # sep # rest) =
       Some (apo # ?cs @ [apo],sep # rest)"
    by (simp only: lx_char_literal_def ascii_piece_quote_scan(1)[OF piece] option.case prod.case
        butlast_snoc ascii_piece_quote_scan(2)[OF piece] if_True lx_no_suffix_def snd_conv
        lx_starts.simps if_not_P[OF boundary])
  show ?thesis
  proof (cases piece)
    case (RawAscii c)
    note atom = scan[unfolded RawAscii ascii_piece_text.simps append_Cons append_Nil]
    have good: "lx_char_body False [c]" using piece unfolding RawAscii by simp
    show ?thesis
    proof (cases "lx_name_start c")
      case False
      show ?thesis unfolding RawAscii lx_apo_def ascii_piece_text.simps append_Cons append_Nil
        by (simp only: lx_starts.simps if_not_P[OF False] atom option.map)
    next
      case True
      have name: "lx_name_char c" using True by (simp add: lx_name_char_def)
      have stop: "\<not> lx_name_char apo" by eval
      have span: "lx_span lx_name_char (c # apo # sep # rest) = ([c],apo # sep # rest)"
        by (simp add: lx_span_def name stop)
      show ?thesis unfolding RawAscii
        using span good True boundary by (simp add: lx_apo_def Let_def lx_no_suffix_def)
    qed
  next
    case (ShortAscii c)
    have stop: "\<not> lx_name_start slash" by eval
    show ?thesis unfolding ShortAscii using scan[unfolded ShortAscii]
      by (simp only: ascii_piece_text.simps append_Cons append_Nil lx_apo_def
          lx_starts.simps if_not_P[OF stop] option.map)
  next
    case (HexAscii h l)
    have stop: "\<not> lx_name_start slash" by eval
    show ?thesis unfolding HexAscii using scan[unfolded HexAscii]
      by (simp only: ascii_piece_text.simps append_Cons append_Nil lx_apo_def
          lx_starts.simps if_not_P[OF stop] option.map)
  qed
qed

private lemma byte_to_source_char:
  "char_of_byte (byte_of_char c) = c"
  by (simp add: char_of_byte_def byte_of_char_def unat_of_nat)

lemma read_printed_ascii_character:
  assumes "n < 128"
  shows "read_lit (Atom LiteralTok (literal_text (LChar n))) = Some (LChar n)"
proof -
  have code: "of_char (char_of n) = n" using assms by simp
  have lower: "of_char (char_of n) < (128::nat)" using code assms by simp
  from print_ascii_char_checked[OF lower] obtain piece where same: "ascii_piece_text piece = escaped_char False apo (char_of n)"
    and read: "read_literal_text (apo # ascii_piece_text piece @ [apo]) = Some (LChar n)" unfolding code by blast
  show ?thesis using assms read same
    by (simp add: read_lit_def quoted_bytes_def source_chars_def byte_to_source_char)
qed

lemma lex_printed_ascii_character:
  assumes ascii: "n < 128" and boundary: "\<not> lx_name_start sep"
  shows "lx_next (literal_text (LChar n) @ sep # rest) =
      Some (LiteralTok,(literal_text (LChar n),sep # rest))"
proof -
  have code: "of_char (char_of n) = n" using ascii by simp
  have lower: "of_char (char_of n) < (128::nat)" using code ascii by simp
  from print_ascii_char_checked[OF lower] obtain piece where piece: "ascii_piece_valid piece"
    and same: "ascii_piece_text piece = escaped_char False apo (char_of n)" by blast
  have literal: "literal_text (LChar n) = apo # ascii_piece_text piece @ [apo]"
    using ascii same by (simp add: quoted_bytes_def source_chars_def byte_to_source_char)
  show ?thesis unfolding literal append_Cons
    using ascii_piece_apo_scan[OF piece boundary]
    by (simp add: lx_next_def lx_name_start_def lx_digit_def)
qed

definition unicode_scalar where
  "unicode_scalar n = (n < 1114112 \<and> (n < 55296 \<or> n > 57343))"

private lemma utf8_continuation_facts:
  fixes n :: nat
  shows "128 \<le> 128 + n mod 64" "128 + n mod 64 < 192"
    "of_char (char_of (128 + n mod 64)) = 128 + n mod 64"
    "(128 + n mod 64) - 128 = n mod 64"
  using mod_less_divisor[of "64 :: nat" n] by simp_all

private lemma utf8_two_bytes:
  fixes n :: nat
  assumes "128 \<le> n" "n < 2048"
  shows "192 \<le> 192 + n div 64" "192 + n div 64 < 224"
    "of_char (char_of (192 + n div 64)) = 192 + n div 64"
    "(192 + n div 64) - 192 = n div 64"
proof -
  have dividend: "n < 32 * 64" using assms(2) by simp
  have range: "n div 64 < 32" using dividend by (simp add: div_less_iff_less_mult)
  show "192 \<le> 192 + n div 64" by simp
  show "192 + n div 64 < 224" using range by simp
  then have "192 + n div 64 < 256" by arith
  then show "of_char (char_of (192 + n div 64)) = 192 + n div 64" by simp
  show "192 + n div 64 - 192 = n div 64" by (simp add: add.commute)
qed

private lemma utf8_three_bytes:
  fixes n :: nat
  assumes "2048 \<le> n" "n < 65536"
  shows "224 \<le> 224 + n div 4096" "224 + n div 4096 < 240"
    "of_char (char_of (224 + n div 4096)) = 224 + n div 4096"
    "(224 + n div 4096) - 224 = n div 4096"
proof -
  have dividend: "n < 16 * 4096" using assms(2) by simp
  have range: "n div 4096 < 16" using dividend by (simp add: div_less_iff_less_mult)
  show "224 \<le> 224 + n div 4096" by simp
  show "224 + n div 4096 < 240" using range by simp
  then have "224 + n div 4096 < 256" by arith
  then show "of_char (char_of (224 + n div 4096)) = 224 + n div 4096" by simp
  show "224 + n div 4096 - 224 = n div 4096" by (simp add: add.commute)
qed

private lemma utf8_four_bytes:
  fixes n :: nat
  assumes "65536 \<le> n" "n < 1114112"
  shows "240 \<le> 240 + n div 262144" "240 + n div 262144 < 248"
    "of_char (char_of (240 + n div 262144)) = 240 + n div 262144"
    "(240 + n div 262144) - 240 = n div 262144"
proof -
  have dividend: "n < 8 * 262144" using assms(2) by simp
  have range: "n div 262144 < 8" using dividend by (simp add: div_less_iff_less_mult)
  show "240 \<le> 240 + n div 262144" by simp
  show "240 + n div 262144 < 248" using range by simp
  then have "240 + n div 262144 < 256" by arith
  then show "of_char (char_of (240 + n div 262144)) = 240 + n div 262144" by simp
  show "240 + n div 262144 - 240 = n div 262144" by (simp add: add.commute)
qed

private lemma utf8_two_reassemble:
  "(64::nat) * (n div 64) + n mod 64 = n"
  using div_mult_mod_eq[of n "64 :: nat"] by (simp add: mult.commute)

private lemma utf8_three_reassemble:
  "64 * (64 * (n div 4096) + n div 64 mod 64) + n mod 64 = (n::nat)"
proof -
  have digit: "(n div 64) div 64 = n div 4096" by (simp add: div_mult2_eq)
  show ?thesis unfolding digit[symmetric] by (simp only: utf8_two_reassemble)
qed

private lemma utf8_four_reassemble:
  "64 * (64 * (64 * (n div 262144) + n div 4096 mod 64) + n div 64 mod 64) + n mod 64 = (n::nat)"
proof -
  have digit: "(n div 4096) div 64 = n div 262144" by (simp add: div_mult2_eq)
  show ?thesis unfolding digit[symmetric] by (simp only: utf8_two_reassemble utf8_three_reassemble)
qed

private lemma utf8_three_flat:
  "4096 * (n div 4096) + 64 * (n div 64 mod 64) + n mod 64 = (n::nat)"
  using utf8_three_reassemble[of n] by (simp add: algebra_simps)

private lemma utf8_four_flat:
  "262144 * (n div 262144) + 4096 * (n div 4096 mod 64) + 64 * (n div 64 mod 64) + n mod 64 = (n::nat)"
  using utf8_four_reassemble[of n] by (simp add: algebra_simps)

lemma utf8_scalar_generated:
  assumes "unicode_scalar n"
  shows "utf8_scalar (utf8_chars n) = Some n"
proof -
  have valid: "n < 1114112" "n < 55296 \<or> n > 57343"
    using assms unfolding unicode_scalar_def by auto
  consider (ASCII) "n < 128" | (Two) "128 \<le> n" "n < 2048" |
    (Three) "2048 \<le> n" "n < 65536" | (Four) "65536 \<le> n" by arith
  then show ?thesis
  proof cases
    case ASCII
    have code: "of_char (char_of n) = n" using ASCII by simp
    show ?thesis using valid ASCII
      by (simp add: utf8_scalar_def utf8_chars_def Let_def code)
  next
    case Two
    let ?first = "192 + n div 64"
    have lower: "192 \<le> ?first" and upper: "?first < 224"
      using utf8_two_bytes(1,2)[OF Two] by simp_all
    have code: "of_char (char_of ?first) = ?first" and off: "?first - 192 = n div 64"
      using utf8_two_bytes(3,4)[OF Two] by simp_all
    have size: "\<not> n < 128" using Two by simp
    have small: "\<not> ?first < 128" using lower by arith
    have flags: "192 \<le> ?first \<and> ?first < 224" by (rule conjI[OF lower upper])
    show ?thesis using valid Two
      by (simp add: utf8_scalar_def utf8_chars_def Let_def size code small flags off
          utf8_continuation_facts utf8_two_reassemble)
  next
    case Three
    let ?first = "224 + n div 4096"
    have lower: "224 \<le> ?first" and upper: "?first < 240"
      using utf8_three_bytes(1,2)[OF Three] by simp_all
    have code: "of_char (char_of ?first) = ?first" and off: "?first - 224 = n div 4096"
      using utf8_three_bytes(3,4)[OF Three] by simp_all
    have size: "\<not> n < 128" "\<not> n < 2048" using Three by arith+
    have small: "\<not> ?first < 128" using lower by arith
    have not_two: "\<not> (192 \<le> ?first \<and> ?first < 224)" using lower by arith
    have flags: "224 \<le> ?first \<and> ?first < 240" by (rule conjI[OF lower upper])
    show ?thesis using valid Three
      by (simp add: utf8_scalar_def utf8_chars_def Let_def size code small not_two flags off
          utf8_continuation_facts utf8_three_flat)
  next
    case Four
    let ?first = "240 + n div 262144"
    have lower: "240 \<le> ?first" and upper: "?first < 248"
      using utf8_four_bytes(1,2)[OF Four valid(1)] by simp_all
    have code: "of_char (char_of ?first) = ?first" and off: "?first - 240 = n div 262144"
      using utf8_four_bytes(3,4)[OF Four valid(1)] by simp_all
    have size: "\<not> n < 128" "\<not> n < 2048" "\<not> n < 65536" using Four by arith+
    have small: "\<not> ?first < 128" using lower by arith
    have not_two: "\<not> (192 \<le> ?first \<and> ?first < 224)" using lower by arith
    have not_three: "\<not> (224 \<le> ?first \<and> ?first < 240)" using lower by arith
    have flags: "240 \<le> ?first \<and> ?first < 248" by (rule conjI[OF lower upper])
    show ?thesis using valid Four
      by (simp add: utf8_scalar_def utf8_chars_def Let_def size code small not_two not_three flags off
          utf8_continuation_facts utf8_four_flat)
  qed
qed


private fun hexadecimal_values :: "nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "hexadecimal_values 0 n = []"
| "hexadecimal_values (Suc digits) n = hexadecimal_values digits (n div 16) @ [n mod 16]"

private abbreviation hex_digit where
  "hex_digit i \<equiv> ''0123456789abcdef'' ! i"

private abbreviation hex_fold where
  "hex_fold \<equiv> foldl (\<lambda>v c. 16 * v + lx_hex_value c) 0"

private definition unicode_hex where
  "unicode_hex n = dropWhile ((=) (CHR ''0'')) (map hex_digit (hexadecimal_values 6 n))"

private lemma hexadecimal_values_facts:
  "length (hexadecimal_values width n) = width"
  "list_all (\<lambda>d. d < 16) (hexadecimal_values width n)"
  by (induction width arbitrary: n; simp add: list_all_append)+

private lemma hexadecimal_value_of_digit:
  assumes "i < 16"
  shows "lx_hex (hex_digit i)" "lx_hex_value (hex_digit i) = i"
    "hex_digit i \<noteq> CHR 0x27" "hex_digit i \<noteq> CHR 0x5C"
proof -
  let ?P = "\<lambda>i. lx_hex (hex_digit i) \<and> lx_hex_value (hex_digit i) = i \<and>
      hex_digit i \<noteq> CHR 0x27 \<and> hex_digit i \<noteq> CHR 0x5C"
  have checked: "list_all ?P [0..<16]" by eval
  have "i \<in> set [0..<16]" using assms by simp
  from checked this have "?P i" unfolding list_all_iff by blast
  then show "lx_hex (hex_digit i)" "lx_hex_value (hex_digit i) = i"
    "hex_digit i \<noteq> CHR 0x27" "hex_digit i \<noteq> CHR 0x5C" by auto
qed

private lemma hexadecimal_fold:
  assumes "n < 16 ^ width"
  shows "hex_fold (map hex_digit (hexadecimal_values width n)) = n"
  using assms
proof (induction width arbitrary: n)
  case 0
  then show ?case by simp
next
  case (Suc width)
  have bound: "n div 16 < 16 ^ width" using Suc.prems by (simp add: div_less_iff_less_mult)
  have digit: "lx_hex_value (hex_digit (n mod 16)) = n mod 16"
    by (rule hexadecimal_value_of_digit(2); simp)
  have join: "16 * (n div 16) + n mod 16 = n" using div_mult_mod_eq[of n "16 :: nat"]
    by (simp add: mult.commute)
  show ?case by (simp only: hexadecimal_values.simps map_append foldl_append list.map foldl_Cons
       foldl_Nil Suc.IH[OF bound] digit join)
qed

private lemma fold_after_leading_zeroes:
  "hex_fold (dropWhile ((=) (CHR ''0'')) cs) = hex_fold cs"
proof (induction cs)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  have zero: "lx_hex_value (CHR ''0'') = 0" by eval
  show ?case using Cons.IH by (cases "c = CHR ''0''"; simp add: zero)
qed

private lemma unicode_hex_facts:
  assumes large: "128 \<le> n" and range: "unicode_scalar n"
  shows "unicode_hex n \<noteq> []" "length (unicode_hex n) \<le> 6"
    "list_all lx_hex (unicode_hex n)" "hex_fold (unicode_hex n) = n"
    "list_all (\<lambda>c. c \<noteq> CHR 0x27 \<and> c \<noteq> CHR 0x5C) (unicode_hex n)"
proof -
  let ?all = "map hex_digit (hexadecimal_values 6 n)"
  have bound: "n < 16 ^ 6" using range unfolding unicode_scalar_def by simp
  have sum: "hex_fold (unicode_hex n) = n"
    unfolding unicode_hex_def fold_after_leading_zeroes by (rule hexadecimal_fold[OF bound])
  show "hex_fold (unicode_hex n) = n" by (rule sum)
  show "unicode_hex n \<noteq> []" using sum large by (cases "unicode_hex n"; auto)
  have subset: "set (unicode_hex n) \<subseteq> set ?all"
    unfolding unicode_hex_def by (rule set_dropWhileD[THEN subsetI])
  have valid: "list_all (\<lambda>c. lx_hex c \<and> c \<noteq> CHR 0x27 \<and> c \<noteq> CHR 0x5C) ?all"
    unfolding list_all_iff
  proof (intro ballI)
    fix c assume "c \<in> set ?all"
    then obtain i where i: "i \<in> set (hexadecimal_values 6 n)" "c = hex_digit i" by auto
    have sized: "i < 16" using i(1) hexadecimal_values_facts(2)[of 6 n]
      unfolding list_all_iff by blast
    show "lx_hex c \<and> c \<noteq> CHR 0x27 \<and> c \<noteq> CHR 0x5C"
      unfolding i(2) using hexadecimal_value_of_digit[OF sized] by blast
  qed
  show "list_all lx_hex (unicode_hex n)"
    "list_all (\<lambda>c. c \<noteq> CHR 0x27 \<and> c \<noteq> CHR 0x5C) (unicode_hex n)"
    using valid subset unfolding list_all_iff by blast+
  have "length (unicode_hex n) \<le> length ?all"
    unfolding unicode_hex_def by (rule length_dropWhile_le)
  then show "length (unicode_hex n) \<le> 6" by (simp add: hexadecimal_values_facts)
qed

private lemma unicode_hex_layout:
  "hexadecimal_values 6 n = map (\<lambda>i. n div (16 ^ i) mod 16) [5,4,3,2,1,0]"
proof -
  have six: "(6::nat) = Suc (Suc (Suc (Suc (Suc (Suc 0)))))" by simp
  show ?thesis unfolding six hexadecimal_values.simps
    by (simp add: div_mult2_eq[symmetric])
qed

lemma unicode_literal_layout:
  assumes "128 \<le> n"
  shows "literal_text (LChar n) =
    [CHR 0x27,CHR 0x5C] @ ''u{'' @ unicode_hex n @ [CHR ''}'',CHR 0x27]"
  using assms unfolding unicode_hex_def unicode_hex_layout
  by (simp add: map_map comp_def Let_def)


private lemma hex_scan_delimited:
  assumes "list_all lx_hex digits"
  shows "lx_span (\<lambda>d. lx_hex d \<or> d = CHR ''_'') (digits @ CHR ''}'' # rest) =
    (digits, CHR ''}'' # rest)"
proof -
  have brace: "\<not> lx_hex (CHR ''}'')" by eval
  show ?thesis using assms
    by (induction digits; auto simp: lx_span_def brace)
qed

private lemma filter_lexed_hex:
  "list_all lx_hex digits \<Longrightarrow> filter lx_hex digits = digits"
  by (induction digits; simp)

private lemma lx_unicode_escape:
  assumes large: "128 \<le> n" and range: "unicode_scalar n"
  shows "lx_escape False q (''u{'' @ unicode_hex n @ CHR ''}'' # rest) =
    Some (''u{'' @ unicode_hex n @ [CHR ''}''],rest)"
proof -
  let ?ds = "unicode_hex n"
  have data: "?ds \<noteq> []" "length ?ds \<le> 6" "list_all lx_hex ?ds" "hex_fold ?ds = n"
    by (rule unicode_hex_facts[OF assms])+
  have start: "lx_starts lx_hex ?ds" using data(1,3) by (cases ?ds; simp)
  have span: "lx_span (\<lambda>d. lx_hex d \<or> d = CHR ''_'') (?ds @ CHR ''}'' # rest) =
      (?ds,CHR ''}'' # rest)" by (rule hex_scan_delimited[OF data(3)])
  have scalar: "lx_scalar_escape ?ds" using range data(4)
    by (simp add: lx_scalar_escape_def Let_def unicode_scalar_def filter_lexed_hex[OF data(3)] mult.commute)
  show ?thesis using span start data(2) scalar
    by (simp add: lx_escape_def Let_def filter_lexed_hex[OF data(3)] mult.commute)
qed

private lemma raw_unicode_body_scan:
  assumes "list_all (\<lambda>c. c \<noteq> CHR 0x27 \<and> c \<noteq> CHR 0x5C) body"
  shows "lx_quoted False (CHR 0x27) (body @ CHR 0x27 # tail) =
    Some (body @ [CHR 0x27],tail)"
  using assms by (induction body; simp add: lx_prepend_def)

private lemma unicode_quoted_atom:
  assumes large: "128 \<le> n" and range: "unicode_scalar n" and boundary: "\<not> lx_name_start c"
  shows "lx_next (literal_text (LChar n) @ c # rest) =
    Some (LiteralTok,(literal_text (LChar n),c # rest))"
proof -
  let ?body = "CHR ''{'' # unicode_hex n @ [CHR ''}'']"
  let ?raw = "CHR 0x5C # CHR ''u'' # ?body"
  have chars: "list_all (\<lambda>c. c \<noteq> CHR 0x27 \<and> c \<noteq> CHR 0x5C) ?body"
    using unicode_hex_facts(5)[OF large range] by (simp add: list_all_append)
  have quoted: "lx_quoted False (CHR 0x27) (?raw @ CHR 0x27 # c # rest) =
      Some (?raw @ [CHR 0x27],c # rest)"
    using lx_unicode_escape[OF large range, of "CHR 0x27" "CHR 0x27 # c # rest"]
      raw_unicode_body_scan[OF chars, of "c # rest"]
    by (simp add: lx_prepend_def)
  have body: "lx_char_body False ?raw"
    using lx_unicode_escape[OF large range, of "CHR 0x27" "[]"]
    by (simp add: lx_char_body_def)
  have atom: "lx_char_literal False (?raw @ CHR 0x27 # c # rest) =
      Some (CHR 0x27 # ?raw @ [CHR 0x27],c # rest)"
    by (simp only: lx_char_literal_def quoted option.case prod.case butlast_snoc body if_True
        lx_no_suffix_def snd_conv lx_starts.simps if_not_P[OF boundary])
  show ?thesis unfolding unicode_literal_layout[OF large]
    using atom by (simp add: lx_next_def lx_apo_def lx_name_start_def lx_digit_def)
qed

private lemma unicode_no_physical_cr:
  assumes "list_all lx_hex ds"
  shows "CHR 0x0D \<notin> set ds"
proof -
  have "\<not> lx_hex (CHR 0x0D)" by eval
  with assms show ?thesis unfolding list_all_iff by blast
qed

private lemma preserve_literal_line_endings:
  "CHR 0x0D \<notin> set cs \<Longrightarrow> literal_line_endings cs = cs"
  by (induction cs rule: literal_line_endings.induct; auto)

lemma read_printed_unicode_char:
  assumes large: "128 \<le> n" and range: "unicode_scalar n"
  shows "read_lit (Atom LiteralTok (literal_text (LChar n))) = Some (LChar n)"
proof -
  let ?ds = "unicode_hex n"
  let ?raw = "CHR 0x5C # ''u{'' @ ?ds @ [CHR ''}'']"
  have layout: "literal_text (LChar n) = CHR 0x27 # ?raw @ [CHR 0x27]"
    using unicode_literal_layout[OF large] by (simp del: literal_text.simps)
  have lexed: "list_all lx_hex ?ds" and sum: "hex_fold ?ds = n"
    using unicode_hex_facts[OF large range] by simp_all
  have cr: "literal_line_endings ?raw = ?raw"
    by (rule preserve_literal_line_endings; use unicode_no_physical_cr[OF lexed] in simp)
  have digits: "filter lx_hex (''u{'' @ ?ds @ [CHR ''}'']) = ?ds"
    by (simp add: filter_lexed_hex[OF lexed] lx_hex_def lx_digit_def)
  have escape: "lx_escape False (CHR 0x22) (''u{'' @ ?ds @ [CHR ''}'']) =
      Some (''u{'' @ ?ds @ [CHR ''}''], [])"
    using lx_unicode_escape[OF large range, of "CHR 0x22" "[]"] by simp
  have not_short: "\<not> length (''u{'' @ ?ds @ [CHR ''}'']) \<le> 3"
    using unicode_hex_facts(1)[OF large range] by (cases ?ds; simp_all)
  have empty: "escaped_chars k False [] = Some []" for k by (cases k; simp)
  have content: "escaped_chars (Suc k) False ?raw = Some (utf8_chars n)" for k
    using escape digits sum not_short
    by (cases ?ds; cases "tl ?ds"; simp add: empty Let_def del: utf8_chars_def)
  have lines: "literal_line_endings (CHR 0x5C # CHR ''u'' # CHR ''{'' # ?ds @ [CHR ''}'']) =
      CHR 0x5C # CHR ''u'' # CHR ''{'' # ?ds @ [CHR ''}'']"
    using cr by (simp del: literal_line_endings.simps)
  have trim: "butlast (?ds @ [CHR ''}'',CHR 0x27]) = ?ds @ [CHR ''}'']"
    using butlast_snoc[of "?ds @ [CHR ''}'']" "CHR 0x27"] by simp
  show ?thesis unfolding layout read_lit_def lexeme.case lex_kind.case
    using content utf8_scalar_generated[OF range]
    by (simp add: lines trim read_literal_text_def Let_def del: escaped_chars.simps literal_line_endings.simps)
qed


lemma decoded_char_is_scalar:
  assumes "utf8_scalar s = Some n"
  shows "unicode_scalar n"
  using assms unfolding utf8_scalar_def unicode_scalar_def Let_def
  by (auto split: list.splits if_splits prod.splits)

private lemma source_character_literal_is_scalar:
  assumes "read_literal_text s = Some (LChar n)"
  shows "unicode_scalar n"
proof -
  have strings: "string_lit bytes chars \<noteq> LChar n" for bytes chars
    by (cases bytes; simp add: string_lit_def)
  have bytes: "(case chars of [c] \<Rightarrow> Some (LByte (byte_of_char c)) | _ \<Rightarrow> None)
      \<noteq> Some (LChar n)" for chars
    by (cases chars; simp split: list.splits)
  show ?thesis using assms unfolding read_literal_text_def Let_def
    by (auto simp: strings bytes Option.bind_eq_Some_conv map_option_eq_Some
        split: if_splits list.splits prod.splits dest: decoded_char_is_scalar; metis bytes)
qed

lemma read_character_literal_is_scalar:
  "read_lit tok = Some (LChar n) \<Longrightarrow> unicode_scalar n"
  by (cases tok; auto simp: read_lit_def source_character_literal_is_scalar
      split: lex_kind.splits delim.splits list.splits if_splits)

lemma read_printed_character:
  assumes "unicode_scalar n"
  shows "read_lit (Atom LiteralTok (literal_text (LChar n))) = Some (LChar n)"
  using assms by (cases "n < 128"; simp only: read_printed_ascii_character not_less read_printed_unicode_char)

lemma character_literal_start:
  "\<exists>cs. literal_text (LChar n) = CHR 0x27 # cs"
  by (cases "n < 128"; simp add: quoted_bytes_def Let_def)

lemma scan_printed_character_before_punctuation:
  assumes scalar: "unicode_scalar ch"
    and boundary: "\<not> lx_name_start c"
  shows "lx_scan (Suc n) (literal_text (LChar ch) @ c # rest) a st =
    lx_scan n (c # rest) (Atom LiteralTok (literal_text (LChar ch)) # a) st"
proof -
  let ?lit = "literal_text (LChar ch)"
  have next_token: "lx_next (?lit @ c # rest) = Some (LiteralTok,(?lit,c # rest))"
  proof (cases "ch < 128")
    case True
    show ?thesis by (rule lex_printed_ascii_character[OF True boundary])
  next
    case False
    then have "128 \<le> ch" by simp
    then show ?thesis by (rule unicode_quoted_atom[OF _ scalar boundary])
  qed
  obtain cs where head: "?lit = CHR 0x27 # cs" using character_literal_start by blast
  show ?thesis unfolding head append_Cons
    apply (subst lx_scan.simps)
    using next_token[unfolded head append_Cons]
    by (simp add: lx_space_def spelling_view_def del: lx_scan.simps)
qed

lemma scan_printed_character:
  assumes scalar: "unicode_scalar ch"
    and sep: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  shows "lx_scan (Suc n) (literal_text (LChar ch) @ c # rest) a st =
    lx_scan n (c # rest) (Atom LiteralTok (literal_text (LChar ch)) # a) st"
  by (rule scan_printed_character_before_punctuation; use assms in \<open>auto simp: lx_name_start_def\<close>)

end

end
