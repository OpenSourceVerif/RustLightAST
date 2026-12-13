theory Roundtrip_Strings
  imports Roundtrip_Symbols
begin

context begin

private abbreviation slash where "slash \<equiv> CHR 0x5C"
private abbreviation quote where "quote \<equiv> CHR 0x22"

private definition short_escape_decoding where
  "short_escape_decoding c = map_of
      [(CHR ''n'', CHR 0x0A), (CHR ''r'', CHR 0x0D), (CHR ''t'', CHR 0x09),
       (CHR ''0'', CHR 0x00), (CHR 0x27, CHR 0x27), (quote, quote), (slash, slash)] c"

private definition simple_quoted_char where
  "simple_quoted_char bytes c = (c \<noteq> quote \<and> c \<noteq> slash \<and> (\<not> bytes \<or> \<not> digit7 c))"

private fun escaped_piece where
  "escaped_piece bytes c [a] = (a = c \<and> simple_quoted_char bytes a)"
| "escaped_piece bytes c [a,b] = (a = slash \<and> short_escape_decoding b = Some c)"
| "escaped_piece bytes c [a,b,h,l] =
    (a = slash \<and> b = CHR ''x'' \<and> lx_hex h \<and> lx_hex l \<and>
     simple_quoted_char bytes h \<and> simple_quoted_char bytes l \<and>
     (bytes \<or> h \<in> set ''01234567'') \<and> char_of (16 * lx_hex_value h + lx_hex_value l) = c)"
| "escaped_piece _ _ _ = False"

private lemma escaped_piece_cases:
  assumes "escaped_piece bytes c chunk"
  obtains (raw) "chunk = [c]" "simple_quoted_char bytes c"
    | (short) b where "chunk = [slash,b]" "short_escape_decoding b = Some c"
    | (hex) h l where "chunk = [slash,CHR ''x'',h,l]"
      "lx_hex h" "lx_hex l" "simple_quoted_char bytes h" "simple_quoted_char bytes l"
      "bytes \<or> h \<in> set ''01234567''" "char_of (16 * lx_hex_value h + lx_hex_value l) = c"
  using assms by (elim escaped_piece.elims; auto)

text \<open>The printer emits one of three forms for each byte. This finite
  check classifies all byte values. The proofs below compose the pieces for
  strings of arbitrary length.\<close>

private lemma escaped_char_piece:
  "escaped_piece bytes c (escaped_char bytes quote c)"
    "CHR 0x0D \<notin> set (escaped_char bytes quote c)"
proof -
  let ?P = "\<lambda>bytes c. escaped_piece bytes c (escaped_char bytes quote c) \<and>
    CHR 0x0D \<notin> set (escaped_char bytes quote c)"
  have "list_all (\<lambda>bytes. list_all (?P bytes) (Enum.enum :: char list)) [False,True]"
    by eval
  then have "?P bytes c" by (cases bytes; simp add: list_all_iff UNIV_enum[symmetric])
  then show "escaped_piece bytes c (escaped_char bytes quote c)"
    "CHR 0x0D \<notin> set (escaped_char bytes quote c)" by simp_all
qed

private lemma escaped_chars_step:
  assumes "escaped_piece bytes c piece"
  shows "escaped_chars (Suc k) bytes (piece @ rest) = map_option ((#) c) (escaped_chars k bytes rest)"
  using assms
proof (cases rule: escaped_piece_cases)
  case raw
  then show ?thesis by (simp add: simple_quoted_char_def)
next
  case (short b)
  then show ?thesis by (auto simp: short_escape_decoding_def lx_escape_def Let_def split: if_splits)
next
  case (hex h l)
  then show ?thesis by (simp add: lx_escape_def Let_def)
qed

private definition escape_string where
  "escape_string bytes s = concat (map (escaped_char bytes quote) s)"

private lemma decode_escape_string:
  assumes "length s \<le> fuel"
  shows "escaped_chars fuel bytes (escape_string bytes s) = Some s"
  using assms
proof (induction s arbitrary: fuel)
  case Nil
  then show ?case by (cases fuel; simp add: escape_string_def)
next
  case (Cons c cs)
  obtain k where fuel: "fuel = Suc k" using Cons.prems by (cases fuel) auto
  have step: "escaped_chars (Suc k) bytes (escaped_char bytes quote c @ escape_string bytes cs) =
       map_option ((#) c) (escaped_chars k bytes (escape_string bytes cs))"
    by (rule escaped_chars_step[OF escaped_char_piece(1)])
  have shorter: "length cs \<le> k" using Cons.prems by (simp add: fuel)
  have combined: "escape_string bytes (c # cs) = escaped_char bytes quote c @ escape_string bytes cs"
    by (simp add: escape_string_def)
  show ?case unfolding fuel combined step Cons.IH[OF shorter] by simp
qed

private lemma literal_line_endings_no_cr:
  assumes "CHR 0x0D \<notin> set text"
  shows "literal_line_endings text = text"
  using assms by (induction "text" rule: literal_line_endings.induct) auto

private lemma escape_string_no_cr:
  "CHR 0x0D \<notin> set (escape_string bytes s)"
  by (induction s; simp add: escape_string_def escaped_char_piece(2))

private lemma escape_string_length:
  "length s \<le> length (escape_string bytes s)"
proof (induction s)
  case Nil
  then show ?case by (simp add: escape_string_def)
next
  case (Cons c s)
  have "escaped_char bytes quote c \<noteq> []"
    using escaped_char_piece(1)[of bytes c] by (cases rule: escaped_piece_cases) simp_all
  then have "1 \<le> length (escaped_char bytes quote c)" by (cases "escaped_char bytes quote c") simp_all
  with Cons.IH show ?case by (simp add: escape_string_def; arith)
qed

private lemma lex_piece:
  assumes piece: "escaped_piece bytes c chunk" and rest: "lx_quoted bytes quote rest = Some (xs, suffix)"
  shows "lx_quoted bytes quote (chunk @ rest) = Some (chunk @ xs, suffix)"
  using piece
proof (cases rule: escaped_piece_cases)
  case raw
  then show ?thesis using rest by (simp add: simple_quoted_char_def lx_prepend_def)
next
  case (short b)
  then have "lx_escape bytes quote (b # rest) = Some ([b], rest)"
    by (auto simp: short_escape_decoding_def lx_escape_def split: if_splits)
  with short rest show ?thesis by (simp add: lx_prepend_def)
next
  case (hex h l)
  then have recognized: "lx_escape bytes quote (CHR ''x'' # h # l # rest) = Some ([CHR ''x'',h,l], rest)"
    by (simp add: lx_escape_def Let_def)
  have "lx_quoted bytes quote (h # l # rest) = Some (h # l # xs,suffix)"
    using hex rest by (simp add: simple_quoted_char_def lx_prepend_def)
  with hex recognized show ?thesis by (simp add: lx_prepend_def)
qed

private lemma lex_escape_string:
  "lx_quoted bytes quote (escape_string bytes s @ quote # rest) =
     Some (escape_string bytes s @ [quote], rest)"
proof (induction s)
  case Nil
  then show ?case by (simp add: escape_string_def)
next
  case (Cons c cs)
  have combined: "escape_string bytes (c # cs) = escaped_char bytes quote c @ escape_string bytes cs"
    by (simp add: escape_string_def)
  show ?case
    using lex_piece[OF escaped_char_piece(1)[of bytes c] Cons.IH]
    by (simp only: combined append_assoc)
qed

private definition string_content_valid where
  "string_content_valid s chunk =
    (CHR 0x0D \<notin> set chunk \<and> length s \<le> length chunk \<and>
     (\<forall>fuel. length s \<le> fuel \<longrightarrow> escaped_chars fuel False chunk = Some s) \<and>
     (\<forall>rest xs tail. lx_quoted False quote rest = Some (xs,tail) \<longrightarrow>
        lx_quoted False quote (chunk @ rest) = Some (chunk @ xs,tail)))"

private lemma string_content_empty: "string_content_valid [] []"
proof -
  have empty: "escaped_chars fuel False [] = Some []" for fuel by (cases fuel; simp)
  show ?thesis unfolding string_content_valid_def by (simp add: empty)
qed

private lemma string_content_byte:
  assumes tail: "string_content_valid s chunk"
  shows "string_content_valid (c # s) (escaped_char False quote c @ chunk)"
proof -
  let ?piece = "escaped_char False quote c"
  have piece: "escaped_piece False c ?piece" "CHR 0x0D \<notin> set ?piece"
    by (rule escaped_char_piece)+
  have nonempty: "?piece \<noteq> []" using piece(1) by (cases rule: escaped_piece_cases; simp)
  then have length: "0 < length ?piece" by simp
  have decode: "escaped_chars fuel False (?piece @ chunk) = Some (c # s)"
    if "length (c # s) \<le> fuel" for fuel
  proof -
    have positive: "0 < fuel" using that by simp
    obtain k where fuel: "fuel = Suc k" using positive by (cases fuel; simp)
    have "escaped_chars k False chunk = Some s" using that tail unfolding fuel string_content_valid_def by simp
    then show ?thesis unfolding fuel escaped_chars_step[OF piece(1)] by simp
  qed
  have lex: "lx_quoted False quote ((?piece @ chunk) @ rest) = Some ((?piece @ chunk) @ xs,suffix)"
    if "lx_quoted False quote rest = Some (xs,suffix)" for rest xs suffix
  proof -
    have "lx_quoted False quote (chunk @ rest) = Some (chunk @ xs,suffix)"
      using tail that unfolding string_content_valid_def by blast
    from lex_piece[OF piece(1) this] show ?thesis by (simp only: append_assoc)
  qed
  show ?thesis using tail piece(2) length decode lex
    unfolding string_content_valid_def by (auto; arith)
qed

private lemma direction_escape_digits:
  assumes entry: "map_of text_direction_escapes (b,c) = Some digits"
  shows "list_all lx_hex digits" "length digits = 4" "lx_scalar_escape digits"
    "list_all (\<lambda>ch. ch \<notin> set [quote,slash,CHR 0x0D]) digits"
    "utf8_chars (foldl (\<lambda>v d. 16 * v + lx_hex_value d) 0 digits) = [CHR 0xE2,b,c]"
proof -
  let ?valid = "\<lambda>((b,c),ds).
    list_all lx_hex ds \<and> length ds = 4 \<and> lx_scalar_escape ds \<and>
    list_all (\<lambda>ch. ch \<notin> set [quote,slash,CHR 0x0D]) ds \<and>
    utf8_chars (foldl (\<lambda>v d. 16 * v + lx_hex_value d) 0 ds) = [CHR 0xE2,b,c]"
  have all: "list_all ?valid text_direction_escapes" by eval
  have member: "((b,c),digits) \<in> set text_direction_escapes" by (rule map_of_SomeD[OF entry])
  have "?valid ((b,c),digits)" using all member unfolding list_all_iff by blast
  then show "list_all lx_hex digits" "length digits = 4" "lx_scalar_escape digits"
    "list_all (\<lambda>ch. ch \<notin> set [quote,slash,CHR 0x0D]) digits"
    "utf8_chars (foldl (\<lambda>v d. 16 * v + lx_hex_value d) 0 digits) = [CHR 0xE2,b,c]"
    by (simp_all add: list_all_iff)
qed

private lemma scan_direction_escape:
  assumes entry: "map_of text_direction_escapes (b,c) = Some digits"
  shows "lx_escape False quote ((''u{'' @ digits @ ''}'') @ rest) =
    Some (''u{'' @ digits @ ''}'',rest)"
proof -
  have hex: "list_all lx_hex digits" and size: "length digits = 4" and scalar: "lx_scalar_escape digits"
    by (rule direction_escape_digits[OF entry])+
  have stop: "\<not> lx_hex (CHR ''}'')" by eval
  have span: "lx_span (\<lambda>d. lx_hex d \<or> d = CHR ''_'') (digits @ CHR ''}'' # rest) =
      (digits, CHR ''}'' # rest)"
    using hex by (induction digits; simp add: lx_span_def stop)
  have filtered: "filter lx_hex digits = digits" using hex by (induction digits; simp)
  have starts: "lx_starts lx_hex digits" using hex size by (cases digits; simp)
  show ?thesis using span filtered starts scalar size by (simp add: lx_escape_def Let_def)
qed

private lemma string_content_direction:
  assumes entry: "map_of text_direction_escapes (b,c) = Some digits"
    and tail: "string_content_valid s chunk"
  shows "string_content_valid (CHR 0xE2 # b # c # s) (slash # (''u{'' @ digits @ ''}'') @ chunk)"
proof -
  let ?escape = "''u{'' @ digits @ ''}''"
  let ?body = "CHR ''{'' # digits @ ''}''"
  let ?part = "slash # ?escape"
  have data: "list_all lx_hex digits" "length digits = 4"
    "list_all (\<lambda>ch. ch \<notin> set [quote,slash,CHR 0x0D]) digits"
    "utf8_chars (foldl (\<lambda>v d. 16 * v + lx_hex_value d) 0 digits) = [CHR 0xE2,b,c]"
    by (rule direction_escape_digits[OF entry])+
  have hex_atoms: "filter lx_hex ?escape = digits"
  proof -
    have "\<not> lx_hex (CHR ''u'') \<and> \<not> lx_hex (CHR ''{'') \<and> \<not> lx_hex (CHR ''}'')" by eval
    moreover have "filter lx_hex digits = digits" using data(1) by (induction digits; simp)
    ultimately show ?thesis by simp
  qed
  have decode: "escaped_chars fuel False (?part @ chunk) = Some (CHR 0xE2 # b # c # s)"
    if length: "length (CHR 0xE2 # b # c # s) \<le> fuel" for fuel
  proof -
    have positive: "0 < fuel" using length by simp
    obtain k where fuel: "fuel = Suc k" using positive by (cases fuel; simp)
    have enough: "length s \<le> k" using length unfolding fuel by simp
    have decodes: "escaped_chars k False chunk = Some s"
      using tail enough unfolding string_content_valid_def by blast
    obtain d e ds where digits: "digits = d # e # ds"
      using data(2) by (cases digits; cases "tl digits"; auto)
    have escape: "lx_escape False quote (?escape @ chunk) = Some (?escape,chunk)"
      by (rule scan_direction_escape[OF entry])
    show ?thesis unfolding fuel digits
      by (simp only: append_Cons escaped_chars.simps(2) list.case refl simp_thms if_True if_False
          escape[simplified digits append_Cons append_Nil] Option.bind.simps prod.case Let_def
          hex_atoms[simplified digits append_Cons append_Nil] data(4)[unfolded digits] decodes option.simps append_Nil)
  qed
  have lex: "lx_quoted False quote ((?part @ chunk) @ rest) = Some ((?part @ chunk) @ xs,suffix)"
    if "lx_quoted False quote rest = Some (xs,suffix)" for rest xs suffix
  proof -
    have raw: "list_all (\<lambda>ch. ch \<noteq> quote \<and> ch \<noteq> slash) ?body"
      using data(3) by (simp add: list_all_append list_all_iff)
    have through: "lx_quoted False quote (chunk @ rest) = Some (chunk @ xs,suffix)"
      using tail that unfolding string_content_valid_def by blast
    have pass: "lx_quoted False quote (body @ (chunk @ rest)) = Some (body @ (chunk @ xs),suffix)"
      if "list_all (\<lambda>ch. ch \<noteq> quote \<and> ch \<noteq> slash) body" for body
      using that by (induction body; simp add: through lx_prepend_def)
    show ?thesis using scan_direction_escape[OF entry, of "chunk @ rest"] pass[OF raw]
      by (simp add: lx_prepend_def)
  qed
  have size: "3 \<le> length ?part" by simp
  have no_cr: "CHR 0x0D \<notin> set ?part" using data(3) by (auto simp: list_all_iff)
  show ?thesis using tail size no_cr decode lex unfolding string_content_valid_def by (auto; arith)
qed

private lemma string_content_single:
  "string_content_valid [c] (escaped_char False quote c)"
  using string_content_byte[OF string_content_empty, of c] by simp

private lemma string_content_pair:
  "string_content_valid [c,d] (escaped_char False quote c @ escaped_char False quote d)"
  by (rule string_content_byte[OF string_content_single])

private lemma escaped_string_content_valid:
  "string_content_valid s (escaped_string_content s)"
proof (induction s rule: escaped_string_content.induct)
  case (1 a b c rest)
  let ?escape = "if a = CHR 0xE2 then map_of text_direction_escapes (b,c) else None"
  show ?case
  proof (cases ?escape)
    case None
    have tail: "string_content_valid (b # c # rest) (escaped_string_content (b # c # rest))"
      using 1 None by simp
    show ?thesis using string_content_byte[OF tail, of a] None
      by (simp only: escaped_string_content.simps(1) option.case)
  next
    case (Some digits)
    then have a: "a = CHR 0xE2" and entry: "map_of text_direction_escapes (b,c) = Some digits"
      by (auto split: if_splits)
    have tail: "string_content_valid rest (escaped_string_content rest)"
      using 1 Some by simp
    show ?thesis using string_content_direction[OF entry tail] Some
      unfolding a by (simp only: escaped_string_content.simps(1) option.case refl if_True append_Cons append_Nil append_assoc)
  qed
qed (simp_all add: string_content_empty string_content_single string_content_pair)

private lemma read_quoted_string:
  "read_literal_text (quote # escaped_string_content s @ [quote]) = Some (LStr (source_bytes s))"
proof -
  let ?chunk = "escaped_string_content s"
  have clean: "CHR 0x0D \<notin> set ?chunk" and size: "length s \<le> length ?chunk"
    using escaped_string_content_valid[of s] unfolding string_content_valid_def by simp_all
  have enough: "length s \<le> Suc (length ?chunk)" using size by simp
  have decode: "escaped_chars (Suc (length ?chunk)) False ?chunk = Some s"
    using escaped_string_content_valid[of s] enough unfolding string_content_valid_def by blast
  show ?thesis using clean decode by (simp add: read_literal_text_def Let_def literal_line_endings_no_cr
      string_lit_def del: escaped_chars.simps)
qed

private lemma source_bytes_chars: "source_bytes (source_chars bs) = bs"
proof -
  have byte_inverse: "byte_of_char (char_of_byte b) = b" for b
  proof (cases b)
    case (Byte w)
    have limit: "unat w < 2 ^ LENGTH(8)" by (rule unsigned_less)
    show ?thesis unfolding Byte
      using limit by (simp add: byte_of_char_def char_of_byte_def word_unat_eq_iff unat_of_nat)
  qed
  show ?thesis by (induction bs; simp add: source_bytes_def source_chars_def byte_inverse)
qed

lemma read_printed_string:
  "read_lit (Atom LiteralTok (literal_text (LStr bs))) = Some (LStr bs)"
  using read_quoted_string[of "source_chars bs"]
  by (simp add: read_lit_def quoted_string_def source_bytes_chars)

lemma scan_printed_string_before_punctuation:
  assumes boundary: "\<not> lx_name_start c"
  shows "lx_scan (Suc n) (literal_text (LStr bs) @ c # rest) a st =
    lx_scan n (c # rest) (Atom LiteralTok (literal_text (LStr bs)) # a) st"
proof -
  let ?lit = "literal_text (LStr bs)"
  let ?content = "escaped_string_content (source_chars bs)"
  have literal_shape: "?lit = quote # ?content @ [quote]"
    by (simp add: quoted_string_def)
  have closing: "lx_quoted False quote (quote # c # rest) = Some ([quote], c # rest)" by simp
  have scanned: "lx_quoted False quote (?content @ quote # c # rest) = Some (?content @ [quote], c # rest)"
    using escaped_string_content_valid[of "source_chars bs"] closing unfolding string_content_valid_def by blast
  show ?thesis
    unfolding literal_shape append_Cons
    apply (subst lx_scan.simps)
    using scanned boundary
    by (simp add: lx_space_def lx_next_def lx_name_start_def lx_digit_def lx_no_suffix_def lx_prepend_def
        spelling_view_def del: lx_scan.simps lx_quoted.simps)
qed

lemma scan_printed_string:
  assumes sep: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  shows "lx_scan (Suc n) (literal_text (LStr bs) @ c # rest) a st =
    lx_scan n (c # rest) (Atom LiteralTok (literal_text (LStr bs)) # a) st"
  by (rule scan_printed_string_before_punctuation; use assms in \<open>auto simp: lx_name_start_def\<close>)


private lemma read_quoted_byte_string:
  "read_literal_text (CHR ''b'' # quote # escape_string True s @ [quote]) = Some (LByteStr (source_bytes s))"
  using decode_escape_string[of s "Suc (length (escape_string True s))" True]
    escape_string_length[of s True] escape_string_no_cr[of True s]
  by (simp add: read_literal_text_def Let_def literal_line_endings_no_cr string_lit_def del: escaped_chars.simps)

lemma read_printed_byte_string:
  "read_lit (Atom LiteralTok (literal_text (LByteStr bs))) = Some (LByteStr bs)"
  using read_quoted_byte_string[of "source_chars bs"]
  by (simp add: read_lit_def escape_string_def quoted_bytes_def source_bytes_chars)

lemma scan_printed_byte_string_before_punctuation:
  assumes boundary: "\<not> lx_name_start c"
  shows "lx_scan (Suc n) (literal_text (LByteStr bs) @ c # rest) a st =
    lx_scan n (c # rest) (Atom LiteralTok (literal_text (LByteStr bs)) # a) st"
proof -
  let ?lit = "literal_text (LByteStr bs)"
  let ?content = "escape_string True (source_chars bs)"
  have literal_shape: "?lit = CHR ''b'' # quote # ?content @ [quote]"
    by (simp add: quoted_bytes_def escape_string_def)
  show ?thesis
    unfolding literal_shape append_Cons
    apply (subst lx_scan.simps)
    using lex_escape_string[of True "source_chars bs" "c # rest"] boundary
    by (simp add: lx_word_def lx_span_def lx_space_def lx_next_def lx_name_start_def lx_name_char_def lx_digit_def
        lx_no_suffix_def lx_prepend_def spelling_view_def Let_def del: lx_scan.simps lx_quoted.simps)
qed

lemma scan_printed_byte_string:
  assumes sep: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  shows "lx_scan (Suc n) (literal_text (LByteStr bs) @ c # rest) a st =
    lx_scan n (c # rest) (Atom LiteralTok (literal_text (LByteStr bs)) # a) st"
  by (rule scan_printed_byte_string_before_punctuation; use assms in \<open>auto simp: lx_name_start_def\<close>)


private lemma successful_byte_escape_append:
  assumes "lx_escape True q xs = Some (part,after)"
  shows "lx_escape True q (xs @ rest) = Some (part,after @ rest)"
proof (cases xs)
  case Nil
  with assms show ?thesis by (simp add: lx_escape_def)
next
  case (Cons x xs)
  have "lx_escape True q (x # xs @ rest) = Some (part, after @ rest)"
    using assms unfolding Cons lx_escape_def
    by (cases xs; cases "tl xs"; auto simp: Let_def split: if_splits)
  then show ?thesis unfolding Cons by simp
qed

private lemma successful_byte_quoted_append:
  assumes "lx_quoted True q xs = Some (part,after)"
  shows "lx_quoted True q (xs @ rest) = Some (part,after @ rest)"
  using assms
proof (induction xs arbitrary: part after rule: length_induct)
  case (1 xs)
  show ?case
  proof (cases xs)
    case Nil
    with "1.prems" show ?thesis by simp
  next
    case (Cons x tail)
    show ?thesis
    proof (cases "x = q")
      case True
      then show ?thesis using "1.prems" unfolding Cons by simp
    next
      case False
      note open_quote = False
      show ?thesis
      proof (cases "x = CHR 0x5C")
        case False
        obtain body where body: "lx_quoted True q tail = Some (body, after)" "part = x # body"
          using "1.prems" unfolding Cons using open_quote False
          by (auto simp: lx_prepend_def map_option_eq_Some split: if_splits prod.splits)
        have ascii: "\<not> digit7 x" using "1.prems" open_quote False unfolding Cons by auto
        have tail: "length tail < length xs" unfolding Cons by simp
        show ?thesis using "1.IH"[rule_format, OF tail body(1)] unfolding Cons body(2)
          by (simp add: open_quote False ascii lx_prepend_def)
      next
        case True
        obtain d ds where tail: "tail = d # ds" using "1.prems" open_quote True unfolding Cons by (cases tail; auto)
        obtain esc more where escape: "lx_escape True q (d # ds) = Some (esc,more)"
          using "1.prems" open_quote True unfolding Cons tail by (cases "lx_escape True q (d # ds)"; auto)
        obtain body where body: "lx_quoted True q ds = Some (body,after)" "part = x # d # body"
          using "1.prems" open_quote True unfolding Cons tail escape
          by (auto simp: escape lx_prepend_def map_option_eq_Some split: prod.splits if_splits)
        have size: "length ds < length xs" unfolding Cons tail by simp
        have esc: "lx_escape True q (d # ds @ rest) = Some (esc,more @ rest)"
          using successful_byte_escape_append[OF escape, of rest] by simp
        have slash: "CHR 0x5C \<noteq> q" using open_quote True by simp
        show ?thesis using "1.IH"[rule_format, OF size body(1)] unfolding Cons tail body(2)
          by (simp add: True slash esc lx_prepend_def)
      qed
    qed
  qed
qed

private definition byte_payload where
  "byte_payload c = escaped_char True (CHR 0x27) c @ [CHR 0x27]"

private lemma byte_payload_checked:
  "lx_quoted True (CHR 0x27) (byte_payload c) = Some (byte_payload c,[])"
  "lx_char_body True (butlast (byte_payload c))"
  "read_literal_text (CHR ''b'' # CHR 0x27 # byte_payload c) = Some (LByte (byte_of_char c))"
proof -
  let ?P = "\<lambda>c. lx_quoted True (CHR 0x27) (byte_payload c) = Some (byte_payload c,[]) \<and>
     lx_char_body True (butlast (byte_payload c)) \<and>
     read_literal_text (CHR ''b'' # CHR 0x27 # byte_payload c) = Some (LByte (byte_of_char c))"
  have "list_all ?P (Enum.enum :: char list)" by eval
  then have "?P c" by (simp add: list_all_iff UNIV_enum[symmetric])
  then show "lx_quoted True (CHR 0x27) (byte_payload c) = Some (byte_payload c,[])"
    "lx_char_body True (butlast (byte_payload c))"
    "read_literal_text (CHR ''b'' # CHR 0x27 # byte_payload c) = Some (LByte (byte_of_char c))" by simp_all
qed

private lemma one_byte_inverse: "byte_of_char (char_of_byte b) = b"
  using source_bytes_chars[of "[b]"] by (simp add: source_bytes_def source_chars_def)

private lemma printed_byte_layout:
  "literal_text (LByte b) = CHR ''b'' # CHR 0x27 # byte_payload (char_of_byte b)"
  by (simp add: byte_payload_def quoted_bytes_def source_chars_def)

lemma read_printed_byte:
  "read_lit (Atom LiteralTok (literal_text (LByte b))) = Some (LByte b)"
  unfolding printed_byte_layout read_lit_def lexeme.case lex_kind.case
  using byte_payload_checked(3)[of "char_of_byte b"] one_byte_inverse[of b] by simp

private lemma scan_printed_byte_literal:
  assumes boundary: "\<not> lx_name_start c"
  shows "lx_next (literal_text (LByte b) @ c # rest) =
    Some (LiteralTok,(literal_text (LByte b),c # rest))"
proof -
  let ?payload = "byte_payload (char_of_byte b)"
  have parsed: "lx_quoted True (CHR 0x27) (?payload @ c # rest) = Some (?payload,c # rest)"
    using successful_byte_quoted_append[OF byte_payload_checked(1), where rest="c # rest"] by simp
  have body: "lx_char_body True (butlast ?payload)" by (rule byte_payload_checked(2))
  have char: "lx_char_literal True (?payload @ c # rest) = Some (CHR 0x27 # ?payload,c # rest)"
    by (simp add: lx_char_literal_def parsed body lx_no_suffix_def boundary)
  show ?thesis unfolding printed_byte_layout
    by (simp add: lx_next_def lx_word_def lx_span_def lx_starts.simps lx_name_start_def lx_name_char_def
        lx_digit_def char Let_def lx_prepend_def)
qed


lemma scan_printed_byte_before_punctuation:
  assumes boundary: "\<not> lx_name_start c"
  shows "lx_scan (Suc n) (literal_text (LByte b) @ c # rest) a st =
    lx_scan n (c # rest) (Atom LiteralTok (literal_text (LByte b)) # a) st"
proof -
  show ?thesis
    unfolding printed_byte_layout append_Cons
    apply (subst lx_scan.simps)
    using scan_printed_byte_literal[OF boundary, unfolded printed_byte_layout append_Cons, of b rest]
    by (simp add: lx_space_def spelling_view_def del: lx_scan.simps)
qed


lemma scan_printed_byte:
  assumes sep: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  shows "lx_scan (Suc n) (literal_text (LByte b) @ c # rest) a st =
    lx_scan n (c # rest) (Atom LiteralTok (literal_text (LByte b)) # a) st"
  by (rule scan_printed_byte_before_punctuation; use sep in \<open>auto simp: lx_name_start_def\<close>)

end

end
