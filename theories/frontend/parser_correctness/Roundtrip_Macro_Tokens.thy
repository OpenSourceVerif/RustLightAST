theory Roundtrip_Macro_Tokens
  imports RustLight_Syntax.Parse_Types
begin

context begin

lemma strip_exact_prefix:
  assumes "lx_strip prefix xs = Some rest"
  shows "xs = prefix @ rest"
  using assms
proof (induction prefix arbitrary: xs)
  case Nil
  then show ?case by simp
next
  case (Cons a as)
  then show ?case by (cases xs; auto split: if_splits)
qed

lemma strip_at_end_of_prefix [simp]:
  "lx_strip pre (pre @ rest) = Some rest"
  by (induction pre) simp_all

private lemma strip_hashes_stops_inside_piece:
  assumes "list_all ((=) (CHR ''#'')) hashes"
    "CHR 0x22 \<in> set piece" "lx_strip hashes (piece @ before) = None"
  shows "lx_strip hashes (piece @ after) = None"
  using assms
proof (induction hashes arbitrary: piece)
  case Nil
  then show ?case by simp
next
  case (Cons h hs)
  then obtain c cs where piece: "piece = c # cs" by (cases piece) auto
  have head: "h = CHR ''#''" and rest: "list_all ((=) (CHR ''#'')) hs"
    using Cons.prems(1) by auto
  show ?case
  proof (cases "h = c")
    case False
    then show ?thesis unfolding piece by simp
  next
    case True
    with Cons.prems(2,3) head have quote: "CHR 0x22 \<in> set cs"
      and stopped: "lx_strip hs (cs @ before) = None" unfolding piece by simp_all
    show ?thesis using Cons.IH[OF rest quote stopped] True unfolding piece by simp
  qed
qed

lemma raw_token_completes:
  assumes "list_all ((=) (CHR ''#'')) hashes"
    "lx_raw_body hashes xs = Some (word,rest)"
  shows "xs = word @ rest \<and> CHR 0x22 \<in> set word \<and>
     (\<forall>after. lx_raw_body hashes (word @ after) = Some (word,after))"
  using assms
proof (induction xs arbitrary: word rest)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  show ?case
  proof (cases "c = CHR 0x22 \<and> lx_strip hashes cs \<noteq> None")
    case True
    then obtain r where c: "c = CHR 0x22" and strip: "lx_strip hashes cs = Some r"
      by (cases "lx_strip hashes cs") auto
    have result: "word = c # hashes" "rest = r"
      using Cons.prems(2) c strip by simp_all
    have cs: "cs = hashes @ r" by (rule strip_exact_prefix[OF strip])
    show ?thesis unfolding result cs c by simp
  next
    case False
    have scan: "map_option (lx_prepend [c]) (lx_raw_body hashes cs) = Some (word,rest)"
      using Cons.prems(2) False by (cases "c = CHR 0x22"; simp)
    then obtain w where inner: "lx_raw_body hashes cs = Some (w,rest)"
      and word: "word = c # w" by (auto simp: map_option_eq_Some lx_prepend_def split: prod.splits)
    have cs: "cs = w @ rest" and quote: "CHR 0x22 \<in> set w"
      and replay: "lx_raw_body hashes (w @ after) = Some (w,after)" for after
      using Cons.IH[OF Cons.prems(1) inner] by blast+
    have step: "lx_raw_body hashes (word @ after) = Some (word,after)" for after
    proof (cases "c = CHR 0x22")
      case True
      have old_stop: "lx_strip hashes (w @ rest) = None" using False True unfolding cs by simp
      have new_stop: "lx_strip hashes (w @ after) = None"
        by (rule strip_hashes_stops_inside_piece[OF Cons.prems(1) quote old_stop])
      show ?thesis unfolding word by (simp add: True new_stop replay lx_prepend_def)
    next
      case False
      then show ?thesis unfolding word by (simp add: replay lx_prepend_def)
    qed
    show ?thesis
    proof (intro conjI allI)
      show "c # cs = word @ rest" unfolding cs word by simp
      show "CHR 0x22 \<in> set word" using quote unfolding word by simp
      fix after
      show "lx_raw_body hashes (word @ after) = Some (word,after)"
        by (rule step)
    qed
  qed
qed


private lemma span_before_character:
  "list_all p prefix \<Longrightarrow> \<not> p c \<Longrightarrow> lx_span p (prefix @ c # rest) = (prefix,c # rest)"
  by (induction prefix; simp add: lx_span_def)

lemma raw_string_scans_before_paren:
  assumes hashes: "list_all ((=) (CHR ''#'')) hashes" "length hashes \<le> 255"
    and token: "lx_raw_body hashes xs = Some (body,rest)"
  shows "lx_next (''r'' @ hashes @ CHR 0x22 # body @ CHR '')'' # after) =
    Some (LiteralTok,''r'' @ hashes @ CHR 0x22 # body, CHR '')'' # after)"
proof -
  let ?tail = "CHR '')'' # after"
  let ?quoted = "CHR 0x22 # body @ ?tail"
  let ?raw = "hashes @ ?quoted"
  have hash: "lx_span ((=) (CHR ''#'')) ?raw = (hashes,?quoted)"
    by (rule span_before_character[OF hashes(1)]; simp)
  have name: "lx_span lx_name_char (''r'' @ ?raw) = (''r'',?raw)"
  proof (cases hashes)
    case Nil
    show ?thesis unfolding Nil by (simp add: lx_span_def lx_name_char_def lx_name_start_def lx_digit_def)
  next
    case (Cons h hs)
    with hashes have h: "h = CHR ''#''" by simp
    show ?thesis unfolding Cons h by (simp add: lx_span_def lx_name_char_def lx_name_start_def lx_digit_def)
  qed
  have name_head: "lx_span lx_name_char (CHR ''r'' # ?raw) = (''r'',?raw)"
    using name by simp
  have body: "lx_raw_body hashes (body @ ?tail) = Some (body,?tail)"
    using raw_token_completes[OF hashes(1) token] by blast
  have limit: "\<not> 255 < length hashes" using hashes(2) by arith
  have word: "lx_word (''r'' @ ?raw) = Some (LiteralTok,''r'' @ hashes @ CHR 0x22 # body,?tail)"
    unfolding lx_word_def
    by (simp only: name Let_def prod.case name_head hash lx_starts.simps list.sel
          Option.bind.simps limit lx_no_suffix_def lx_prepend_def append_assoc append_Cons append_Nil
          lx_name_start_def body; simp add: lx_name_start_def)
  have entry: "lx_next (''r'' @ ?raw) = lx_word (''r'' @ ?raw)"
    by (simp add: lx_next_def lx_name_start_def)
  show ?thesis using entry word by (simp only: append_assoc)
qed

private definition unquoted_byte where
  "unquoted_byte c = (c \<noteq> CHR 0x22 \<and> c \<noteq> CHR 0x5C)"

private lemma quoted_plain_prefix:
  assumes "list_all unquoted_byte prefix"
  shows "lx_quoted False (CHR 0x22) (prefix @ tail) =
    map_option (lx_prepend prefix) (lx_quoted False (CHR 0x22) tail)"
  using assms
proof (induction prefix)
  case Nil
  show ?case by (cases "lx_quoted False (CHR 0x22) tail"; simp add: lx_prepend_def)
next
  case (Cons c cs)
  have safe: "unquoted_byte c" and rest: "list_all unquoted_byte cs"
    using Cons.prems by simp_all
  show ?case
    using safe unfolding unquoted_byte_def
    by (cases "lx_quoted False (CHR 0x22) tail"; simp add: Cons.IH[OF rest] lx_prepend_def)
qed

private lemma span_before_non_digit:
  assumes "list_all p cs" "\<not> p c"
  shows "lx_span p (cs @ c # rest) = (cs,c # rest)"
  using assms by (induction cs; simp add: lx_span_def)

private lemma escape_simple:
  assumes simple: "d \<in> set [CHR 0x27, CHR 0x22, CHR 0x5C, CHR ''n'', CHR ''r'', CHR ''t'', CHR ''0'', CHR 0x0A]"
  shows "lx_escape False (CHR 0x22) (d # rest) = Some ([d],rest)"
  using simple by (auto simp: lx_escape_def)

private lemma escape_crlf:
  "lx_escape False (CHR 0x22) (CHR 0x0D # CHR 0x0A # rest) =
    Some ([CHR 0x0D,CHR 0x0A],rest)"
  by (simp add: lx_escape_def)

private lemma escape_hex:
  assumes "lx_hex a" "lx_hex b" "a \<in> set ''01234567''"
  shows "lx_escape False (CHR 0x22) (CHR ''x'' # a # b # rest) = Some ([CHR ''x'',a,b],rest)"
  using assms by (simp add: lx_escape_def Let_def)

private lemma escape_unicode:
  assumes digits: "list_all (\<lambda>d. lx_hex d \<or> d = CHR ''_'') ds"
    and first: "lx_starts lx_hex ds" and count: "length (filter lx_hex ds) \<le> 6"
    and scalar: "lx_scalar_escape ds"
  shows "lx_escape False (CHR 0x22) (CHR ''u'' # CHR ''{'' # ds @ CHR ''}'' # rest) =
    Some (''u{'' @ ds @ ''}'',rest)"
proof -
  have stop: "\<not> (lx_hex (CHR ''}'') \<or> CHR ''}'' = CHR ''_'')"
    by (simp add: lx_hex_def lx_digit_def)
  show ?thesis using first count scalar
    by (simp add: lx_escape_def Let_def span_before_non_digit[OF digits stop])
qed

private lemma hex_is_unquoted:
  "lx_hex c \<Longrightarrow> unquoted_byte c"
  by (auto simp: lx_hex_def lx_digit_def unquoted_byte_def)

lemma escape_piece_replay:
  assumes scan: "lx_escape False (CHR 0x22) (d # rest) = Some (piece,tail)"
  obtains more where "piece = d # more" "rest = more @ tail" "list_all unquoted_byte more"
    "\<And>after. lx_escape False (CHR 0x22) (d # more @ after) = Some (piece,after)"
proof (cases "d \<in> set [CHR 0x27, CHR 0x22, CHR 0x5C, CHR ''n'', CHR ''r'', CHR ''t'', CHR ''0'', CHR 0x0A]")
  case True
  have same: "piece = [d]" "rest = tail" using scan escape_simple[OF True, of rest] by simp_all
  show thesis by (rule that[of "[]"]; simp add: same escape_simple[OF True])
next
  case False
  note non_simple = False
  show thesis
  proof (cases "d = CHR 0x0D \<and> lx_starts ((=) (CHR 0x0A)) rest")
    case True
    then obtain cs where d: "d = CHR 0x0D" and rest: "rest = CHR 0x0A # cs"
      by (cases rest) auto
    have same: "piece = [CHR 0x0D,CHR 0x0A]" "tail = cs"
      using scan unfolding d rest escape_crlf by simp_all
    show thesis by (rule that[of "[CHR 0x0A]"]; simp add: same d rest escape_crlf unquoted_byte_def)
  next
    case False
    note non_line = False
    show thesis
    proof (cases "d = CHR ''x''")
      case True
      have valid: "length (take 2 rest) = 2 \<and> list_all lx_hex (take 2 rest)
          \<and> hd (take 2 rest) \<in> set ''01234567''"
        using scan non_simple non_line True
        unfolding lx_escape_def by (simp add: Let_def split: if_splits)
      have enough: "2 \<le> length rest" using valid by (simp add: min_def split: if_splits)
      obtain a ds where rest: "rest = a # ds" using enough by (cases rest) auto
      obtain b cs where ds: "ds = b # cs" using enough unfolding rest by (cases ds) auto
      note rest = rest[unfolded ds]
      have digits: "lx_hex a" "lx_hex b" "a \<in> set ''01234567''"
        using valid unfolding rest by simp_all
      have eq: "piece = [CHR ''x'',a,b]" "tail = cs"
        using scan unfolding True rest escape_hex[OF digits] by simp_all
      show thesis by (rule that[of "[a,b]"]; simp add: eq True rest hex_is_unquoted[OF digits(1)] hex_is_unquoted[OF digits(2)] escape_hex[OF digits])
    next
      case False
      note non_hex = False
      have u: "d = CHR ''u''" and open_: "lx_starts ((=) (CHR ''{'')) rest"
        using scan non_simple non_line non_hex by (auto simp: lx_escape_def split: if_splits)
      obtain xs where rest: "rest = CHR ''{'' # xs" using open_ by (cases rest) auto
      let ?p = "\<lambda>c. lx_hex c \<or> c = CHR ''_''"
      let ?ds = "takeWhile ?p xs"
      let ?after = "dropWhile ?p xs"
      have enough: "lx_starts lx_hex ?ds" "length (filter lx_hex ?ds) \<le> 6" "lx_scalar_escape ?ds"
        "lx_starts ((=) (CHR ''}'')) ?after"
        using scan non_simple non_line non_hex unfolding u rest
        by (simp_all add: lx_escape_def lx_span_def Let_def split: if_splits)
      obtain cs where after: "?after = CHR ''}'' # cs" using enough(4) by (cases ?after) auto
      have joined: "?ds @ CHR ''}'' # cs = xs"
        using takeWhile_dropWhile_id[of ?p xs] unfolding after .
      have digits: "list_all ?p ?ds" by (auto simp: list_all_iff dest: set_takeWhileD)
      have read: "lx_escape False (CHR 0x22) (CHR ''u'' # CHR ''{'' # ?ds @ CHR ''}'' # cs) =
          Some (''u{'' @ ?ds @ ''}'',cs)"
        by (rule escape_unicode[OF digits enough(1-3)])
      have eq: "piece = ''u{'' @ ?ds @ ''}''" "tail = cs"
        using scan unfolding u rest using read unfolding joined by simp_all
      have plain: "list_all unquoted_byte ?ds"
        unfolding list_all_iff
      proof
        fix c
        assume c: "c \<in> set ?ds"
        have digit: "lx_hex c \<or> c = CHR ''_''" using c by (rule set_takeWhileD[THEN conjunct2])
        from digit show "unquoted_byte c"
        proof
          assume "lx_hex c"
          then show ?thesis by (rule hex_is_unquoted)
        next
          assume "c = CHR ''_''"
          then show ?thesis by (simp add: unquoted_byte_def)
        qed
      qed
      show thesis
      proof (rule that[of "CHR ''{'' # ?ds @ ''}''"])
        show "piece = d # CHR ''{'' # ?ds @ ''}''" unfolding eq(1) u by simp
        show "rest = (CHR ''{'' # ?ds @ ''}'') @ tail" unfolding rest eq(2) using joined by simp
        show "list_all unquoted_byte (CHR ''{'' # ?ds @ ''}'')" using plain by (simp add: unquoted_byte_def)
        fix after
        show "lx_escape False (CHR 0x22) (d # (CHR ''{'' # ?ds @ ''}'') @ after) = Some (piece,after)"
          unfolding u eq(1) by (simp only: append_assoc append_Cons append_Nil escape_unicode[OF digits enough(1-3)])
      qed
    qed
  qed
qed

lemma cooked_token_completes:
  assumes "lx_quoted False (CHR 0x22) xs = Some (word,rest)"
  shows "xs = word @ rest \<and> (\<forall>after. lx_quoted False (CHR 0x22) (word @ after) = Some (word,after))"
  using assms
proof (induction xs arbitrary: word rest rule: length_induct)
  case (1 xs)
  show ?case
  proof (cases xs)
    case Nil
    then show ?thesis using "1.prems" by simp
  next
    case (Cons c cs)
    note token = "1.prems"[unfolded Cons]
    show ?thesis
    proof (cases "c = CHR 0x22")
      case True
      have eq: "word = [c]" "rest = cs" using token True by simp_all
      show ?thesis unfolding Cons eq True by simp
    next
      case False
      note plain_quote = False
      show ?thesis
      proof (cases "c = CHR 0x5C")
        case False
        have read: "map_option (lx_prepend [c]) (lx_quoted False (CHR 0x22) cs) =
            Some (word,rest)" using token plain_quote False by simp
        obtain w where inside: "lx_quoted False (CHR 0x22) cs = Some (w,rest)"
          and word: "word = c # w" using read
          by (auto simp: map_option_eq_Some lx_prepend_def split: prod.splits)
        have size: "length cs < length xs" unfolding Cons by simp
        have cs: "cs = w @ rest" and replay: "lx_quoted False (CHR 0x22) (w @ after) = Some (w,after)" for after
          using "1.IH"[rule_format, OF size inside] by blast+
        show ?thesis unfolding Cons word cs
          by (simp add: plain_quote False replay lx_prepend_def)
      next
        case True
        obtain d ds where cs: "cs = d # ds" using token plain_quote True by (cases cs) auto
        have can_escape: "\<not> Option.is_none (lx_escape False (CHR 0x22) (d # ds))"
          using token True plain_quote unfolding cs by (simp split: if_splits)
        obtain piece tail where escape: "lx_escape False (CHR 0x22) (d # ds) = Some (piece,tail)"
          using can_escape by (cases "lx_escape False (CHR 0x22) (d # ds)"; auto split: prod.splits)
        obtain extra where "piece = d # extra" and ds: "ds = extra @ tail"
          and chars: "list_all unquoted_byte extra"
          and re_escape: "\<And>after. lx_escape False (CHR 0x22) (d # extra @ after) = Some (piece,after)"
        proof -
          show thesis
          proof (rule escape_piece_replay[OF escape])
            fix more
            assume result: "piece = d # more" "ds = more @ tail" "list_all unquoted_byte more"
              "\<And>after. lx_escape False (CHR 0x22) (d # more @ after) = Some (piece,after)"
            show thesis by (rule that[OF result])
          qed
        qed
        have read: "map_option (lx_prepend [c,d]) (lx_quoted False (CHR 0x22) ds) = Some (word,rest)"
          using token True plain_quote cs escape by simp
        obtain w where inside: "lx_quoted False (CHR 0x22) ds = Some (w,rest)"
          and word: "word = c # d # w" using read
          by (auto simp: map_option_eq_Some lx_prepend_def split: prod.splits)
        have size: "length ds < length xs" unfolding Cons cs by simp
        have same: "ds = w @ rest" and replay: "lx_quoted False (CHR 0x22) (w @ after) = Some (w,after)" for after
          using "1.IH"[rule_format, OF size inside] by blast+
        obtain body where body: "w = extra @ body"
          using inside unfolding ds quoted_plain_prefix[OF chars]
          by (auto simp: map_option_eq_Some lx_prepend_def split: prod.splits)
        have replay_escape: "lx_escape False (CHR 0x22) (d # w @ after) = Some (piece,body @ after)" for after
          unfolding body by (simp only: append_assoc re_escape)
        show ?thesis unfolding Cons cs word same
          by (simp add: plain_quote True replay replay_escape lx_prepend_def)
      qed
    qed
  qed
qed

lemma cooked_string_scans_before_paren:
  assumes "lx_quoted False (CHR 0x22) xs = Some (body,rest)"
  shows "lx_next (CHR 0x22 # body @ CHR '')'' # after) =
         Some (LiteralTok, CHR 0x22 # body, CHR '')'' # after)"
proof -
  have unchanged: "lx_quoted False (CHR 0x22) (body @ CHR '')'' # after) =
      Some (body, CHR '')'' # after)" using cooked_token_completes[OF assms] by blast
  show ?thesis by (simp add: lx_next_def lx_name_start_def lx_digit_def unchanged lx_prepend_def lx_no_suffix_def)
qed

definition macro_string_token_valid :: "string \<Rightarrow> bool" where
  "macro_string_token_valid word = (word \<noteq> [] \<and> \<not> lx_space (hd word) \<and>
      (\<forall>after. lx_next (word @ CHR '')'' # after) = Some (LiteralTok,word,CHR '')'' # after)))"

private lemma decoded_string_head:
  assumes "read_literal_text word = Some (LStr bytes)"
  shows "word \<noteq> [] \<and> (hd word = CHR 0x22 \<or> hd word = CHR ''r'')"
proof (cases word)
  case Nil
  then show ?thesis using assms by (simp add: read_literal_text_def)
next
  case (Cons c cs)
  show ?thesis
  proof (cases "c = CHR ''b''")
    case True
    have impossible: "read_literal_text (CHR ''b'' # cs) \<noteq> Some (LStr bytes)"
      by (cases cs; auto simp: read_literal_text_def string_lit_def Let_def Option.bind_eq_Some_conv map_option_eq_Some
          split: option.splits prod.splits if_splits list.splits)
    then show ?thesis using assms unfolding Cons True by simp
  next
    case False
    then show ?thesis using assms unfolding Cons
      by (auto simp: read_literal_text_def string_lit_def Let_def Option.bind_eq_Some_conv map_option_eq_Some
          split: option.splits prod.splits if_splits)
  qed
qed

lemma cooked_string_token_origin:
  assumes scan: "lx_next (CHR 0x22 # src) = Some (LiteralTok,word,tail)"
  shows "macro_string_token_valid word"
proof -
  obtain body where body: "lx_quoted False (CHR 0x22) src = Some (body,tail)"
    and word: "word = CHR 0x22 # body"
    using scan unfolding lx_next_def lx_no_suffix_def lx_prepend_def
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some lx_name_start_def lx_digit_def
          split: if_splits prod.splits)
  show ?thesis unfolding macro_string_token_valid_def word
    using cooked_string_scans_before_paren[OF body]
    by (simp add: lx_space_def)
qed

private lemma span_parts:
  assumes "lx_span p xs = (head,tail)"
  shows "head = takeWhile p xs" "tail = dropWhile p xs"
  using assms unfolding lx_span_def by simp_all

lemma raw_string_token_origin:
  assumes span: "lx_span lx_name_char src = (''r'',after_name)"
    and raw: "lx_span ((=) (CHR ''#'')) after_name = (hashes,after_hashes)"
    and quote: "lx_starts ((=) (CHR 0x22)) after_hashes"
    and read: "lx_word src = Some (LiteralTok,word,tail)"
  shows "macro_string_token_valid word"
proof -
  have prefix: "hashes = takeWhile ((=) (CHR ''#'')) after_name"
    by (rule span_parts(1)[OF raw])
  have hashes: "list_all ((=) (CHR ''#'')) hashes"
    unfolding prefix by (auto simp: list_all_iff dest: set_takeWhileD)
  have reduced: "lx_word src =
      (if 255 < length hashes then None else lx_raw_body hashes (tl after_hashes) \<bind>
       (\<lambda>chunk. map_option (Pair LiteralTok)
         (lx_no_suffix (lx_prepend (''r'' @ hashes @ [CHR 0x22]) chunk))))"
    unfolding lx_word_def
    using quote by (simp add: span raw Let_def)
  have limit: "length hashes \<le> 255" using read reduced by (auto split: if_splits)
  obtain body where body: "lx_raw_body hashes (tl after_hashes) = Some (body,tail)"
    and word: "word = ''r'' @ hashes @ CHR 0x22 # body"
    using read limit unfolding reduced lx_no_suffix_def lx_prepend_def
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: if_splits prod.splits)
  show ?thesis unfolding macro_string_token_valid_def word
    using raw_string_scans_before_paren[OF hashes limit body]
    by (simp add: lx_space_def)
qed

private lemma literal_digit_head:
  assumes start: "lx_digit c" and scan: "lx_numeric (c # ts) = Some (word,rest)"
  shows "hd word = c"
proof -
  have "lx_num_char c" using start by (simp add: lx_num_char_def)
  moreover have "take 2 (c # ts) \<noteq> []" by simp
  ultimately show ?thesis using scan
    unfolding lx_numeric_def lx_decimal_def lx_number_suffix_def lx_span_def
    by (auto simp: Let_def split: if_splits)
qed

private lemma literal_apo_head:
  assumes scan: "lx_apo ts = Some (LiteralTok,word,rest)"
  shows "hd word = CHR 0x27"
  using scan unfolding lx_apo_def lx_no_suffix_def lx_char_literal_def lx_span_def
  by (auto simp: Let_def map_option_eq_Some split: if_splits prod.splits option.splits)

private lemma string_word_is_raw:
  assumes scan: "lx_word src = Some (LiteralTok,word,rest)"
    and decoded: "read_literal_text word = Some (LStr bytes)"
  shows "macro_string_token_valid word"
proof -
  obtain w tail where w: "lx_span lx_name_char src = (w,tail)" by (cases "lx_span lx_name_char src")
  obtain hs after where hs: "lx_span ((=) (CHR ''#'')) tail = (hs,after)"
    by (cases "lx_span ((=) (CHR ''#'')) tail")
  have head: "hd word = CHR 0x22 \<or> hd word = CHR ''r''" using decoded_string_head[OF decoded] by simp
  show ?thesis
  proof (cases "w \<in> set [''r'', ''br'', ''cr'']")
    case True
    have quote: "lx_starts ((=) (CHR 0x22)) after"
      using scan True by (auto simp: lx_word_def w hs Let_def split: if_splits)
    have prefix: "word = w @ hs @ [CHR 0x22] @ rest_word" if
      "lx_raw_body hs (tl after) = Some (rest_word,rest)" for rest_word
      using scan True quote that
      by (auto simp: lx_word_def w hs Let_def lx_no_suffix_def lx_prepend_def split: if_splits)
    obtain xs where xs: "lx_raw_body hs (tl after) = Some (xs,rest)"
      using scan True quote by (auto simp: lx_word_def w hs Let_def lx_no_suffix_def lx_prepend_def
          Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits if_splits)
    have raw: "w = ''r''" using head prefix[OF xs] True by auto
    show ?thesis by (rule raw_string_token_origin[OF w[unfolded raw] hs quote scan])
  next
    case False
    have "w = ''b'' \<or> w = ''c''" using scan False by (auto simp: lx_word_def w Let_def split: if_splits)
    with scan False head show ?thesis
      by (auto simp: lx_word_def w Let_def lx_no_suffix_def lx_prepend_def
          Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits if_splits)
  qed
qed

lemma decoded_macro_token_origin:
  assumes scan: "lx_next src = Some (LiteralTok,word,tail)"
    and decoded: "read_literal_text word = Some (LStr bytes)"
  shows "macro_string_token_valid word"
proof -
  obtain c cs where src: "src = c # cs" using scan by (cases src; simp add: lx_next_def)
  have head: "hd word = CHR 0x22 \<or> hd word = CHR ''r''" using decoded_string_head[OF decoded] by simp
  show ?thesis
  proof (cases "lx_name_start c")
    case True
    have "lx_word src = Some (LiteralTok,word,tail)"
      using scan by (simp add: lx_next_def src True)
    then show ?thesis by (rule string_word_is_raw[OF _ decoded])
  next
    case False
    note name = False
    show ?thesis
    proof (cases "lx_digit c")
      case True
      have numeric: "lx_numeric (c # cs) = Some (word,tail)"
        using scan by (auto simp: lx_next_def src name True map_option_eq_Some)
      from literal_digit_head[OF True numeric] head True show ?thesis
        by (auto simp: lx_digit_def)
    next
      case False
      note digit = False
      show ?thesis
      proof (cases "c = CHR 0x22")
        case True
        show ?thesis by (rule cooked_string_token_origin[OF scan[unfolded src True]])
      next
        case False
        note quoted = False
        have apos: "c = CHR 0x27" and token: "lx_apo cs = Some (LiteralTok,word,tail)"
          using scan by (auto simp: lx_next_def src name digit quoted map_option_eq_Some split: if_splits)
        from literal_apo_head[OF token] head show ?thesis by auto
      qed
    qed
  qed
qed

end

end
