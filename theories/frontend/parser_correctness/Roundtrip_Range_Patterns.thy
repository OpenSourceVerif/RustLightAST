theory Roundtrip_Range_Patterns
  imports Roundtrip_Match
begin

context begin

fun integer_endpoint where
  "integer_endpoint (LInt _ _) = True"
| "integer_endpoint (LByte _) = True"
| "integer_endpoint _ = False"

definition integer_endpoint_tokens where
  "integer_endpoint_tokens l = (case l of LInt v suffix \<Rightarrow>
      if v < 0 then [ty_sym ''-'',Atom LiteralTok (literal_text (LInt (-v) suffix))]
      else [Atom LiteralTok (literal_text l)]
    | _ \<Rightarrow> [Atom LiteralTok (literal_text l)])"

private lemma read_printed_natural:
  "read_literal_text (literal_text (LInt (int n) suffix)) = Some (LInt (int n) suffix)"
proof (cases suffix)
  case None
  have "literal_text (LInt (int n) None) = decimal_text n"
    by (simp add: integer_text_def optional_text_def del: decimal_text.simps)
  with read_decimal[of n] show ?thesis unfolding None
    by (simp only: read_lit_def lexeme.case lex_kind.case)
next
  case (Some t)
  from read_printed_typed_decimal[of n t] show ?thesis unfolding Some
    by (simp only: read_lit_def lexeme.case lex_kind.case)
qed

private lemma decode_printed_natural:
  "decode_integer (literal_text (LInt (int n) suffix)) = Some (int n,suffix)"
proof -
  obtain c cs where parts: "decimal_text n = c # cs" "lx_digit c"
    using decimal_starts_digit[of n] by blast
  let ?word = "literal_text (LInt (int n) suffix)"
  have head: "?word = c # (cs @ optional_text [] integer_type_text suffix)"
    by (simp add: integer_text_def parts(1) del: decimal_text.simps)
  have safe: "c \<noteq> CHR ''b''" "c \<noteq> CHR ''r''" "c \<noteq> CHR 0x22" "c \<noteq> CHR 0x27"
    using parts(2) by (auto simp: lx_digit_def)
  have read: "read_literal_text ?word =
      map_option (\<lambda>(v,t). LInt v t) (decode_integer ?word)"
    by (subst read_literal_text_def; simp add: head safe Let_def del: literal_text.simps)
  show ?thesis using read_printed_natural[of n suffix] unfolding read
    by (auto simp: map_option_eq_Some split: prod.splits)
qed

lemma read_printed_integer_endpoint:
  assumes "integer_endpoint l"
  shows "read_pattern_integer (integer_endpoint_tokens l) = Some l"
  using assms
proof (cases l)
  case (LInt v suffix)
  show ?thesis
  proof (cases "v < 0")
    case True
    have nat: "int (nat (-v)) = -v" using True by simp
    have part: "decode_integer (literal_text (LInt (-v) suffix)) = Some (-v,suffix)"
      using decode_printed_natural[of "nat (-v)" suffix] unfolding nat .
    show ?thesis unfolding LInt integer_endpoint_tokens_def
      by (simp add: True ty_sym_def part del: literal_text.simps)
  next
    case False
    have nat: "int (nat v) = v" using False by simp
    have part: "read_literal_text (literal_text (LInt v suffix)) = Some (LInt v suffix)"
      using read_printed_natural[of "nat v" suffix] unfolding nat .
    show ?thesis unfolding LInt integer_endpoint_tokens_def
      by (simp add: False part del: literal_text.simps)
  qed
next
  case (LByte b)
  have part: "read_literal_text (literal_text (LByte b)) = Some (LByte b)"
    using read_printed_byte[of b] by (simp only: read_lit_def lexeme.case lex_kind.case)
  show ?thesis unfolding LByte integer_endpoint_tokens_def
    by (simp add: part del: literal_text.simps)
qed simp_all

fun range_operator_tokens where
  "range_operator_tokens HalfOpen = ty_sym ''..''"
| "range_operator_tokens Closed = ty_sym ''..=''"

definition range_pattern_tokens where
  "range_pattern_tokens lo kind hi =
    case_option [] integer_endpoint_tokens lo @ range_operator_tokens kind #
      case_option [] integer_endpoint_tokens hi"

private lemma endpoint_tokens_nonempty:
  "integer_endpoint_tokens l \<noteq> []"
  unfolding integer_endpoint_tokens_def by (cases l; simp split: if_splits)

private lemma endpoint_tokens_no_punctuation:
  "sep \<noteq> ''-'' \<Longrightarrow> ty_sym sep \<notin> set (integer_endpoint_tokens l)"
  unfolding integer_endpoint_tokens_def by (cases l; simp add: ty_sym_def split: if_splits)

private lemma split_plain_when_absent:
  assumes "sep \<notin> set tokens" "sep = Atom tag word"
  shows "split_plain sep tokens = (tokens,[])"
  using assms
proof (induction tokens)
  case Nil
  show ?case by simp
next
  case (Cons t ts)
  have "ty_same_atom sep t = False" using Cons.prems by (cases t; simp)
  then show ?case using Cons by simp
qed

private lemma split_delimited_one_piece:
  assumes "sep \<notin> set tokens" "sep = Atom tag word" "tokens \<noteq> []"
  shows "split_delimited sep tokens = [tokens]"
  using assms
proof (induction tokens)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  have first: "ty_same_atom sep t = False" using Cons.prems by (cases t; simp)
  show ?case
  proof (cases ts)
    case Nil
    show ?thesis unfolding Nil
      by (simp only: split_delimited.simps Let_def first if_False list.case)
  next
    case (Cons next_tok tail)
    have tail: "split_delimited sep ts = [ts]"
      by (rule Cons.IH; use Cons.prems(1,2) Cons in simp_all)
    show ?thesis by (subst split_delimited.simps(2);
        simp only: Let_def first if_False tail list.case)
  qed
qed

lemma read_printed_integer_range:
  assumes endpoint: "case_option True integer_endpoint lo" "case_option True integer_endpoint hi"
    and rust_shape: "if kind = Closed then hi \<noteq> None else lo \<noteq> None \<or> hi \<noteq> None"
  shows "read_pattern (Suc fuel) tab (range_pattern_tokens lo kind hi) = Some (PRange lo kind hi)"
proof -
  let ?left = "case_option [] integer_endpoint_tokens lo"
  let ?right = "case_option [] integer_endpoint_tokens hi"
  let ?ts = "range_pattern_tokens lo kind hi"
  let ?end = "\<lambda>xs. if xs = [] then Some None else map_option Some (read_pattern_integer xs)"
  have sides: "?end ?left = Some lo" "?end ?right = Some hi"
  proof -
    show "?end ?left = Some lo"
      using endpoint(1) read_printed_integer_endpoint endpoint_tokens_nonempty by (cases lo; simp)
    show "?end ?right = Some hi"
      using endpoint(2) read_printed_integer_endpoint endpoint_tokens_nonempty by (cases hi; simp)
  qed
  have nonempty: "?ts \<noteq> []" unfolding range_pattern_tokens_def by simp
  have no_or: "ty_sym ''|'' \<notin> set ?ts"
    using endpoint_tokens_no_punctuation[of "''|''"] by (cases lo; cases hi; cases kind; simp add: range_pattern_tokens_def ty_sym_def)
  have alts: "split_delimited (ty_sym ''|'') ?ts = [?ts]"
    by (rule split_delimited_one_piece[OF no_or _ nonempty]; simp add: ty_sym_def)
  have lower_none: "?left = [] \<longleftrightarrow> lo = None"
    by (cases lo; simp add: endpoint_tokens_nonempty)
  have upper_none: "?right = [] \<longleftrightarrow> hi = None"
    by (cases hi; simp add: endpoint_tokens_nonempty)
  have left_boundary: "ty_sym sep \<notin> set ?left" if "sep \<noteq> ''-''" for sep
    using endpoint_tokens_no_punctuation[OF that] by (cases lo; simp)
  have right_boundary: "ty_sym sep \<notin> set ?right" if "sep \<noteq> ''-''" for sep
    using endpoint_tokens_no_punctuation[OF that] by (cases hi; simp)
  have range: "read_integer_range_pattern ?ts = Some (PRange lo kind hi)"
  proof (cases kind)
    case Closed
    have split: "split_plain (ty_sym ''..='') ?ts = (?left,ty_sym ''..='' # ?right)"
      unfolding Closed range_pattern_tokens_def range_operator_tokens.simps
      by (rule split_plain_before_separator[OF _ left_boundary]; simp add: ty_sym_def)
    have nonempty_upper: "?right \<noteq> []" using rust_shape unfolding Closed upper_none by simp
    show ?thesis unfolding read_integer_range_pattern_def Closed
      by (simp only: Let_def split[unfolded Closed] prod.case list.case if_not_P[OF nonempty_upper]
           sides(1) sides(2)[unfolded if_not_P[OF nonempty_upper]] Option.bind.simps)
  next
    case HalfOpen
    have closed: "ty_sym ''..='' \<notin> set ?ts"
      unfolding HalfOpen range_pattern_tokens_def
      using left_boundary[of "''..=''"] right_boundary[of "''..=''"] by (simp add: ty_sym_def)
    have no_closed: "split_plain (ty_sym ''..='') ?ts = (?ts,[])"
      by (rule split_plain_when_absent[OF closed]; simp add: ty_sym_def)
    have split: "split_plain (ty_sym ''..'') ?ts = (?left,ty_sym ''..'' # ?right)"
      unfolding HalfOpen range_pattern_tokens_def range_operator_tokens.simps
      by (rule split_plain_before_separator[OF _ left_boundary]; simp add: ty_sym_def)
    have nonempty_sides: "\<not> (?left = [] \<and> ?right = [])"
      using rust_shape unfolding HalfOpen lower_none upper_none by simp
    show ?thesis unfolding read_integer_range_pattern_def HalfOpen
      by (simp only: Let_def no_closed[unfolded HalfOpen] split[unfolded HalfOpen] prod.case list.case
           if_not_P[OF nonempty_sides] sides Option.bind.simps)
  qed
  show ?thesis by (subst read_pattern.simps(2); simp add: alts range Let_def del: read_pattern.simps)
qed

private lemma decimal_digits_only:
  "list_all lx_digit (decimal_text n)"
proof (induction n rule: less_induct)
  case (less n)
  have digit: "lx_digit (''0123456789'' ! (n mod 10))"
    using nth_mem[of "n mod 10" "''0123456789''"] by (simp add: lx_digit_def)
  show ?case
  proof (cases "n < 10")
    case True
    show ?thesis by (subst decimal_text.simps; simp only: Let_def True if_True list_all_simps digit simp_thms)
  next
    case False
    have smaller: "n div 10 < n" using False by simp
    from less.IH[OF smaller] False show ?thesis
      by (subst decimal_text.simps; simp add: Let_def digit list_all_append)
  qed
qed

private lemma decimal_lx_after_dot:
  "lx_next (decimal_text n @ CHR ''.'' # rest) =
    Some (LiteralTok,decimal_text n,CHR ''.'' # rest)"
proof -
  let ?word = "decimal_text n"
  let ?dot = "CHR ''.''"
  let ?after = "?dot # rest"
  obtain c cs where head: "?word = c # cs" "lx_digit c"
    using decimal_starts_digit[of n] by blast
  have digit: "list_all lx_digit ?word" by (rule decimal_digits_only)
  have stop: "\<not> lx_num_char ?dot" "\<not> lx_name_char ?dot"
    by (simp_all add: lx_num_char_def lx_name_char_def lx_name_start_def lx_digit_def)
  have take: "list_all lx_num_char digits \<Longrightarrow>
      lx_span lx_num_char (digits @ ?after) = (digits,?after)" for digits
    using stop(1) by (induction digits; simp add: lx_span_def)
  have span: "lx_span lx_num_char (?word @ ?after) = (?word,?after)"
    by (rule take; use digit in \<open>simp add: lx_num_char_def list_all_iff\<close>)
  have suffix: "lx_span lx_name_char ?after = ([],?after)"
    using stop(2) by (simp add: lx_span_def)
  have nonradix: "take 2 (?word @ ?after) \<notin> set [''0b'', ''0o'', ''0x'']"
  proof (cases cs)
    case Nil
    show ?thesis unfolding head(1) Nil by simp
  next
    case (Cons d ds)
    have "lx_digit d" using digit unfolding head(1) Cons by simp
    then show ?thesis unfolding head(1) Cons by (auto simp: lx_digit_def)
  qed
  have number: "lx_numeric (?word @ ?after) = Some (?word,?after)"
    unfolding lx_numeric_def Let_def using nonradix span suffix
    by (simp add: lx_decimal_def lx_number_suffix_def del: decimal_text.simps)
  have not_name: "\<not> lx_name_start c" using head(2) by (auto simp: lx_digit_def lx_name_start_def)
  show ?thesis using number head(2) not_name unfolding head(1) append_Cons
    by (simp add: lx_next_def del: lx_numeric_def)
qed

private lemma scan_decimal_before_dot:
  "lx_scan (Suc fuel) (decimal_text n @ CHR ''.'' # rest) a st =
   lx_scan fuel (CHR ''.'' # rest) (Atom LiteralTok (decimal_text n) # a) st"
proof -
  obtain c cs where head: "decimal_text n = c # cs" "lx_digit c" using decimal_starts_digit[of n] by blast
  have safe: "\<not> lx_space c" using head(2) by (auto simp: lx_digit_def lx_space_def)
  show ?thesis unfolding head(1) append_Cons
    using decimal_lx_after_dot[of n rest, unfolded head(1) append_Cons]
    by (subst lx_scan.simps; simp add: safe spelling_view_def del: lx_scan.simps)
qed

private lemma scan_range_closed:
  "lx_scan (Suc fuel) (''..='' @ rest) a st =
   lx_scan fuel rest (ty_sym ''..='' # a) st"
  by (subst lx_scan.simps;
      simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def lx_name_start_def lx_digit_def
          spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

private lemma scan_range_half_open:
  assumes "c \<noteq> CHR ''=''" "c \<noteq> CHR ''.''"
  shows "lx_scan (Suc fuel) (''..'' @ c # rest) a st =
   lx_scan fuel (c # rest) (ty_sym ''..'' # a) st"
  using assms by (subst lx_scan.simps;
      simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def lx_name_start_def lx_digit_def
          spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

fun range_endpoint_steps where
  "range_endpoint_steps (LInt v suffix) = (if v < 0 then 2 else 1)"
| "range_endpoint_steps _ = 1"

definition range_boundary where
  "range_boundary c = (c = CHR ''.'' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or>
       c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']'')"

private lemma positive_integer_layout:
  "0 \<le> v \<Longrightarrow> literal_text (LInt v ty) = decimal_text (nat v) @ optional_text [] integer_type_text ty"
  by (simp add: integer_text_def)

private lemma first_positive_integer:
  assumes "0 \<le> v"
  obtains c cs where "literal_text (LInt v ty) = c # cs" "lx_digit c"
proof -
  obtain c cs where layout: "decimal_text (nat v) = c # cs" and digit: "lx_digit c"
    using decimal_starts_digit[of "nat v"] by blast
  show thesis by (rule that[OF _ digit]; simp only: positive_integer_layout[OF assms] layout append_Cons)
qed

private lemma scan_nonnegative_pattern_integer:
  assumes nonnegative: "0 \<le> v" and c: "range_boundary c"
  shows "lx_scan (Suc n) (literal_text (LInt v ty) @ c # rest) a st =
      lx_scan n (c # rest) (Atom LiteralTok (literal_text (LInt v ty)) # a) st"
proof (cases ty)
  case None
  have layout: "literal_text (LInt v ty) = decimal_text (nat v)"
    unfolding None using positive_integer_layout[OF nonnegative, of None] by (simp add: optional_text_def del: decimal_text.simps)
  show ?thesis
  proof (cases "c = CHR ''.''")
    case True
    show ?thesis unfolding True layout by (rule scan_decimal_before_dot)
  next
    case False
    show ?thesis unfolding layout by (rule scan_decimal; use c False in \<open>simp add: range_boundary_def\<close>)
  qed
next
  case (Some t)
  have "v = int (nat v)" using nonnegative by simp
  moreover have "\<not> lx_name_char c" using c by (auto simp: range_boundary_def lx_name_char_def lx_name_start_def lx_digit_def)
  ultimately show ?thesis unfolding Some by (metis scan_printed_typed_decimal)
qed

private lemma scan_pattern_range_endpoint:
  assumes endpoint: "integer_endpoint l" and c: "range_boundary c"
  shows "lx_scan (range_endpoint_steps l + n) (literal_text l @ c # rest) a st =
      lx_scan n (c # rest) (rev (integer_endpoint_tokens l) @ a) st"
  using endpoint
proof (cases l)
  case (LInt v ty)
  show ?thesis
  proof (cases "v < 0")
    case False
    show ?thesis using scan_nonnegative_pattern_integer[where v=v and ty=ty, OF _ c, of n rest a st] False
      unfolding LInt by (simp add: integer_endpoint_tokens_def)
  next
    case True
    have positive: "0 \<le> - v" using True by simp
    obtain head tail where first: "literal_text (LInt (-v) ty) = head # tail" "lx_digit head"
      by (rule first_positive_integer[OF positive])
    have no_join: "head \<noteq> CHR ''=''" "head \<noteq> CHR ''>''" using first(2) by (auto simp: lx_digit_def)
    have layout: "literal_text (LInt v ty) = unary_text OpNeg @ literal_text (LInt (-v) ty)"
      using True positive by (simp add: integer_text_def)
    let ?right = "literal_text (LInt (-v) ty) @ c # rest"
    let ?start = "ty_sym ''-'' # a"
    have sign: "lx_scan (Suc (Suc n)) (unary_text OpNeg @ ?right) a st = lx_scan (Suc n) ?right ?start st"
      using scan_unary_prefix[OF no_join, of "Suc n" OpNeg "tail @ c # rest" a st] unfolding first(1)
      by (simp only: unary_text.simps append_Cons)
    show ?thesis using trans[OF sign scan_nonnegative_pattern_integer[OF positive c, where ty=ty and n=n and rest=rest and a="?start" and st=st]]
      unfolding LInt layout integer_endpoint_tokens_def
      by (simp only: lit.case True if_True range_endpoint_steps.simps numeral_2_eq_2 add_Suc add_0 rev.simps append_Cons append_Nil append_assoc)
  qed
next
  case (LByte b)
  have "\<not> lx_name_start c" using c by (auto simp: range_boundary_def lx_name_start_def)
  then show ?thesis unfolding LByte using scan_printed_byte_before_punctuation[of c n b rest a st]
    by (simp add: integer_endpoint_tokens_def)
qed simp_all

definition optional_endpoint_text where
  "optional_endpoint_text endp = case_option [] literal_text endp"

definition optional_endpoint_steps where
  "optional_endpoint_steps endp = case_option 0 range_endpoint_steps endp"

private lemma scan_optional_range_endpoint:
  assumes p: "all_opt integer_endpoint endp" and c: "range_boundary c"
  shows "lx_scan (optional_endpoint_steps endp + n) (optional_endpoint_text endp @ c # rest) a st =
      lx_scan n (c # rest) (rev (case_option [] integer_endpoint_tokens endp) @ a) st"
  using p by (cases endp; simp add: optional_endpoint_steps_def optional_endpoint_text_def all_opt_def
       scan_pattern_range_endpoint[OF _ c] del: lx_scan.simps)

private lemma first_range_endpoint:
  assumes p: "integer_endpoint l"
  obtains c cs where "literal_text l = c # cs" "\<not> lx_space c" "c \<noteq> CHR ''.''" "c \<noteq> CHR ''=''"
proof (cases l)
  case (LInt v t)
  show thesis
  proof (cases "v < 0")
    case True
    show thesis using True
      by (intro that[unfolded LInt, of "CHR ''-''" "decimal_text (nat (abs v)) @ optional_text [] integer_type_text t"];
          simp add: integer_text_def lx_space_def)
  next
    case False
    then have positive: "0 \<le> v" by simp
    obtain c cs where first: "literal_text (LInt v t) = c # cs" "lx_digit c"
      by (rule first_positive_integer[OF positive])
    from first show thesis by (intro that[unfolded LInt, OF first(1)]; auto simp: lx_digit_def lx_space_def)
  qed
next
  case (LByte b)
  show thesis by (rule that[unfolded LByte, of "CHR ''b''"]; simp add: lx_space_def)
qed (use p in auto)

definition printed_integer_range_steps where
  "printed_integer_range_steps lo hi = optional_endpoint_steps lo + 1 + optional_endpoint_steps hi"

private lemma printed_integer_range_text:
  "pattern_text tab (PRange lo kind hi) = optional_endpoint_text lo @
    (case kind of HalfOpen \<Rightarrow> ''..'' | Closed \<Rightarrow> ''..='') @ optional_endpoint_text hi"
  by (cases lo; cases hi; simp add: pattern_text_def optional_endpoint_text_def optional_text_def)

lemma scan_printed_integer_range:
  assumes lo: "all_opt integer_endpoint lo" and hi: "all_opt integer_endpoint hi"
  shows "scans_as (printed_integer_range_steps lo hi) (pattern_text tab (PRange lo kind hi)) (range_pattern_tokens lo kind hi)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n :: nat and c :: char and rest :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
  assume boundary: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  let ?r = "optional_endpoint_text hi @ c # rest"
  let ?p = "case kind of HalfOpen \<Rightarrow> ''..'' | Closed \<Rightarrow> ''..=''"
  let ?n = "optional_endpoint_steps hi + n"
  let ?a = "rev (case_option [] integer_endpoint_tokens lo) @ a"
  let ?b = "range_operator_tokens kind # ?a"
  have safe: "range_boundary c" "range_boundary (CHR ''.'')" using boundary by (auto simp: range_boundary_def)
  obtain h hs where r: "?r = h # hs" "h \<noteq> CHR ''.''" "h \<noteq> CHR ''=''"
  proof (cases hi)
    case None
    then show thesis using boundary by (intro that[of c rest]; auto simp: optional_endpoint_text_def)
  next
    case (Some l)
    then have "integer_endpoint l" using hi by (simp add: all_opt_def)
    then obtain h hs where h: "literal_text l = h # hs" "h \<noteq> CHR ''.''" "h \<noteq> CHR ''=''"
      using first_range_endpoint by blast
    have "?r = h # (hs @ c # rest)" unfolding Some optional_endpoint_text_def option.case h(1)
      by (simp only: append_Cons)
    then show thesis by (rule that[OF _ h(2,3)])
  qed
  have left: "lx_scan (optional_endpoint_steps lo + Suc ?n) (optional_endpoint_text lo @ ?p @ ?r) a st =
      lx_scan (Suc ?n) (?p @ ?r) ?a st"
    using scan_optional_range_endpoint[OF lo safe(2), of "Suc ?n"] by (cases kind; simp only: range_k.case append_Cons append_Nil)
  have marker: "lx_scan (Suc ?n) (?p @ ?r) ?a st = lx_scan ?n ?r ?b st"
  proof (cases kind)
    case HalfOpen
    then show ?thesis unfolding HalfOpen r(1) by (simp only: range_k.case range_operator_tokens.simps scan_range_half_open[OF r(3,2)])
  next
    case Closed
    then show ?thesis unfolding Closed by (simp only: range_k.case range_operator_tokens.simps scan_range_closed)
  qed
  have right: "lx_scan ?n ?r ?b st = lx_scan n (c # rest) (rev (case_option [] integer_endpoint_tokens hi) @ ?b) st"
    by (rule scan_optional_range_endpoint[OF hi safe(1)])
  have cost: "printed_integer_range_steps lo hi + n = optional_endpoint_steps lo + Suc ?n"
    unfolding printed_integer_range_steps_def by arith
  have scan_result: "lx_scan (optional_endpoint_steps lo + Suc ?n) (optional_endpoint_text lo @ ?p @ ?r) a st =
       lx_scan n (c # rest) (rev (range_pattern_tokens lo kind hi) @ a) st"
    using trans[OF left trans[OF marker right]] unfolding range_pattern_tokens_def
    by (simp only: append_assoc rev_append rev.simps append_Cons append_Nil)
  have layout: "pattern_text tab (PRange lo kind hi) @ c # rest = optional_endpoint_text lo @ ?p @ ?r"
    by (simp only: printed_integer_range_text append_assoc)
  show "lx_scan (printed_integer_range_steps lo hi + n) (pattern_text tab (PRange lo kind hi) @ c # rest) a st =
     lx_scan n (c # rest) (rev (range_pattern_tokens lo kind hi) @ a) st"
    by (subst cost, subst layout, rule scan_result)
qed


definition supported_integer_range where
  "supported_integer_range lo kind hi =
     (all_opt integer_endpoint lo \<and> all_opt integer_endpoint hi \<and>
      (if kind = Closed then hi \<noteq> None else lo \<noteq> None \<or> hi \<noteq> None))"

definition printed_integer_range_form where
  "printed_integer_range_form lo kind hi =
     \<lparr>match_pattern_ast = PRange lo kind hi, match_pattern_text = pattern_text initial_symtab (PRange lo kind hi),
      match_pattern_tokens = range_pattern_tokens lo kind hi, match_pattern_steps = printed_integer_range_steps lo hi\<rparr>"


private lemma optional_range_endpoint_cost:
  assumes p: "all_opt integer_endpoint endp"
  shows "optional_endpoint_steps endp \<le> length (optional_endpoint_text endp)"
proof (cases endp)
  case None
  then show ?thesis by (simp add: optional_endpoint_steps_def optional_endpoint_text_def)
next
  case (Some l)
  have l: "integer_endpoint l" using p unfolding Some all_opt_def by simp
  obtain c cs where layout: "literal_text l = c # cs" using first_range_endpoint[OF l] by blast
  have one: "1 \<le> length (literal_text l)" by (simp only: layout length_Cons; arith)
  have len: "range_endpoint_steps l \<le> length (literal_text l)"
  proof (cases l)
    case (LInt v ty)
    show ?thesis
    proof (cases "v < 0")
      case False
      show ?thesis unfolding LInt range_endpoint_steps.simps if_not_P[OF False]
        using one[unfolded LInt] .
    next
      case True
      have positive: "0 \<le> -v" using True by arith
      obtain d ds where head: "literal_text (LInt (-v) ty) = d # ds"
        using first_positive_integer[OF positive] by blast
      have negative_layout: "literal_text (LInt v ty) = CHR ''-'' # literal_text (LInt (-v) ty)"
        using True positive by (simp add: integer_text_def del: decimal_text.simps)
      show ?thesis unfolding LInt range_endpoint_steps.simps if_P[OF True] negative_layout head
        by (simp only: length_Cons; arith)
    qed
  qed (use one in \<open>simp_all only: range_endpoint_steps.simps\<close>)
  show ?thesis unfolding Some using len by (simp only: optional_endpoint_steps_def optional_endpoint_text_def option.case)
qed


private lemma range_tokens_no_names:
  assumes "supported_integer_range lo kind hi"
  shows "concat (map token_names (range_pattern_tokens lo kind hi)) = []"
proof -
  have endpoint: "concat (map token_names (case_option [] integer_endpoint_tokens p)) = []"
    if "all_opt integer_endpoint p" for p
    by (cases p; simp add: integer_endpoint_tokens_def ty_sym_def split: lit.splits if_splits)
  have "all_opt integer_endpoint lo" "all_opt integer_endpoint hi"
    using assms unfolding supported_integer_range_def by simp_all
  then show ?thesis using endpoint
    unfolding range_pattern_tokens_def by (cases kind; simp add: ty_sym_def)
qed


lemma integer_range_form_names_known:
  "supported_integer_range lo kind hi \<Longrightarrow>
    printed_token_names_known tab (match_pattern_tokens (printed_integer_range_form lo kind hi))"
  by (simp only: printed_integer_range_form_def match_rendered_pattern.select_convs
      printed_token_names_known_def range_tokens_no_names list_all_simps)


lemma integer_range_form_valid:
  assumes scope: "supported_integer_range lo kind hi"
  shows "match_rendered_pattern_valid tab (printed_integer_range_form lo kind hi)"
proof -
  let ?p = "PRange lo kind hi"
  let ?tokens = "range_pattern_tokens lo kind hi"
  let ?text = "pattern_text tab ?p"
  let ?steps = "printed_integer_range_steps lo hi"
  have lo: "all_opt integer_endpoint lo" and hi: "all_opt integer_endpoint hi"
    and shape: "if kind = Closed then hi \<noteq> None else lo \<noteq> None \<or> hi \<noteq> None"
    using scope unfolding supported_integer_range_def by blast+
  have read: "read_pattern n tab ?tokens = Some ?p" if n: "weight ?tokens + 1 \<le> n" for n
  proof -
    obtain k where n: "n = Suc k" using n by (cases n; simp)
    show ?thesis unfolding n
      using read_printed_integer_range[OF _ _ shape] lo hi by (simp add: all_opt_def)
  qed
  have known: "token_name ''if'' \<notin> set ?tokens"
    using range_tokens_no_names[OF scope] by (auto simp: token_name_def list_all_iff)
  have different: "ty_sym ''=>'' \<notin> set ?tokens"
    by (cases lo; cases hi; cases kind; auto simp: range_pattern_tokens_def ty_sym_def integer_endpoint_tokens_def
      split: lit.splits if_splits)
  have first: "\<not> ty_starts (ty_sym ''|'') ?tokens"
    by (cases lo; cases kind; auto simp: range_pattern_tokens_def ty_sym_def integer_endpoint_tokens_def
      split: lit.splits if_splits)
  have start: "\<exists>c cs. ?text = c # cs \<and> \<not> lx_space c"
  proof (cases lo)
    case None
    then show ?thesis unfolding printed_integer_range_text optional_endpoint_text_def by (cases kind; simp add: lx_space_def)
  next
    case (Some l)
    have endpoint: "integer_endpoint l" using lo unfolding Some all_opt_def by simp
    obtain c cs where literal_layout: "literal_text l = c # cs" and nonspace: "\<not> lx_space c"
      by (rule first_range_endpoint[OF endpoint]; simp)
    have result_layout: "?text = c # (cs @ (case kind of HalfOpen \<Rightarrow> ''..'' | Closed \<Rightarrow> ''..='') @ optional_endpoint_text hi)"
      unfolding printed_integer_range_text Some
      by (simp only: optional_endpoint_text_def option.case literal_layout append_Cons)
    show ?thesis using result_layout nonspace by blast
  qed
  have cost: "?steps \<le> length ?text"
    using optional_range_endpoint_cost[OF lo] optional_range_endpoint_cost[OF hi]
    unfolding printed_integer_range_steps_def printed_integer_range_text by (cases kind; simp; arith)
  have lex: "scans_as ?steps ?text ?tokens"
    by (rule scan_printed_integer_range[OF lo hi])
  have name: "pattern_text initial_symtab ?p = ?text"
    by (simp only: printed_integer_range_text)
  show ?thesis unfolding match_rendered_pattern_valid_def printed_integer_range_form_def
    using read known different first start cost lex name
    by (simp only: match_rendered_pattern.select_convs name simp_thms; blast)
qed

private lemma source_integer_endpoint:
  "read_pattern_integer ts = Some l \<Longrightarrow> integer_endpoint l"
  by (induction ts rule: read_pattern_integer.induct;
      auto simp: map_option_eq_Some split: option.splits lit.splits prod.splits if_splits)

private lemma source_optional_integer_endpoint:
  assumes "(if ts = [] then Some None else map_option Some (read_pattern_integer ts)) = Some l"
  shows "all_opt integer_endpoint l" "ts = [] \<longleftrightarrow> l = None"
  using assms source_integer_endpoint by (cases ts; auto simp: all_opt_def map_option_eq_Some)+

private lemma parsed_integer_range_supported:
  assumes "read_integer_range_pattern tokens = Some (PRange lo kind hi)"
  shows "supported_integer_range lo kind hi"
proof -
  let ?source_endpoint = "\<lambda>ts. if ts = [] then Some None else map_option Some (read_pattern_integer ts)"
  obtain first closed where closed: "split_plain (ty_sym ''..='') tokens = (first,closed)"
    by (cases "split_plain (ty_sym ''..='') tokens")
  show ?thesis
  proof (cases closed)
    case (Cons op upper)
    have ends: "?source_endpoint first = Some lo" "?source_endpoint upper = Some hi"
      and shape: "kind = Closed" "upper \<noteq> []"
      using assms unfolding read_integer_range_pattern_def Let_def closed Cons
      by (auto simp: Option.bind_eq_Some_conv split: if_splits)
    show ?thesis unfolding supported_integer_range_def shape(1)
      using source_optional_integer_endpoint[OF ends(1)] source_optional_integer_endpoint[OF ends(2)] shape(2)
      by simp
  next
    case Nil
    obtain lower half where half: "split_plain (ty_sym ''..'') tokens = (lower,half)"
      by (cases "split_plain (ty_sym ''..'') tokens")
    obtain op upper where h: "half = op # upper"
      using assms unfolding read_integer_range_pattern_def Let_def closed Nil half
      by (cases half; simp)
    have pair: "?source_endpoint lower = Some lo" "?source_endpoint upper = Some hi"
      and shape: "kind = HalfOpen" "\<not> (lower = [] \<and> upper = [])"
      using assms unfolding read_integer_range_pattern_def Let_def closed Nil half h
      by (auto simp: Option.bind_eq_Some_conv split: if_splits)
    show ?thesis unfolding supported_integer_range_def shape(1)
      using source_optional_integer_endpoint[OF pair(1)] source_optional_integer_endpoint[OF pair(2)] shape(2)
      by simp
  qed
qed

private lemma other_pattern_reader_cannot_make_range:
  "other_pattern_reader tab k parse tokens \<noteq> Some (PRange lo kind hi)"
proof -
  let ?p = "PRange lo kind hi"
  have tail: "(generic_args k tab suffix \<bind> (\<lambda>(ts, tail).
             if ts = [] \<or> \<not> ty_starts (ty_sym ''::'') tail then None
             else map_option (PAssocUnit (source_path path) ts) (whole (take_name tab) (tl tail)))) \<noteq> Some ?p"
    for path suffix
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: if_splits prod.splits)
  show ?thesis unfolding other_pattern_reader_def
    by (auto simp: tail map_option_eq_Some Option.bind_eq_Some_conv comp_def Let_def
        split: prod.splits list.splits lexeme.splits delim.splits option.splits pat.splits)
qed

lemma source_pattern_range_supported:
  assumes "read_pattern n tab tokens = Some (PRange lo kind hi)"
  shows "supported_integer_range lo kind hi"
  using assms
proof (induction n arbitrary: tokens)
  case 0
  then show ?case by simp
next
  case (Suc n)
  let ?p = "PRange lo kind hi"
  have origin: "read_integer_range_pattern tokens = Some ?p \<or>
      (\<exists>ts. tokens = [Group Round ts] \<and> read_pattern n tab ts = Some ?p)"
    using Suc.prems
    apply (subst (asm) read_pattern.simps(2))
    apply (fold other_pattern_reader_def)
    by (auto simp: other_pattern_reader_cannot_make_range Let_def map_option_eq_Some comp_def ty_sym_def
       split: list.splits option.splits lexeme.splits lex_kind.splits delim.splits if_splits prod.splits
       del: read_pattern.simps)
  then show ?case using parsed_integer_range_supported Suc.IH by blast
qed
end

end
