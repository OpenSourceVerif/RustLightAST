theory Roundtrip_Source_Tokens
  imports Roundtrip_Name_Lexer Roundtrip_Symbols Roundtrip_Macro_Tokens
begin

context begin

private lemma identifier_span:
  assumes "lx_starts lx_name_start input"
  shows "simple_identifier (fst (lx_span lx_name_char input))"
proof -
  obtain c cs where input: "input = c # cs" and first: "lx_name_start c"
    using assms by (cases input) auto
  have letter: "lx_name_char c" using first by (simp add: lx_name_char_def)
  have rest: "list_all lx_name_char (takeWhile lx_name_char cs)"
    by (induction cs; simp_all)
  show ?thesis unfolding input
    by (simp add: lx_span_def simple_identifier_def letter first rest)
qed

private lemma word_result_is_identifier:
  assumes start: "lx_starts lx_name_start input"
      and word: "lx_word input = Some (NameTok,s,tail)"
  shows "printed_identifier s"
proof -
  obtain w rest where part: "lx_span lx_name_char input = (w,rest)" by (cases "lx_span lx_name_char input")
  have plain: "simple_identifier w" using identifier_span[OF start] unfolding part by simp
  show ?thesis
  proof (cases "w \<in> set [''r'', ''br'', ''cr'']")
    case True
    note raw_word = True
    obtain hs after where hashes: "lx_span ((=) (CHR ''#'')) rest = (hs,after)"
      by (cases "lx_span ((=) (CHR ''#'')) rest")
    show ?thesis
    proof (cases "lx_starts ((=) (CHR 0x22)) after")
      case True
      have raw: "lx_word input =
          (if length hs > 255 then None else Option.bind (lx_raw_body hs (tl after)) (\<lambda>chunk.
            if w = ''br'' \<and> list_ex digit7 (fst chunk) then None else
            map_option (Pair LiteralTok) (lx_no_suffix (lx_prepend (w @ hs @ [CHR 0x22]) chunk))))"
        by (simp only: lx_word_def Let_def part hashes prod.case \<open>w \<in> set _\<close> True if_True)
      from word show ?thesis unfolding raw
        by (auto simp: Option.bind_eq_Some_conv split: option.splits if_splits)
    next
      case False
      note unquoted = False
      show ?thesis
      proof (cases "w = ''r'' \<and> hs = ''#'' \<and> lx_starts lx_name_start after")
        case True
        then have start: "lx_starts lx_name_start after" by simp
        have lexed: "lx_word input = Some (NameTok, lx_prepend ''r#'' (lx_span lx_name_char after))"
          by (simp only: lx_word_def Let_def part hashes prod.case if_P[OF raw_word] if_not_P[OF unquoted] if_P[OF True])
        have s: "s = ''r#'' @ fst (lx_span lx_name_char after)"
          using word lexed by (simp add: lx_prepend_def)
        show ?thesis unfolding s printed_identifier_def using identifier_span[OF start] by blast
      next
        case False
        have lexed: "lx_word input = Some (NameTok,w,rest)"
          by (simp only: lx_word_def Let_def part hashes prod.case if_P[OF raw_word] if_not_P[OF unquoted] if_not_P[OF False])
        with word have "s = w" by simp
        then show ?thesis using plain unfolding printed_identifier_def by simp
      qed
    qed
  next
    case False
    then have "s = w" using word unfolding lx_word_def part prod.case
      by (auto simp: Option.bind_eq_Some_conv split: option.splits if_splits)
    then show ?thesis using plain unfolding printed_identifier_def by simp
  qed
qed

definition printed_lifetime where
  "printed_lifetime s = (\<exists>w. s = CHR 0x27 # w \<and> printed_identifier w)"

lemma printed_lifetime_prefix:
  "printed_lifetime s \<Longrightarrow> hd s = CHR 0x27"
  by (auto simp: printed_lifetime_def)

private lemma apo_result_is_lifetime:
  assumes "lx_apo input = Some (NameTok,s,tail)"
  shows "printed_lifetime s"
proof (cases "lx_starts lx_name_start input")
  case True
  obtain w rest where part: "lx_span lx_name_char input = (w,rest)" by (cases "lx_span lx_name_char input")
  have ident: "simple_identifier w" using identifier_span[OF True] unfolding part by simp
  show ?thesis
  proof (cases "lx_starts ((=) (CHR 0x27)) rest")
    case True
    with assms show ?thesis unfolding lx_apo_def part
      using \<open>lx_starts lx_name_start input\<close>
      by (auto simp: Option.bind_eq_Some_conv split: if_splits option.splits)
  next
    case False
    note unquoted = False
    show ?thesis
    proof (cases "w = ''r'' \<and> lx_starts ((=) (CHR ''#'')) rest \<and> lx_starts lx_name_start (tl rest)")
      case True
      then have start: "lx_starts lx_name_start (tl rest)" by simp
      have raw: "s = CHR 0x27 # (''r#'' @ fst (lx_span lx_name_char (tl rest)))"
        using assms unfolding lx_apo_def part
        using \<open>lx_starts lx_name_start input\<close> unquoted True
        by (simp add: lx_prepend_def)
      show ?thesis unfolding raw printed_lifetime_def printed_identifier_def
        using identifier_span[OF start] by blast
    next
      case False
      have "s = CHR 0x27 # w"
        using assms unfolding lx_apo_def part
        using \<open>lx_starts lx_name_start input\<close> unquoted False by simp
      then show ?thesis using ident unfolding printed_lifetime_def printed_identifier_def by blast
    qed
  qed
next
  case False
  then show ?thesis using assms by (auto simp: lx_apo_def split: option.splits)
qed

private lemma next_name_spelling:
  assumes "lx_next src = Some (NameTok,s,tail)"
  shows "printed_identifier s \<or> printed_lifetime s"
proof (cases src)
  case Nil
  then show ?thesis using assms by (simp add: lx_next_def)
next
  case (Cons c cs)
  show ?thesis
  proof (cases "lx_name_start c")
    case True
    have word: "lx_word src = Some (NameTok,s,tail)" using assms True unfolding Cons lx_next_def by simp
    have start: "lx_starts lx_name_start src" unfolding Cons using True by simp
    show ?thesis using word_result_is_identifier[OF start word] by blast
  next
    case False
    have apo: "c = CHR 0x27 \<and> lx_apo cs = Some (NameTok,s,tail)"
      using assms False unfolding Cons lx_next_def
      by (auto simp: Option.bind_eq_Some_conv split: option.splits prod.splits if_splits)
    from apo_result_is_lifetime[OF apo[THEN conjunct2]] show ?thesis by blast
  qed
qed

private lemma no_suffix_keeps_text:
  "lx_no_suffix (s,tail) = Some (word,rest) \<Longrightarrow> word = s"
  by (auto simp: lx_no_suffix_def split: if_splits)

private lemma quoted_spelling_ends:
  assumes "lx_quoted bytes q input = Some (body,rest)"
  shows "body \<noteq> [] \<and> last body = q"
  using assms
  by (induction bytes q input arbitrary: body rest rule: lx_quoted.induct;
      auto simp: map_option_eq_Some lx_prepend_def split: if_splits option.splits list.splits)

private lemma apo_literal_ends:
  assumes "lx_apo input = Some (LiteralTok,word,rest)"
  shows "last word = CHR 0x27"
proof (cases "lx_starts lx_name_start input")
  case True
  obtain w more where span: "lx_span lx_name_char input = (w,more)" by (cases "lx_span lx_name_char input")
  from assms show ?thesis unfolding lx_apo_def span
    using True by (auto simp: map_option_eq_Some dest: no_suffix_keeps_text split: if_splits)
next
  case False
  obtain body tail where quoted: "lx_quoted False (CHR 0x27) input = Some (body,tail)"
    and result: "lx_no_suffix (CHR 0x27 # body,tail) = Some (word,rest)"
    using assms unfolding lx_apo_def if_not_P[OF False] lx_char_literal_def
    by (auto simp: map_option_eq_Some split: option.splits prod.splits if_splits)
  from quoted_spelling_ends[OF quoted] no_suffix_keeps_text[OF result] show ?thesis by simp
qed

private lemma word_literal_starts:
  assumes "lx_starts lx_name_start input" and read: "lx_word input = Some (LiteralTok,s,tail)"
  shows "hd s \<noteq> CHR 0x27"
proof -
  obtain w rest where part: "lx_span lx_name_char input = (w,rest)" by (cases "lx_span lx_name_char input")
  obtain c cs where w: "w = c # cs" "lx_name_start c"
    using identifier_span[OF assms(1)] unfolding part fst_conv simple_identifier_def by (cases w; auto)
  have safe: "c \<noteq> CHR 0x27" using w(2) by (auto simp: lx_name_start_def)
  show ?thesis
    using read unfolding lx_word_def part
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some lx_prepend_def w(1) safe
        dest: no_suffix_keeps_text split: prod.splits if_splits)
qed

private lemma numeric_suffix_keeps_head:
  assumes "lx_number_suffix floats (digits,after) = Some (s,tail)" "digits \<noteq> []"
  shows "hd s = hd digits"
proof -
  obtain suffix more where span: "lx_span lx_name_char after = (suffix,more)" by (cases "lx_span lx_name_char after")
  have s: "s = digits @ suffix" using assms(1) unfolding lx_number_suffix_def Let_def span prod.case
    by (auto split: if_splits)
  show ?thesis unfolding s using assms(2) by (cases digits; simp)
qed

private lemma numeric_literal_starts:
  assumes digit: "lx_digit c" and read: "lx_numeric (c # cs) = Some (s,tail)"
  shows "hd s \<noteq> CHR 0x27"
proof -
  have safe: "c \<noteq> CHR 0x27" using digit by (auto simp: lx_digit_def)
  let ?tag = "take 2 (c # cs)"
  show ?thesis
  proof (cases "?tag \<in> set [''0b'', ''0o'', ''0x'']")
    case True
    let ?allowed = "if ?tag = ''0b'' then ''01'' else if ?tag = ''0o'' then ''01234567'' else ''0123456789abcdefABCDEF''"
    obtain ds rest where span: "lx_span (\<lambda>d. d = CHR ''_'' \<or> d \<in> set ?allowed) (drop 2 (c # cs)) = (ds,rest)"
      by (cases "lx_span (\<lambda>d. d = CHR ''_'' \<or> d \<in> set ?allowed) (drop 2 (c # cs))")
    have suffix: "lx_number_suffix False (?tag @ ds,rest) = Some (s,tail)"
      using read unfolding lx_numeric_def Let_def if_P[OF True] span prod.case by (split if_split_asm; simp_all)
    have "hd s = c" using numeric_suffix_keeps_head[OF suffix] by simp
    then show ?thesis using safe by simp
  next
    case False
    obtain ds rest where span: "lx_span lx_num_char cs = (ds,rest)" by (cases "lx_span lx_num_char cs")
    have prefix: "lx_span lx_num_char (c # cs) = (c # ds,rest)"
      using span digit by (auto simp: lx_span_def lx_num_char_def)
    have suffix: "lx_number_suffix False (c # ds,rest) = Some (s,tail)"
      using read unfolding lx_numeric_def Let_def if_not_P[OF False] lx_decimal_def prefix .
    have "hd s = c" using numeric_suffix_keeps_head[OF suffix] by simp
    then show ?thesis using safe by simp
  qed
qed

private lemma next_literal_not_lifetime:
  assumes read: "lx_next input = Some (LiteralTok,s,rest)"
  shows "ty_lifetime (Atom LiteralTok s) = None"
proof (cases input)
  case Nil
  then show ?thesis using read by (simp add: lx_next_def)
next
  case (Cons c cs)
  show ?thesis
  proof (cases "lx_name_start c")
    case True
    have "lx_starts lx_name_start input" unfolding Cons using True by simp
    moreover have "lx_word input = Some (LiteralTok,s,rest)" using read True unfolding Cons by (simp add: lx_next_def)
    ultimately show ?thesis using word_literal_starts by fastforce
  next
    case False
    note no_name = False
    show ?thesis
    proof (cases "lx_digit c")
      case True
      have "lx_numeric (c # cs) = Some (s,rest)"
        using read unfolding Cons lx_next_def using no_name True by (auto simp: map_option_eq_Some)
      with numeric_literal_starts[OF True] show ?thesis by fastforce
    next
      case False
      show ?thesis using read unfolding Cons lx_next_def
        using no_name False
        by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some lx_prepend_def
            dest: no_suffix_keeps_text apo_literal_ends split: if_splits option.splits)
    qed
  qed
qed

fun lexer_identifiers where
  "lexer_identifiers (Atom NameTok s) = (printed_identifier s \<or> printed_lifetime s)"
| "lexer_identifiers (Atom LiteralTok s) = (ty_lifetime (Atom LiteralTok s) = None \<and>
      (\<forall>bs. read_literal_text s = Some (LStr bs) \<longrightarrow> macro_string_token_valid s))"
| "lexer_identifiers (Atom _ _) = True"
| "lexer_identifiers (Group _ ts) = list_all lexer_identifiers ts"

private lemma scanner_identifiers:
  assumes lexed: "lx_scan fuel src acc stack = Some ts"
    and acc: "list_all lexer_identifiers acc"
    and stack: "list_all (\<lambda>(d,outer). list_all lexer_identifiers outer) stack"
  shows "list_all lexer_identifiers ts"
  using assms
proof (induction fuel arbitrary: src acc stack)
  case 0
  note base = "0.prems"
  show ?case
  proof (cases src)
    case Nil
    have "ts = rev acc" using base(1) unfolding Nil
      by (subst (asm) lx_scan.simps; cases stack; simp)
    then show ?thesis using base(2) by (simp only: list_all_rev)
  next
    case (Cons a more)
    show ?thesis using base(1) unfolding Cons by (subst (asm) lx_scan.simps; simp)
  qed
next
  case (Suc fuel)
  have scan: "(case src of [] \<Rightarrow> (if stack = [] then Some (rev acc) else None)
    | c # rest \<Rightarrow> if lx_space c then lx_scan fuel (dropWhile lx_space rest) acc stack
      else case lx_next src of
        None \<Rightarrow> None
      | Some (CommentTok, _, tail) \<Rightarrow> lx_scan fuel tail acc stack
      | Some (PunctTok, s, tail) \<Rightarrow>
          (case lx_delim s of Some d \<Rightarrow> lx_scan fuel tail [] ((d, acc) # stack)
           | None \<Rightarrow> if s \<in> set ['')'', '']'', ''}''] then
                (case stack of [] \<Rightarrow> None | (d, outer) # frames \<Rightarrow>
                   if s = lx_close d then lx_scan fuel tail (Group d (rev acc) # outer) frames
                   else None)
              else lx_scan fuel tail (Atom PunctTok (spelling_view src s) # acc) stack)
      | Some (k,s,tail) \<Rightarrow> lx_scan fuel tail (Atom k (spelling_view src s) # acc) stack) = Some ts"
    using Suc.prems(1) by (subst (asm) lx_scan.simps; simp only: diff_Suc_1 nat.distinct if_False)
  show ?case
  proof (cases src)
    case Nil
    have "ts = rev acc" using scan unfolding Nil by (cases stack; simp_all)
    then show ?thesis using Suc.prems(2) by (simp only: list_all_rev)
  next
    case (Cons c rest)
    show ?thesis
    proof (cases "lx_space c")
      case True
      with scan Cons have "lx_scan fuel (dropWhile lx_space rest) acc stack = Some ts" by simp
      then show ?thesis by (rule Suc.IH[OF _ Suc.prems(2,3)])
    next
      case False
      show ?thesis
      proof (cases "lx_next src")
        case None
        then show ?thesis using scan Cons False by simp
      next
        case (Some data)
        obtain k s tail where data: "data = (k,s,tail)" by (cases data) auto
        have token_read: "lx_next src = Some (k,s,tail)" unfolding Some data by simp
        have name: "k = NameTok \<Longrightarrow> printed_identifier s \<or> printed_lifetime s"
          using token_read next_name_spelling by blast
        have scan_step: "(case k of
             CommentTok \<Rightarrow> lx_scan fuel tail acc stack
           | PunctTok \<Rightarrow> (case lx_delim s of
               Some d \<Rightarrow> lx_scan fuel tail [] ((d, acc) # stack)
             | None \<Rightarrow> if s \<in> set ['')'', '']'', ''}''] then
                 (case stack of [] \<Rightarrow> None | (d, outer) # frames \<Rightarrow>
                  if s = lx_close d then lx_scan fuel tail (Group d (rev acc) # outer) frames else None)
               else lx_scan fuel tail (Atom PunctTok s # acc) stack)
           | _ \<Rightarrow> lx_scan fuel tail (Atom k s # acc) stack) = Some ts"
          using scan[unfolded Cons] token_read[unfolded Cons] False
          by (cases k; simp only: list.case lex_kind.case if_not_P[OF False] if_False option.case prod.case spelling_view_def)
        show ?thesis
        proof (cases k)
          case NameTok
          have read: "lx_scan fuel tail (Atom NameTok s # acc) stack = Some ts"
            using scan_step unfolding NameTok by (simp only: lex_kind.case)
          have good: "list_all lexer_identifiers (Atom NameTok s # acc)"
            using name[OF NameTok] Suc.prems(2) by (simp only: list_all_simps lexer_identifiers.simps)
          show ?thesis by (rule Suc.IH[OF read good Suc.prems(3)])
        next
          case LiteralTok
          have read: "lx_scan fuel tail (Atom LiteralTok s # acc) stack = Some ts"
            using scan_step unfolding LiteralTok by (simp only: lex_kind.case)
          have macro: "read_literal_text s = Some (LStr bytes) \<Longrightarrow> macro_string_token_valid s" for bytes
            by (rule decoded_macro_token_origin[OF token_read[unfolded LiteralTok]])
          have good: "list_all lexer_identifiers (Atom LiteralTok s # acc)"
            using Suc.prems(2) next_literal_not_lifetime[OF token_read[unfolded LiteralTok]] macro
            by (simp only: list_all_simps lexer_identifiers.simps simp_thms; blast)
          show ?thesis by (rule Suc.IH[OF read good Suc.prems(3)])
        next
          case CommentTok
          have read: "lx_scan fuel tail acc stack = Some ts"
            using scan_step unfolding CommentTok by (simp only: lex_kind.case)
          show ?thesis by (rule Suc.IH[OF read Suc.prems(2,3)])
        next
          case PunctTok
          show ?thesis
          proof (cases "lx_delim s")
            case (Some d)
            have read: "lx_scan fuel tail [] ((d,acc) # stack) = Some ts"
              using scan_step unfolding PunctTok Some by (simp only: lex_kind.case option.case)
            have frames: "list_all (\<lambda>(e, outer). list_all lexer_identifiers outer) ((d,acc) # stack)"
              using Suc.prems(2,3) by (simp only: list_all_simps prod.case simp_thms)
            show ?thesis by (rule Suc.IH[OF read _ frames]; simp only: list_all_simps)
          next
            case None
            note no_open = None
            show ?thesis
            proof (cases "s \<in> set ['')'', '']'', ''}'']")
              case False
              have read: "lx_scan fuel tail (Atom PunctTok s # acc) stack = Some ts"
                using scan_step unfolding PunctTok no_open
                by (simp only: lex_kind.case option.case if_not_P[OF False])
              have good: "list_all lexer_identifiers (Atom PunctTok s # acc)"
                using Suc.prems(2) by (simp only: list_all_simps lexer_identifiers.simps simp_thms)
              show ?thesis by (rule Suc.IH[OF read good Suc.prems(3)])
            next
              case True
              obtain frame frames where stack_cons: "stack = frame # frames"
                using scan_step unfolding PunctTok no_open
                by (cases stack; simp only: lex_kind.case option.case list.case if_P[OF True] option.distinct; blast)
              obtain d outer where "frame = (d,outer)" by (cases frame)
              with stack_cons have stack: "stack = (d,outer) # frames" by simp
              have read: "lx_scan fuel tail (Group d (rev acc) # outer) frames = Some ts"
                using scan_step unfolding PunctTok no_open stack
                by (simp only: lex_kind.case option.case list.case prod.case if_P[OF True]; split if_split_asm; simp only: option.distinct)
              have rest: "list_all lexer_identifiers outer"
                "list_all (\<lambda>(e,os). list_all lexer_identifiers os) frames"
                using Suc.prems(3) unfolding stack by (simp_all only: list_all_simps prod.case)
              have good: "list_all lexer_identifiers (Group d (rev acc) # outer)"
                using Suc.prems(2) rest(1) by (simp only: list_all_simps lexer_identifiers.simps list_all_rev simp_thms)
              show ?thesis by (rule Suc.IH[OF read good rest(2)])
            qed
          qed
        qed
      qed
    qed
  qed
qed

lemma lex_text_identifiers:
  assumes "lex_text src = Some ts"
  shows "list_all lexer_identifiers ts"
proof -
  have empty: "list_all lexer_identifiers []" "list_all (\<lambda>(d,outer). list_all lexer_identifiers outer) []"
    by simp_all
  show ?thesis by (rule scanner_identifiers[OF assms[unfolded lex_text_def Let_def] empty])
qed

lemma ty_split_keeps_tokens:
  assumes "list_all P ts" "list_all P acc"
  shows "list_all (list_all P) (ty_split_aux sep depth acc ts)"
  using assms
proof (induction ts arbitrary: depth acc)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  have more: "list_all P ts" and add: "list_all P (t # acc)" using Cons.prems by simp_all
  have lhs: "list_all (list_all P) (ty_split_aux sep 0 [] ts)"
    by (rule Cons.IH[OF more]; simp)
  have rhs: "list_all (list_all P) (ty_split_aux sep n (t # acc) ts)" for n
    by (rule Cons.IH[OF more add])
  show ?case
  proof (cases "depth = 0 \<and> ty_same_atom t sep")
    case True
    then show ?thesis using Cons.prems(2) lhs by (simp add: list_all_rev)
  next
    case False
    obtain a b where angle: "ty_angle_delta t = (a, b)" by (cases "ty_angle_delta t"; blast)
    show ?thesis
      by (simp only: ty_split_aux.simps if_not_P[OF False] Let_def angle prod.case rhs)
  qed
qed

lemma ty_csv_keeps_tokens:
  assumes "list_all P ts"
  shows "list_all (list_all P) (ty_csv ts)"
proof -
  have "list_all (list_all P) (ty_parts (ty_sym '','') ts)"
    unfolding ty_parts_def by (rule ty_split_keeps_tokens[OF assms]; simp)
  then show ?thesis unfolding ty_csv_def Let_def by (auto simp: list_all_iff dest: in_set_butlastD)
qed

lemma successful_list_reader_images:
  assumes read: "ty_map_options read ts = Some parsed" and tokens: "list_all input_valid ts"
    and element: "\<And>s v. input_valid s \<Longrightarrow> read s = Some v \<Longrightarrow> \<exists>x. valid x \<and> ast x = v"
  shows "\<exists>xs. list_all valid xs \<and> map ast xs = parsed"
  using read tokens
proof (induction ts arbitrary: parsed)
  case Nil
  then show ?case by simp
next
  case (Cons s ts)
  obtain head rest where "read s = Some head" "ty_map_options read ts = Some rest" "parsed = head # rest"
    using Cons.prems(1) by (auto simp: Option.bind_eq_Some_conv split: option.splits)
  moreover obtain x where "valid x" "ast x = head"
    using element[of s head] Cons.prems(2) calculation(1) by auto
  moreover obtain xs where "list_all valid xs" "map ast xs = rest"
    using Cons.IH calculation(2) Cons.prems(2) by auto
  ultimately show ?case by (intro exI[of _ "x # xs"]; simp)
qed

definition source_token_valid where
  "source_token_valid tab t = (lexer_identifiers t \<and>
       list_all (\<lambda>s. symbol tab s \<noteq> None) (token_names t))"

definition printed_token_names_known where
  "printed_token_names_known tab ts =
     list_all (\<lambda>s. symbol tab s \<noteq> None) (concat (map token_names ts))"

lemma source_tokens_are_lexed:
  "list_all (source_token_valid tab) ts \<Longrightarrow> list_all lexer_identifiers ts"
  by (induction ts; simp add: source_token_valid_def)

lemma source_valid_curly:
  "source_token_valid tab (Group Curly ts) \<Longrightarrow> list_all (source_token_valid tab) ts"
  by (induction ts; simp add: source_token_valid_def list_all_append)

lemma lexed_and_interned_tokens_valid:
  assumes lexed: "lex_text source = Some tokens"
    and interned: "intern_tokens tab tokens = Some parsed"
  shows "list_all (source_token_valid parsed) tokens"
proof (simp only: list_all_iff; intro ballI)
  fix t
  assume member: "t \<in> set tokens"
  have name: "lexer_identifiers t"
    using lex_text_identifiers[OF lexed] member by (simp add: list_all_iff)
  have known: "list_all (\<lambda>s. symbol parsed s \<noteq> None) (token_names t)"
  proof (simp only: list_all_iff; intro ballI)
    fix s
    assume "s \<in> set (token_names t)"
    then have "s \<in> set ([] # concat (map token_names tokens))"
      using member by auto
    then show "symbol parsed s \<noteq> None"
      using intern_tokens_lookup[OF interned] by blast
  qed
  show "source_token_valid parsed t" unfolding source_token_valid_def using name known by blast
qed

lemma taken_name_is_prefix:
  assumes "take_name tab tokens = Some (i,rest)"
  shows "\<exists>prefix. tokens = prefix @ rest"
  using assms by (induction tab tokens rule: take_name.induct; auto simp: map_option_eq_Some split: if_splits)

lemma read_attrs_is_prefix:
  assumes "read_attrs n tokens = Some (attrs,rest)"
  shows "\<exists>prefix. tokens = prefix @ rest"
  using assms
  by (induction n tokens arbitrary: attrs rest rule: read_attrs.induct;
      auto simp: Option.bind_eq_Some_conv split: if_splits prod.splits; metis append_Cons append_Nil)

lemma read_lints_is_prefix:
  assumes "read_module_lints tokens = Some (lints,rest)"
  shows "\<exists>prefix. tokens = prefix @ rest"
  using assms
  by (induction tokens arbitrary: lints rest rule: read_module_lints.induct;
      auto simp: map_option_eq_Some split: if_splits option.splits attr.splits prod.splits; metis append_Cons append_Nil)

private lemma suffix_in_cons:
  assumes "tokens = a # tail" "\<exists>pre. tail = pre @ rest"
  shows "\<exists>pre. tokens = pre @ rest"
  using assms by (metis append_Cons)

private lemma suffix_in_tl:
  "tl ts = pre @ rest \<Longrightarrow> \<exists>part. ts = part @ rest"
  by (cases ts; auto)

lemma taken_alias_is_prefix:
  assumes "take_use_alias tab tokens = Some (i,rest)"
  shows "\<exists>prefix. tokens = prefix @ rest"
  using assms by (induction tab tokens rule: take_use_alias.induct; auto simp: map_option_eq_Some split: if_splits)

lemma read_use_tree_is_prefix:
  assumes "read_use_tree n tab tokens = Some (tree,rest)"
  shows "\<exists>prefix. tokens = prefix @ rest"
  using assms
proof (induction n arbitrary: tokens tree rest)
  case 0
  then show ?case by simp
next
  case (Suc n)
  obtain t tail where tokens: "tokens = t # tail"
    using Suc.prems by (cases tokens; simp)
  have recursive: "\<And>cs u. read_use_tree n tab cs = Some (u,rest) \<Longrightarrow> \<exists>prefix. cs = prefix @ rest"
    by (rule Suc.IH)
  have more: "\<exists>prefix. tail = prefix @ rest"
    using Suc.prems unfolding tokens
    by (cases t; auto simp: map_option_eq_Some Option.bind_eq_Some_conv split: if_splits lex_kind.splits delim.splits prod.splits;
        metis append_Nil recursive suffix_in_tl taken_alias_is_prefix)
  show ?case by (rule suffix_in_cons[OF tokens more])
qed

lemma source_prefix_names_known:
  assumes tokens: "list_all (source_token_valid tab) ts" and pre: "ts = used @ rest"
  shows "printed_token_names_known tab used"
proof -
  have "list_all (source_token_valid tab) used" using tokens unfolding pre by (simp add: list_all_append)
  then show ?thesis unfolding printed_token_names_known_def by (induction used; simp add: source_token_valid_def list_all_append)
qed

lemma parsed_module_parts:
  assumes "parse_module initial_symtab src = Some (tab,m)"
  obtains tokens items lex_input where
    "lex_text lex_input = Some tokens"
    "intern_tokens initial_symtab tokens = Some tab"
    "read_module_items (Suc (ty_fuel tokens)) (read_item (Suc (ty_fuel tokens)) tab) tokens = Some items"
    "m = Module [] items"
    "list_all (\<lambda>s. symbol tab s \<noteq> None) ([] # concat (map token_names tokens))"
proof -
  obtain raw where raw: "lex_text (source_chars src) = Some raw"
    and result: "(case parse_tokens initial_symtab raw of Some x \<Rightarrow> Some x
      | None \<Rightarrow> Option.bind (generated_tokens initial_symtab raw) (parse_tokens initial_symtab)) = Some (tab,m)"
    using assms unfolding parse_module_def parse_text_def by (auto simp: Option.bind_eq_Some_conv)
  obtain tokens lex_input where lexed: "lex_text lex_input = Some tokens"
    and success: "parse_tokens initial_symtab tokens = Some (tab,m)"
  proof (cases "parse_tokens initial_symtab raw")
    case (Some x)
    with result have "parse_tokens initial_symtab raw = Some (tab,m)" by simp
    then show thesis using that raw by blast
  next
    case None
    with result obtain ts where g: "generated_tokens initial_symtab raw = Some ts"
      and p: "parse_tokens initial_symtab ts = Some (tab,m)" by (auto simp: Option.bind_eq_Some_conv)
    from g obtain lex_input where "lex_text lex_input = Some ts"
      by (auto simp: generated_tokens_def Let_def Option.bind_eq_Some_conv split: if_splits)
    thus thesis using that p by blast
  qed
  from success obtain interned items where
    intern: "intern_tokens initial_symtab tokens = Some interned"
    and parsed: "read_module_items (Suc (ty_fuel tokens)) (read_item (Suc (ty_fuel tokens)) interned) tokens = Some items"
    and out: "(tab,m) = (interned,Module [] items)"
    unfolding parse_tokens_def Let_def Option.bind_eq_Some_conv by auto
  have known: "list_all (\<lambda>s. symbol tab s \<noteq> None) ([] # concat (map token_names tokens))"
    using intern_tokens_lookup[OF intern] out by (auto simp: list_all_iff)
  from that[OF lexed _ _ _ known] show ?thesis using intern parsed out by simp
qed

lemma read_source_declared_name:
  assumes "take_name tab ts = Some (i,rest)" and "list_all lexer_identifiers ts"
  obtains s where "ts = Atom NameTok s # rest" "printed_identifier s" "symbol tab s = Some i" "decl_name s"
proof -
  obtain s where shape: "ts = Atom NameTok s # rest"
    and decl: "decl_name s" and known: "symbol tab s = Some i"
  proof (cases ts)
    case Nil
    then show ?thesis using assms(1) by simp
  next
    case (Cons t tail)
    show ?thesis
    proof (cases t)
      case (Group delim body)
      then show ?thesis using assms(1) Cons by simp
    next
      case (Atom k name)
      have "k = NameTok"
        using assms(1) unfolding Cons Atom by (cases k; simp_all)
      then have read: "take_name tab (Atom NameTok name # tail) = Some (i,rest)"
        using assms(1) unfolding Cons Atom by simp
      have valid: "decl_name name" using read by (simp only: take_name.simps; split if_split_asm; simp)
      have known: "symbol tab name = Some i" and tail: "tail = rest"
        using read valid by (simp_all add: map_option_eq_Some)
      show ?thesis by (rule that[of name]; use Cons Atom \<open>k = NameTok\<close> valid known tail in simp_all)
    qed
  qed
  have printed: "printed_identifier s"
    using assms(2) decl unfolding shape decl_name_def ty_ident_def
    by (simp only: list_all_simps lexer_identifiers.simps; blast dest: printed_lifetime_prefix)
  show ?thesis by (rule that[OF shape printed known decl])
qed

lemma after_token_preserves_source:
  assumes "list_all (source_token_valid tab) tokens" "after_token sep tokens = Some rest"
  shows "list_all (source_token_valid tab) rest"
  using assms by (cases tokens; auto simp: after_token_def split: if_splits)

private lemma source_punctuation_valid [simp]:
  "source_token_valid tab (ty_sym s)"
  by (simp add: ty_sym_def source_token_valid_def)

private lemma source_take_angles_valid:
  assumes "list_all (source_token_valid tab) acc" "list_all (source_token_valid tab) ts"
    and "ty_take_angles depth acc ts = Some (inner,rest)"
  shows "list_all (source_token_valid tab) inner \<and> list_all (source_token_valid tab) rest"
  using assms
proof (induction ts arbitrary: depth acc inner rest)
  case Nil
  then show ?case by simp
next
  case (Cons tok ts)
  obtain a b where delta: "ty_angle_delta tok = (a,b)" by (cases "ty_angle_delta tok")
  have acc: "list_all (source_token_valid tab) (tok # acc)" and ts: "list_all (source_token_valid tab) ts"
    using Cons.prems(1,2) by simp_all
  show ?case
  proof (cases "depth < b")
    case True
    have parts: "inner = rev acc @ replicate depth (ty_sym ''>'')" "rest = replicate (b-depth-1) (ty_sym ''>'') @ ts"
      using Cons.prems(3) unfolding ty_take_angles.simps delta prod.case Let_def if_P[OF True] by simp_all
    have replica: "list_all (source_token_valid tab) (replicate n (ty_sym ''>''))" for n
      by (induction n; simp_all)
    show ?thesis unfolding parts using Cons.prems(1) ts replica by (simp add: list_all_append list_all_rev)
  next
    case False
    have parsed: "ty_take_angles (depth+a-b) (tok # acc) ts = Some (inner,rest)"
      using Cons.prems(3) unfolding ty_take_angles.simps delta prod.case Let_def if_not_P[OF False] .
    show ?thesis by (rule Cons.IH[OF acc ts parsed])
  qed
qed

lemma ty_angle_result_has_source_tokens:
  assumes "list_all (source_token_valid tab) ts" "ty_open_angles ts = Some (inner,rest)"
  shows "list_all (source_token_valid tab) inner \<and> list_all (source_token_valid tab) rest"
proof -
  obtain t tail where ts: "ts = t # tail" using assms(2) by (cases ts; simp)
  have valid: "list_all (source_token_valid tab) tail" using assms(1) unfolding ts by simp
  show ?thesis
  proof (cases t)
    case (Atom k word)
    show ?thesis
    proof (cases k)
      case PunctTok
      have parse: "ty_open_angles (Atom PunctTok word # tail) = Some (inner,rest)"
        using assms(2) unfolding ts Atom PunctTok .
      show ?thesis
      proof (cases "word = ''<''")
        case True
        have result: "ty_take_angles 0 [] tail = Some (inner,rest)" using parse unfolding True by simp
        have empty: "list_all (source_token_valid tab) []" by simp
        show ?thesis by (rule source_take_angles_valid[OF empty valid result])
      next
        case False
        have result: "ty_take_angles 1 [ty_sym ''<''] tail = Some (inner,rest)" using parse False
          by (cases "word = ''<<''"; simp_all)
        have prefix: "list_all (source_token_valid tab) [ty_sym ''<'']" by simp
        show ?thesis by (rule source_take_angles_valid[OF prefix valid result])
      qed
    qed (use assms(2) ts Atom in simp_all)
  qed (use assms(2) ts in simp)
qed

lemma read_generics_remainder_has_source_tokens:
  assumes source: "list_all (source_token_valid tab) ts" and read: "read_generics n tab ts = Some (gs,rest)"
  shows "list_all (source_token_valid tab) rest"
proof (cases "ty_starts (ty_sym ''<'') ts")
  case False
  then show ?thesis using read source unfolding read_generics_def by simp
next
  case True
  obtain inner where angle: "ty_open_angles ts = Some (inner,rest)"
    using read True unfolding read_generics_def
    by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  show ?thesis using ty_angle_result_has_source_tokens[OF source angle] by blast
qed

lemma read_empty_where_is_identity:
  "read_where n tab ts = Some ([],rest) \<Longrightarrow> rest = ts"
  by (auto simp: read_where_def Let_def Option.bind_eq_Some_conv split: if_splits)

lemma lexeme_list_front:
  "ts = [] \<or> (\<exists>kind word rest. ts = Atom kind word # rest) \<or>
    (\<exists>d body rest. ts = Group d body # rest)"
  by (cases ts; auto split: lexeme.splits; metis lexeme.exhaust)

lemma reader_list_images:
  assumes read: "ty_map_options reader inputs = Some outputs"
    and input: "list_all input_valid inputs"
    and element: "\<And>x y. input_valid x \<Longrightarrow> reader x = Some y \<Longrightarrow>
       \<exists>f. form_valid f \<and> ast f = y"
  shows "\<exists>forms. list_all form_valid forms \<and> map ast forms = outputs"
  using read input
proof (induction inputs arbitrary: outputs)
  case Nil
  then show ?case by (intro exI[of _ "[]"]; simp)
next
  case (Cons first rest)
  obtain y ys where read: "reader first = Some y"
    and remaining: "ty_map_options reader rest = Some ys" and outputs: "outputs = y # ys"
    using Cons.prems(1) by (cases "reader first"; auto simp: map_option_eq_Some)
  have head_in: "input_valid first" and tail_in: "list_all input_valid rest"
    using Cons.prems(2) by simp_all
  obtain f where f: "form_valid f" "ast f = y" using element[OF head_in read] by blast
  obtain forms where forms: "list_all form_valid forms" "map ast forms = ys"
    using Cons.IH[OF remaining tail_in] by blast
  show ?case using f forms unfolding outputs by (intro exI[of _ "f # forms"]; simp)
qed

end

end
