theory Roundtrip_Generic_Type_Lexer
  imports Roundtrip_Type_Normalization Roundtrip_Delimited_Lexer
begin

record printed_type_prefix =
  type_prefix_text :: string
  type_prefix_tokens :: "lexeme list"
  type_prefix_steps :: nat
  type_closing_count :: nat

hide_const (open) printed_type_prefix.fields printed_type_prefix.more

context begin

lemma generic_type_many_balanced:
  assumes chunks: "list_all balanced_angles ts"
  shows "balanced_angles (join_tokens (ty_sym '','') ts)"
  using chunks
proof (induction ts)
  case Nil
  then show ?case by (simp add: balanced_angles_def)
next
  case (Cons x xs)
  have comma: "balanced_angles [ty_sym '','']"
    by (rule balanced_angles_with_atom; simp add: ty_sym_def)
  have joined: "balanced_angles (join_tokens (ty_sym '','') xs)" using Cons.prems by (intro Cons.IH; simp)
  have whole: "balanced_angles (x @ [ty_sym '',''] @ join_tokens (ty_sym '','') xs)"
    by (intro balanced_angles_append joined comma; use Cons.prems in simp)
  show ?case using Cons.prems whole by (cases xs; simp)
qed

definition normalized_generic_tokens where
  "normalized_generic_tokens p ts = plain_type_tokens p @
     ty_sym ''<'' # join_tokens (ty_sym '','') ts @ [ty_sym ''>'']"

lemma read_type_with_argument_parts:
  assumes path: "plain_path_valid tab p"
    and balanced: "list_all balanced_angles chunks"
    and opaque: "list_all (\<lambda>c. c \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 c) chunks"
    and parsed: "ty_map_options (whole (read_type fuel tab)) chunks = Some args"
  shows "read_type (Suc fuel) tab (normalized_generic_tokens p chunks @ rest) =
      Some (path_type tab (plain_type_ids p) args,rest)"
proof -
  let ?body = "join_tokens (ty_sym '','') chunks"
  let ?angles = "ty_sym ''<'' # ?body @ ty_sym ''>'' # rest"
  have boundary: "path_end ?angles"
  proof (cases "?body @ ty_sym ''>'' # rest")
    case Nil
    then show ?thesis by simp
  next
    case (Cons t ts)
    show ?thesis
    proof (cases t)
      case (Atom k name)
      show ?thesis unfolding Cons Atom by (cases k; simp add: ty_sym_def)
    next
      case (Group d args)
      show ?thesis unfolding Cons Group by (simp add: ty_sym_def)
    qed
  qed
  have read: "read_path tab (plain_type_tokens p @ ?angles) = Some (plain_type_ids p,?angles)"
  proof (cases p)
    case (PlainRelative names)
    have ok: "written_path_names tab names" "names \<noteq> []" using path unfolding PlainRelative by simp_all
    show ?thesis unfolding PlainRelative plain_type_tokens.simps plain_type_ids.simps
      by (rule read_relative_written_path[OF ok boundary])
  next
    case (PlainAbsolute rt names)
    have ok: "written_path_names tab names" "names \<noteq> []" "symbol tab [] = Some rt"
      using path unfolding PlainAbsolute by simp_all
    show ?thesis unfolding PlainAbsolute plain_type_tokens.simps plain_type_ids.simps append_Cons
      by (rule read_absolute_written_path[OF ok(1,2) boundary ok(3)])
  qed
  have open_read: "ty_open_angles ?angles = Some (?body,rest)"
    by (rule open_balanced_angles[OF generic_type_many_balanced[OF balanced]])
  have args_read: "ty_map_options (whole (read_type fuel tab)) (ty_csv ?body) = Some args"
    unfolding csv_of_angle_chunks[OF opaque] by (rule parsed)
  have shape: "normalized_generic_tokens p chunks @ rest = plain_type_tokens p @ ?angles"
    by (simp only: normalized_generic_tokens_def append_Cons append_assoc append_Nil)
  show ?thesis
  proof (cases p)
    case (PlainRelative names)
    obtain s i tail where names: "names = (s,i) # tail" using path unfolding PlainRelative by (cases names; auto)
    have tokens: "plain_type_tokens p @ ?angles = Atom NameTok s # (tl (plain_type_tokens p) @ ?angles)"
      unfolding PlainRelative names by simp
    have head: "ty_ident s" using path unfolding PlainRelative names by (simp add: written_path_names_def)
    then have good: "s \<noteq> ''_''" "s \<noteq> ''dyn''" by (simp_all add: ty_ident_def)
    show ?thesis unfolding shape tokens
      using read[unfolded tokens] open_read args_read
      by (subst read_type.simps(2); simp add: good del: read_type.simps)
  next
    case (PlainAbsolute rt names)
    have parsed: "read_type (Suc fuel) tab (ty_sym ''::'' # written_path_tokens names @ ?angles) =
        Some (path_type tab (rt # map snd names) args,rest)"
      using read[unfolded PlainAbsolute plain_type_tokens.simps append_Cons] open_read args_read
      by (subst read_type.simps(2); simp add: ty_sym_def del: read_type.simps)
    show ?thesis using parsed unfolding PlainAbsolute
      by (simp only: normalized_generic_tokens_def plain_type_tokens.simps plain_type_ids.simps append_assoc append_Cons append_Nil)
  qed
qed

private lemma take_name_chars:
  assumes chars: "list_all lx_name_char s" and boundary: "\<not> lx_name_char c"
  shows "lx_span lx_name_char (s @ c # cs) = (s,c # cs)"
  using assms by (induction s; simp add: lx_span_def)

private lemma name_boundary:
  assumes "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''<'' \<or> c = CHR ''>''"
  shows "\<not> lx_name_char c" "c \<noteq> CHR ''#''" "c \<noteq> CHR 0x22" "c \<noteq> CHR 0x27"
  using assms by (auto simp: lx_name_char_def lx_name_start_def lx_digit_def)

private lemma next_simple_name:
  assumes name: "simple_identifier s" and boundary: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''<'' \<or> c = CHR ''>''"
  shows "lx_next (s @ c # cs) = Some (NameTok, s, c # cs)"
proof -
  have span: "lx_span lx_name_char (s @ c # cs) = (s,c # cs)"
    using name name_boundary(1)[OF boundary] by (auto simp: simple_identifier_def intro: take_name_chars)
  obtain first tail where s: "s = first # tail" and first: "lx_name_start first"
    using name by (cases s; auto simp: simple_identifier_def)
  have hashes: "lx_span ((=) (CHR ''#'')) (c # cs) = ([],c # cs)"
    using name_boundary(2)[OF boundary] by (simp add: lx_span_def)
  have "lx_word (s @ c # cs) = Some (NameTok, s, c # cs)"
    unfolding lx_word_def span prod.case
    using name_boundary(3-4)[OF boundary]
    by (simp add: hashes Let_def)
  then show ?thesis by (simp add: lx_next_def s first)
qed

private lemma next_raw_ident:
  assumes name: "simple_identifier s" and boundary: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''<'' \<or> c = CHR ''>''"
  shows "lx_next (''r#'' @ s @ c # cs) = Some (NameTok, ''r#'' @ s, c # cs)"
proof -
  have span: "lx_span lx_name_char (s @ c # cs) = (s,c # cs)"
    using name name_boundary(1)[OF boundary] by (auto simp: simple_identifier_def intro: take_name_chars)
  obtain first tail where s: "s = first # tail" and first: "lx_name_start first"
    using name by (cases s; auto simp: simple_identifier_def)
  have start: "first \<noteq> CHR ''#''" "first \<noteq> CHR 0x22"
    using first by (auto simp: lx_name_start_def)
  have raw: "lx_word (''r#'' @ s @ c # cs) = Some (NameTok, ''r#'' @ s, c # cs)"
  proof -
    have prefix: "lx_span lx_name_char (''r#'' @ s @ c # cs) = (''r'', CHR ''#'' # s @ c # cs)"
      by (simp add: lx_span_def lx_name_char_def lx_name_start_def lx_digit_def)
    have hashes: "lx_span ((=) (CHR ''#'')) (CHR ''#'' # s @ c # cs) = (''#'', s @ c # cs)"
      using start unfolding s by (simp add: lx_span_def)
    have not_quote: "\<not> lx_starts ((=) (CHR 0x22)) (s @ c # cs)" using start unfolding s by simp
    have starts: "lx_starts lx_name_start (s @ c # cs)" using first unfolding s by simp
    show ?thesis
      unfolding lx_word_def prefix prod.case
      by (simp add: hashes Let_def span lx_prepend_def not_quote starts)
  qed
  show ?thesis using raw by (simp add: lx_next_def lx_name_start_def)
qed

lemma scan_identifier_at_type_separator:
  assumes name: "printed_identifier s" and boundary: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''<'' \<or> c = CHR ''>''"
  shows "lx_scan (Suc n) (s @ c # cs) a st = lx_scan n (c # cs) (Atom NameTok s # a) st"
proof -
  have starts: "lx_starts lx_name_start s"
    using name by (auto simp: printed_identifier_def simple_identifier_def lx_name_start_def)
  then obtain x xs where s: "s = x # xs" and x: "lx_name_start x" by (cases s) auto
  have non_space: "\<not> lx_space x" using x by (auto simp: lx_name_start_def lx_space_def)
  have token: "lx_next (s @ c # cs) = Some (NameTok, s, c # cs)"
  proof (cases "simple_identifier s")
    case True
    from next_simple_name[OF True boundary] show ?thesis .
  next
    case False
    with name obtain bare where raw: "s = ''r#'' @ bare" and bare: "simple_identifier bare"
      unfolding printed_identifier_def by blast
    with next_raw_ident[OF bare boundary] show ?thesis by simp
  qed
  show ?thesis
    unfolding s append_Cons
    using token[unfolded s append_Cons]
    by (subst lx_scan.simps; simp add: non_space spelling_view_def del: lx_scan.simps)
qed

private lemma scan_double_colon:
  "lx_scan (Suc n) (''::'' @ rest) a st = lx_scan n rest (ty_sym ''::'' # a) st"
  by (cases rest; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_name_start_def lx_digit_def
        lx_punctuation_def lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

lemma scan_relative_type_path:
  assumes names: "list_all (\<lambda>x. printed_identifier (fst x)) es"
    and boundary: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''<'' \<or> c = CHR ''>''"
  shows "lx_scan (relative_path_steps es + n) (text_join ''::'' (map fst es) @ c # rest) a st =
        lx_scan n (c # rest) (rev (written_path_tokens es) @ a) st"
  using names
proof (induction es arbitrary: n a)
  case Nil
  show ?case by (simp only: relative_path_steps.simps list.map text_join.simps written_path_tokens.simps
      append_Nil rev.simps add_0_right add_0)
next
  case (Cons entry es)
  have name: "printed_identifier (fst entry)" and more: "list_all (\<lambda>x. printed_identifier (fst x)) es"
    using Cons.prems by simp_all
  show ?case
  proof (cases "es = []")
    case True
    have fuel: "1 + n = Suc n" by simp
    show ?thesis using scan_identifier_at_type_separator[OF name boundary, of n rest a st]
      by (simp only: True refl if_True relative_path_steps.simps list.map text_join.simps
        written_path_tokens.simps rev.simps append_Cons append_Nil fuel)
  next
    case False
    let ?tail = "text_join ''::'' (map fst es) @ c # rest"
    let ?k = "relative_path_steps es + n"
    let ?acc = "Atom NameTok (fst entry) # a"
    have delim: "CHR '':'' = CHR ''('' \<or> CHR '':'' = CHR '' '' \<or> CHR '':'' = CHR '')'' \<or>
        CHR '':'' = CHR '';'' \<or> CHR '':'' = CHR '','' \<or> CHR '':'' = CHR '':'' \<or> CHR '':'' = CHR '']'' \<or> CHR '':'' = CHR ''<'' \<or> CHR '':'' = CHR ''>''" by simp
    have head: "lx_scan (Suc (Suc ?k)) (fst entry @ ''::'' @ ?tail) a st =
      lx_scan (Suc ?k) (''::'' @ ?tail) ?acc st"
      using scan_identifier_at_type_separator[OF name delim, of "Suc ?k" "CHR '':'' # ?tail" a st]
      by (simp only: append_Cons append_Nil append_assoc)
    have scanned: "lx_scan (Suc (Suc ?k)) (fst entry @ ''::'' @ ?tail) a st =
      lx_scan n (c # rest) (rev (written_path_tokens es) @ ty_sym ''::'' # ?acc) st"
      by (rule trans[OF head trans[OF scan_double_colon Cons.IH[OF more]]])
    show ?thesis using scanned
      by (simp add: False add.assoc del: lx_scan.simps)
  qed
qed

lemma scan_absolute_type_path:
  assumes names: "list_all (\<lambda>x. printed_identifier (fst x)) es"
    and boundary: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''<'' \<or> c = CHR ''>''"
  shows "lx_scan (Suc (relative_path_steps es + n)) (''::'' @ text_join ''::'' (map fst es) @ c # rest) a st =
      lx_scan n (c # rest) (rev (ty_sym ''::'' # written_path_tokens es) @ a) st"
  using scan_relative_type_path[OF names boundary, of n rest "ty_sym ''::'' # a" st]
  by (simp only: scan_double_colon[unfolded append_Cons append_Nil] rev.simps append_assoc append_Cons append_Nil)

lemma scan_opening_type_angle:
  assumes "c \<noteq> CHR ''<''" "c \<noteq> CHR ''=''"
  shows "lx_scan (Suc n) (CHR ''<'' # c # rest) a st = lx_scan n (c # rest) (ty_sym ''<'' # a) st"
  using assms by (cases rest; subst lx_scan.simps;
      simp add: lx_space_def lx_next_def lx_name_start_def lx_digit_def lx_punctuation_def
        lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

definition type_prefix_separator where
  "type_prefix_separator c =
     (c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or>
      c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''<'' \<or> c = CHR ''>'')"

definition type_prefix_lexes :: "printed_type_prefix \<Rightarrow> bool" where
  "type_prefix_lexes f = (\<forall>n c rest a st. type_prefix_separator c \<longrightarrow>
      lx_scan (type_prefix_steps f + n) (type_prefix_text f @ c # rest) a st =
      lx_scan n (c # rest) (rev (type_prefix_tokens f) @ a) st)"

definition complete_type_prefix_text where
  "complete_type_prefix_text f = type_prefix_text f @ replicate (type_closing_count f) (CHR ''>'')"

definition complete_type_prefix_tokens where
  "complete_type_prefix_tokens f = type_prefix_tokens f @ closing_angle_tokens (type_closing_count f)"

definition complete_type_prefix_steps where
  "complete_type_prefix_steps f = type_prefix_steps f + length (closing_angle_tokens (type_closing_count f))"

lemma scan_complete_type_prefix:
  assumes scan: "type_prefix_lexes f" and c: "type_prefix_separator c" "c \<noteq> CHR ''>''"
  shows "lx_scan (complete_type_prefix_steps f + n) (complete_type_prefix_text f @ c # rest) a st =
      lx_scan n (c # rest) (rev (complete_type_prefix_tokens f) @ a) st"
proof -
  let ?count = "type_closing_count f"
  let ?arrows = "replicate ?count (CHR ''>'') @ c # rest"
  let ?n = "length (closing_angle_tokens ?count) + n"
  let ?acc = "rev (type_prefix_tokens f) @ a"
  have fresh: "lx_scan (type_prefix_steps f + ?n) (type_prefix_text f @ ?arrows) a st =
        lx_scan ?n ?arrows ?acc st"
  proof (cases ?count)
    case 0
    show ?thesis unfolding 0 replicate.simps append_Nil
      using scan c(1) unfolding type_prefix_lexes_def by blast
  next
    case (Suc j)
    have close: "type_prefix_separator (CHR ''>'')" by (simp add: type_prefix_separator_def)
    show ?thesis unfolding Suc replicate.simps append_Cons
      using scan close unfolding type_prefix_lexes_def by blast
  qed
  have safe: "c \<noteq> CHR ''=''" using c(1) by (auto simp: type_prefix_separator_def)
  have last: "lx_scan ?n ?arrows ?acc st =
      lx_scan n (c # rest) (rev (closing_angle_tokens ?count) @ ?acc) st"
    by (rule scan_closing_angles[OF c(2) safe])
  show ?thesis using trans[OF fresh last]
    by (simp only: complete_type_prefix_steps_def complete_type_prefix_text_def complete_type_prefix_tokens_def
          append_assoc add.assoc rev_append)
qed

lemma expand_type_prefix_closers:
  "expand_type_tokens (complete_type_prefix_tokens f) =
     expand_type_tokens (type_prefix_tokens f) @ replicate (type_closing_count f) (ty_sym ''>'')"
proof -
  have normalized: "expand_type_tokens (closing_angle_tokens n) = replicate n (ty_sym ''>'')" for n
    by (induction n rule: closing_angle_tokens.induct; simp add: ty_sym_def)
  show ?thesis unfolding complete_type_prefix_tokens_def by (simp add: normalized)
qed

definition type_path_prefix where
  "type_path_prefix p =
     \<lparr>type_prefix_text = plain_type_text p, type_prefix_tokens = plain_type_tokens p,
      type_prefix_steps = plain_type_steps p, type_closing_count = 0\<rparr>"

lemma type_path_prefix_lexes:
  assumes valid: "plain_path_valid tab p"
  shows "type_prefix_lexes (type_path_prefix p)"
  unfolding type_prefix_lexes_def type_path_prefix_def printed_type_prefix.select_convs
proof clarify
  fix n c rest a st
  assume "type_prefix_separator c"
  then have boundary: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or>
      c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''<'' \<or> c = CHR ''>''"
    unfolding type_prefix_separator_def .
  show "lx_scan (plain_type_steps p + n) (plain_type_text p @ c # rest) a st =
      lx_scan n (c # rest) (rev (plain_type_tokens p) @ a) st"
  proof (cases p)
    case (PlainRelative ns)
    have names: "list_all (\<lambda>x. printed_identifier (fst x)) ns" using valid unfolding PlainRelative by simp
    show ?thesis unfolding PlainRelative plain_type_steps.simps plain_type_text.simps plain_type_tokens.simps
      by (rule scan_relative_type_path[OF names boundary])
  next
    case (PlainAbsolute root ns)
    have names: "list_all (\<lambda>x. printed_identifier (fst x)) ns" using valid unfolding PlainAbsolute by simp
    show ?thesis using scan_absolute_type_path[OF names boundary, of n rest a st]
      unfolding PlainAbsolute by (simp only: plain_type_steps.simps plain_type_text.simps plain_type_tokens.simps
          append_assoc add_Suc)
  qed
qed

definition type_prefix_has_start :: "printed_type_prefix \<Rightarrow> bool" where
  "type_prefix_has_start f = (\<exists>c cs. type_prefix_text f = c # cs \<and>
     \<not> lx_space c \<and> c \<noteq> CHR ''<'' \<and> c \<noteq> CHR ''='')"

fun join_type_prefixes where
  "join_type_prefixes [] = \<lparr>type_prefix_text = [], type_prefix_tokens = [],
       type_prefix_steps = 0, type_closing_count = 0\<rparr>"
| "join_type_prefixes (f # fs) =
     (if fs = [] then f
      else let more = join_type_prefixes fs in
        \<lparr>type_prefix_text = complete_type_prefix_text f @ '', '' @ type_prefix_text more,
          type_prefix_tokens = complete_type_prefix_tokens f @ ty_sym '','' # type_prefix_tokens more,
          type_prefix_steps = complete_type_prefix_steps f + (2 + type_prefix_steps more),
          type_closing_count = type_closing_count more\<rparr>)"

private lemma scan_type_comma:
  assumes gap: "\<not> lx_space c"
  shows "lx_scan (Suc (Suc n)) (CHR '','' # CHR '' '' # c # cs) a st =
      lx_scan n (c # cs) (ty_sym '','' # a) st"
proof -
  have first: "lx_scan (Suc (Suc n)) (CHR '','' # CHR '' '' # c # cs) a st =
      lx_scan (Suc n) (CHR '' '' # c # cs) (ty_sym '','' # a) st"
    by (subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def
           lx_punctuation_def lx_delim_def ty_sym_def spelling_view_def Let_def del: lx_scan.simps)
  show ?thesis using first by (simp only: scan_space[OF gap])
qed

lemma joined_type_prefix_starts:
  assumes start: "list_all type_prefix_has_start fs" and nonempty: "fs \<noteq> []"
  shows "type_prefix_has_start (join_type_prefixes fs)"
proof -
  obtain f tail where fs: "fs = f # tail" using nonempty by (cases fs; auto)
  have f: "type_prefix_has_start f" using start unfolding fs by simp
  obtain c cs where front: "type_prefix_text f = c # cs"
    and flags: "\<not> lx_space c" "c \<noteq> CHR ''<''" "c \<noteq> CHR ''=''"
    using f unfolding type_prefix_has_start_def by blast
  show ?thesis
  proof (cases "tail = []")
    case True
    show ?thesis unfolding fs True using f by simp
  next
    case False
    have "type_prefix_text (join_type_prefixes fs) =
        c # (cs @ replicate (type_closing_count f) (CHR ''>'') @ '', '' @ type_prefix_text (join_type_prefixes tail))"
      unfolding fs by (simp add: False Let_def complete_type_prefix_text_def front)
    then show ?thesis using flags unfolding type_prefix_has_start_def by blast
  qed
qed

lemma joined_type_prefix_lexes:
  assumes scan: "list_all type_prefix_lexes fs" and start: "list_all type_prefix_has_start fs"
  shows "type_prefix_lexes (join_type_prefixes fs)"
  using scan start
proof (induction fs)
  case Nil
  then show ?case by (simp add: type_prefix_lexes_def del: lx_scan.simps)
next
  case (Cons f fs)
  have f: "type_prefix_lexes f" using Cons.prems(1) by simp
  have more: "type_prefix_lexes (join_type_prefixes fs)" using Cons.prems by (intro Cons.IH; simp)
  show ?case
  proof (cases "fs = []")
    case True
    then show ?thesis using f by simp
  next
    case False
    let ?more = "join_type_prefixes fs"
    let ?base = "type_prefix_text ?more"
    let ?n = "type_prefix_steps ?more"
    let ?acc = "rev (complete_type_prefix_tokens f)"
    have starts: "type_prefix_has_start ?more"
      using Cons.prems(2) by (intro joined_type_prefix_starts[OF _ False]; simp)
    obtain x xs where prefix: "?base = x # xs" and x: "\<not> lx_space x"
      using starts unfolding type_prefix_has_start_def by blast
    show ?thesis unfolding type_prefix_lexes_def
    proof clarify
      fix n c rest a st
      assume c: "type_prefix_separator c"
      have sep: "type_prefix_separator (CHR '','')" "CHR '','' \<noteq> CHR ''>''"
        by (simp_all add: type_prefix_separator_def)
      let ?tail = "?base @ c # rest"
      have head: "lx_scan (complete_type_prefix_steps f + Suc (Suc (?n+n)))
          (complete_type_prefix_text f @ CHR '','' # CHR '' '' # ?tail) a st =
          lx_scan (Suc (Suc (?n+n))) (CHR '','' # CHR '' '' # ?tail) (?acc @ a) st"
        by (rule scan_complete_type_prefix[OF f sep])
      have gap: "lx_scan (Suc (Suc (?n+n))) (CHR '','' # CHR '' '' # ?tail) (?acc @ a) st =
           lx_scan (?n+n) ?tail (ty_sym '','' # ?acc @ a) st"
        unfolding prefix by (simp only: append_Cons scan_type_comma[OF x])
      have last: "lx_scan (?n+n) ?tail (ty_sym '','' # ?acc @ a) st =
          lx_scan n (c # rest) (rev (type_prefix_tokens ?more) @ ty_sym '','' # ?acc @ a) st"
        using more c unfolding type_prefix_lexes_def by blast
      show "lx_scan (type_prefix_steps (join_type_prefixes (f # fs)) + n)
              (type_prefix_text (join_type_prefixes (f # fs)) @ c # rest) a st =
            lx_scan n (c # rest) (rev (type_prefix_tokens (join_type_prefixes (f # fs))) @ a) st"
        using trans[OF head trans[OF gap last]]
        by (simp only: join_type_prefixes.simps False if_False Let_def printed_type_prefix.select_convs
            append_Cons append_Nil append_assoc rev_append rev.simps add.assoc numeral_2_eq_2 add_Suc add_0)
    qed
  qed
qed

lemma complete_joined_type_text:
  "complete_type_prefix_text (join_type_prefixes fs) = comma_join (map complete_type_prefix_text fs)"
proof (induction fs)
  case Nil
  show ?case by (simp add: complete_type_prefix_text_def comma_join_def)
next
  case (Cons f fs)
  show ?case
  proof (cases "fs = []")
    case True
    then show ?thesis by (simp add: comma_join_def)
  next
    case False
    have layout: "complete_type_prefix_text (join_type_prefixes (f # fs)) =
        complete_type_prefix_text f @ '', '' @ complete_type_prefix_text (join_type_prefixes fs)"
      by (simp only: join_type_prefixes.simps(2) False if_False Let_def
          printed_type_prefix.select_convs complete_type_prefix_text_def append_assoc)
    have sep: "comma_join (map complete_type_prefix_text (f # fs)) =
        complete_type_prefix_text f @ '', '' @ comma_join (map complete_type_prefix_text fs)"
      using False by (simp add: comma_join_def)
    show ?thesis unfolding layout sep Cons.IH ..
  qed
qed

lemma expanded_joined_type_tokens:
  "expand_type_tokens (complete_type_prefix_tokens (join_type_prefixes fs)) =
    join_tokens (ty_sym '','') (map (expand_type_tokens \<circ> complete_type_prefix_tokens) fs)"
proof (induction fs)
  case Nil
  show ?case by (simp add: complete_type_prefix_tokens_def)
next
  case (Cons f fs)
  show ?case
  proof (cases "fs = []")
    case True
    then show ?thesis by simp
  next
    case False
    have layout: "complete_type_prefix_tokens (join_type_prefixes (f # fs)) =
        complete_type_prefix_tokens f @ ty_sym '','' # complete_type_prefix_tokens (join_type_prefixes fs)"
      by (simp only: join_type_prefixes.simps(2) False if_False Let_def
          printed_type_prefix.select_convs complete_type_prefix_tokens_def append_assoc append_Cons)
    show ?thesis unfolding layout using False Cons.IH by (simp add: ty_sym_def)
  qed
qed

definition generic_type_path_prefix where
  "generic_type_path_prefix p fs =
    (let args = join_type_prefixes fs in
      \<lparr>type_prefix_text = plain_type_text p @ CHR ''<'' # type_prefix_text args,
       type_prefix_tokens = plain_type_tokens p @ ty_sym ''<'' # type_prefix_tokens args,
       type_prefix_steps = Suc (plain_type_steps p + type_prefix_steps args),
       type_closing_count = Suc (type_closing_count args)\<rparr>)"

lemma generic_type_path_prefix_lexes:
  assumes path: "plain_path_valid tab p"
    and forms: "list_all type_prefix_lexes fs" "list_all type_prefix_has_start fs" "fs \<noteq> []"
  shows "type_prefix_lexes (generic_type_path_prefix p fs)"
proof -
  let ?args = "join_type_prefixes fs"
  have prefix: "type_prefix_has_start ?args" by (rule joined_type_prefix_starts[OF forms(2,3)])
  obtain x xs where start: "type_prefix_text ?args = x # xs"
    and x: "x \<noteq> CHR ''<''" "x \<noteq> CHR ''=''"
    using prefix unfolding type_prefix_has_start_def by blast
  have scan_args: "type_prefix_lexes ?args" by (rule joined_type_prefix_lexes[OF forms(1,2)])
  have scan_name: "type_prefix_lexes (type_path_prefix p)" by (rule type_path_prefix_lexes[OF path])
  show ?thesis unfolding type_prefix_lexes_def
  proof clarify
    fix n c rest a st
    assume c: "type_prefix_separator c"
    let ?fuel = "type_prefix_steps ?args + n"
    let ?right = "type_prefix_text ?args @ c # rest"
    let ?acc = "rev (plain_type_tokens p) @ a"
    have angle: "type_prefix_separator (CHR ''<'')" by (simp add: type_prefix_separator_def)
    have name: "lx_scan (plain_type_steps p + Suc ?fuel) (plain_type_text p @ CHR ''<'' # ?right) a st =
       lx_scan (Suc ?fuel) (CHR ''<'' # ?right) ?acc st"
      using scan_name angle unfolding type_prefix_lexes_def type_path_prefix_def printed_type_prefix.select_convs by blast
    have bracket: "lx_scan (Suc ?fuel) (CHR ''<'' # ?right) ?acc st =
        lx_scan ?fuel ?right (ty_sym ''<'' # ?acc) st"
      unfolding start by (simp only: append_Cons scan_opening_type_angle[OF x])
    have args: "lx_scan ?fuel ?right (ty_sym ''<'' # ?acc) st =
        lx_scan n (c # rest) (rev (type_prefix_tokens ?args) @ ty_sym ''<'' # ?acc) st"
      using scan_args c unfolding type_prefix_lexes_def by blast
    show "lx_scan (type_prefix_steps (generic_type_path_prefix p fs) + n)
        (type_prefix_text (generic_type_path_prefix p fs) @ c # rest) a st =
        lx_scan n (c # rest) (rev (type_prefix_tokens (generic_type_path_prefix p fs)) @ a) st"
      using trans[OF name trans[OF bracket args]]
      by (simp only: generic_type_path_prefix_def Let_def printed_type_prefix.select_convs
          append_assoc append_Nil append_Cons rev_append rev.simps; simp add: add.assoc del: lx_scan.simps)
  qed
qed

private lemma replicate_closing_on_right: "replicate (Suc n) c = replicate n c @ [c]"
  by (induction n; simp)

lemma print_generic_path_arguments:
  assumes "fs \<noteq> []"
  shows "complete_type_prefix_text (generic_type_path_prefix p fs) =
      plain_type_text p @ angles (map complete_type_prefix_text fs)"
proof -
  let ?text = "complete_type_prefix_text (join_type_prefixes fs)"
  have text_with_close: "complete_type_prefix_text (generic_type_path_prefix p fs) =
       plain_type_text p @ CHR ''<'' # (?text @ ''>'')"
    by (simp only: generic_type_path_prefix_def complete_type_prefix_text_def Let_def
       printed_type_prefix.select_convs replicate_closing_on_right append_assoc append_Cons)
  show ?thesis using assms
    unfolding text_with_close complete_joined_type_text
    by (simp add: angles_def enclosure_def)
qed

private lemma expanded_written_path [simp]:
  "expand_type_tokens (written_path_tokens ns) = written_path_tokens ns"
  by (induction ns; simp add: ty_sym_def)

private lemma expanded_plain_type_path [simp]:
  "expand_type_tokens (plain_type_tokens p) = plain_type_tokens p"
  by (cases p; simp add: ty_sym_def)

lemma expand_generic_type_path_prefix:
  "expand_type_tokens (complete_type_prefix_tokens (generic_type_path_prefix p fs)) =
       normalized_generic_tokens p (map (expand_type_tokens \<circ> complete_type_prefix_tokens) fs)"
proof -
  let ?args = "join_type_prefixes fs"
  let ?n = "type_closing_count ?args"
  let ?close = "ty_sym ''>''"
  have ends: "replicate (Suc ?n) ?close = replicate ?n ?close @ [?close]"
    by (rule replicate_closing_on_right)
  have traced: "expand_type_tokens (complete_type_prefix_tokens (generic_type_path_prefix p fs)) =
      plain_type_tokens p @ ty_sym ''<'' # expand_type_tokens (complete_type_prefix_tokens ?args) @ [?close]"
    unfolding expand_type_prefix_closers
    by (simp add: generic_type_path_prefix_def ends[unfolded ty_sym_def] ty_sym_def append_assoc Let_def del: replicate_Suc)
  show ?thesis unfolding traced normalized_generic_tokens_def expanded_joined_type_tokens ..
qed

lemma read_complete_generic_type_path:
  assumes path: "plain_path_valid tab p"
    and balanced: "list_all balanced_angles (map (expand_type_tokens \<circ> complete_type_prefix_tokens) fs)"
    and opaque: "list_all (\<lambda>c. c \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 c)
       (map (expand_type_tokens \<circ> complete_type_prefix_tokens) fs)"
    and parsed: "ty_map_options (whole (read_type fuel tab))
      (map (expand_type_tokens \<circ> complete_type_prefix_tokens) fs) = Some args"
  shows "whole (read_type (Suc fuel) tab) (complete_type_prefix_tokens (generic_type_path_prefix p fs)) =
      Some (path_type tab (plain_type_ids p) args)"
proof -
  let ?tokens = "complete_type_prefix_tokens (generic_type_path_prefix p fs)"
  have normalized: "read_type (Suc fuel) tab (expand_type_tokens ?tokens) =
      Some (path_type tab (plain_type_ids p) args,[])"
    using read_type_with_argument_parts[OF path balanced opaque parsed, of "[]"]
    unfolding expand_generic_type_path_prefix append_Nil2 .
  have read: "read_type (Suc fuel) tab ?tokens = Some (path_type tab (plain_type_ids p) args,[])"
    using normalized unfolding read_type_expands_angles
    by (auto simp: map_option_eq_Some split: prod.splits)
  show ?thesis by (simp only: whole_def read option.case prod.case list.case)
qed

end

end
