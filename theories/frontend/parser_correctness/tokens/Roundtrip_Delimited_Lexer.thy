theory Roundtrip_Delimited_Lexer
  imports Roundtrip_Delimited_Lists RustLight_Syntax.Printer
begin

context begin

lemma scan_space:
  assumes "\<not> lx_space c"
  shows "lx_scan (Suc n) (CHR '' '' # c # s) a st = lx_scan n (c # s) a st"
  using assms by (subst lx_scan.simps; simp add: lx_space_def del: lx_scan.simps)

lemma scan_open:
  "lx_scan (Suc n) (CHR ''('' # s) a st = lx_scan n s [] ((Round, a) # st)"
  by (cases s; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def spelling_view_def Let_def del: lx_scan.simps)

lemma scan_close:
  "lx_scan (Suc n) (CHR '')'' # s) a ((Round, outer) # st) =
    lx_scan n s (Group Round (rev a) # outer) st"
  by (cases s; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def spelling_view_def Let_def del: lx_scan.simps)

definition scans_as where
  "scans_as steps text tokens =
     (\<forall>n c s a st. c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']'' \<longrightarrow>
       lx_scan (steps + n) (text @ c # s) a st =
       lx_scan n (c # s) (rev tokens @ a) st)"

lemma scans:
  assumes "scans_as steps text ts" and "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  shows "lx_scan (steps + n) (text @ c # s) a st =
    lx_scan n (c # s) (rev ts @ a) st"
  using assms unfolding scans_as_def by blast

lemma space_ending: "CHR '' '' = CHR '' '' \<or> CHR '' '' = CHR '')'' \<or> CHR '' '' = CHR '';'' \<or> CHR '' '' = CHR '','' \<or> CHR '' '' = CHR '']''" by simp

definition lexes_piece_before where
  "lexes_piece_before ending steps text tokens =
    (\<forall>n a st c rest. c = CHR '','' \<or> c = ending \<longrightarrow>
       lx_scan (steps + n) (text @ c # rest) a st = lx_scan n (c # rest) (rev tokens @ a) st)"

lemma scan_piece_before:
  assumes "lexes_piece_before ending steps text tokens" "c = CHR '','' \<or> c = ending"
  shows "lx_scan (steps + n) (text @ c # rest) a st = lx_scan n (c # rest) (rev tokens @ a) st"
  using assms unfolding lexes_piece_before_def by blast

definition piece_valid_before where
  "piece_valid_before ending steps representation tokens x =
    (lexes_piece_before ending (steps x) (representation x) (tokens x) \<and>
      (\<exists>c cs. representation x = c # cs \<and> \<not> lx_space c))"

abbreviation lexes_piece where
  "lexes_piece \<equiv> lexes_piece_before (CHR '')'')"

lemmas lexes_piece_def = lexes_piece_before_def[where ending="CHR '')''"]
lemmas scan_piece = scan_piece_before[where ending="CHR '')''"]

abbreviation piece_valid where
  "piece_valid \<equiv> piece_valid_before (CHR '')'')"

lemmas piece_valid_def = piece_valid_before_def[where ending="CHR '')''"]

private lemma skip_parameter_space:
  assumes "\<not> lx_space c"
  shows "lx_scan (Suc n) (CHR '' '' # c # rest) a st = lx_scan n (c # rest) a st"
  using assms by (subst lx_scan.simps; simp add: lx_space_def del: lx_scan.simps)

fun comma_list_steps where
  "comma_list_steps steps [] = 0"
| "comma_list_steps steps (p # ps) = steps p +
    (if ps = [] then 0 else 2 + comma_list_steps steps ps)"

private lemma scan_parameter_comma:
  "lx_scan (Suc n) (CHR '','' # s) a st = lx_scan n s (ty_sym '','' # a) st"
  by (cases s; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

lemma scan_comma_list_before:
  assumes "list_all (piece_valid_before ending steps representation tokens) ps"
  shows "lx_scan (comma_list_steps steps ps + n) (comma_join (map representation ps) @ ending # rest) a st =
    lx_scan n (ending # rest) (rev (join_tokens (ty_sym '','') (map tokens ps)) @ a) st"
  using assms
proof (induction ps arbitrary: a n)
  case Nil
  then show ?case by (simp add: comma_join_def del: lx_scan.simps)
next
  case (Cons p ps)
  have current: "piece_valid_before ending steps representation tokens p" and remain: "list_all (piece_valid_before ending steps representation tokens) ps"
    using Cons.prems by simp_all
  have scanned: "lexes_piece_before ending (steps p) (representation p) (tokens p)"
    using current unfolding piece_valid_before_def by simp
  show ?case
  proof (cases ps)
    case Nil
    then show ?thesis using scan_piece_before[OF scanned, of ending n rest a st]
      by (simp add: comma_join_def del: lx_scan.simps)
  next
    case (Cons next_param more)
    let ?text = "comma_join (map representation ps)"
    let ?tokens = "join_tokens (ty_sym '','') (map tokens ps)"
    let ?n = "comma_list_steps steps ps + n"
    let ?acc = "rev (tokens p) @ a"
    have next_valid: "piece_valid_before ending steps representation tokens next_param" using remain unfolding Cons by simp
    obtain x xs where shape: "representation next_param = x # xs" and ns: "\<not> lx_space x"
      using next_valid unfolding piece_valid_before_def by blast
    obtain tail_text where next_text: "?text = x # tail_text"
      unfolding Cons comma_join_def using shape by (cases more; fastforce simp: Let_def)
    have prev: "lx_scan (steps p + Suc (Suc ?n))
        (representation p @ CHR '','' # CHR '' '' # ?text @ ending # rest) a st =
        lx_scan (Suc (Suc ?n)) (CHR '','' # CHR '' '' # ?text @ ending # rest) ?acc st"
      using scan_piece_before[OF scanned, of "CHR '',''" "Suc (Suc ?n)" "CHR '' '' # ?text @ ending # rest" a st]
      by (simp only: simp_thms)
    have separator: "lx_scan (Suc (Suc ?n)) (CHR '','' # CHR '' '' # ?text @ ending # rest) ?acc st =
       lx_scan ?n (?text @ ending # rest) (ty_sym '','' # ?acc) st"
      using skip_parameter_space[OF ns, of ?n "tail_text @ ending # rest" "ty_sym '','' # ?acc" st]
      by (simp only: scan_parameter_comma next_text append_Cons)
    have out: "lx_scan (steps p + Suc (Suc ?n))
        (representation p @ CHR '','' # CHR '' '' # ?text @ ending # rest) a st =
      lx_scan n (ending # rest) (rev ?tokens @ ty_sym '','' # ?acc) st"
      using trans[OF prev trans[OF separator Cons.IH[OF remain, of n "ty_sym '','' # ?acc"]]] by assumption
    show ?thesis
      using out
      by (simp add: Cons comma_join_def add.assoc rev_append del: lx_scan.simps)
  qed
qed

lemmas scan_comma_list = scan_comma_list_before[where ending="CHR '')''"]

lemma comma_list_fuel:
  assumes "list_all (\<lambda>p. steps p \<le> length (representation p)) ps"
  shows "comma_list_steps steps ps \<le> length (comma_join (map representation ps))"
  using assms
proof (induction ps)
  case Nil
  show ?case by (simp add: comma_join_def)
next
  case (Cons p ps)
  have p: "steps p \<le> length (representation p)" and ps: "list_all (\<lambda>p. steps p \<le> length (representation p)) ps"
    using Cons.prems by simp_all
  show ?case using p Cons.IH[OF ps]
    by (cases ps; simp add: comma_join_def; arith)
qed

definition tuple_scan_steps where
  "tuple_scan_steps ns = comma_list_steps id ns + (if length ns = 1 then 3 else 2)"

lemma tuple_count_map:
  "comma_list_steps id (map f xs) = comma_list_steps f xs"
  by (induction xs; simp)

definition scans_closed_piece where
  "scans_closed_piece steps text tokens =
    (\<forall>n c s a st. lx_scan (steps + n) (text @ c # s) a st =
      lx_scan n (c # s) (rev tokens @ a) st)"

lemma scans_closed_piece_at:
  "scans_closed_piece steps text tokens \<Longrightarrow>
     lx_scan (steps + n) (text @ c # s) a st = lx_scan n (c # s) (rev tokens @ a) st"
  unfolding scans_closed_piece_def by blast

lemma scan_round_closed_piece:
  assumes tokens: "scans_as steps text ts"
  shows "scans_closed_piece (steps + 2) (''('' @ text @ '')'') [Group Round ts]"
  unfolding scans_closed_piece_def
proof (intro allI)
  fix n c s a st
  have inner: "lx_scan (steps + Suc n) (text @ CHR '')'' # c # s) [] ((Round, a) # st) =
      lx_scan (Suc n) (CHR '')'' # c # s) (rev ts) ((Round, a) # st)"
    using scans[OF tokens, where c="CHR '')''" and n="Suc n" and s="c # s" and a="[]" and st="(Round, a) # st"]
    by (simp only: simp_thms append_Nil2)
  have fuel: "steps + 2 + n = Suc (steps + Suc n)" by simp
  show "lx_scan (steps + 2 + n) ((''('' @ text @ '')'') @ c # s) a st =
      lx_scan n (c # s) (rev [Group Round ts] @ a) st"
    unfolding fuel
    by (simp only: append_Cons append_Nil append_assoc scan_open inner scan_close rev.simps rev_rev_ident)
qed

private lemma scan_tuple_comma:
  "lx_scan (Suc n) (CHR '','' # rest) a st = lx_scan n rest (ty_sym '','' # a) st"
  by (cases rest; subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def
        lx_punctuation_def lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

lemma scan_tuple_closed_piece:
  assumes pieces: "list_all (piece_valid steps render tokens) xs"
  shows "scans_closed_piece (tuple_scan_steps (map steps xs)) (tuple_text (map render xs))
       [Group Round (tuple_argument_tokens (map tokens xs))]"
  unfolding scans_closed_piece_def
proof (intro allI)
  fix n :: nat and c :: char and s :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
  let ?tail = "c # s"
  let ?frame = "(Round,a) # st"
  show "lx_scan (tuple_scan_steps (map steps xs) + n) (tuple_text (map render xs) @ ?tail) a st =
    lx_scan n ?tail (rev [Group Round (tuple_argument_tokens (map tokens xs))] @ a) st"
  proof (cases "length xs = 1")
    case True
    then obtain x where xs: "xs = [x]" by (cases xs; auto)
    have valid: "lexes_piece (steps x) (render x) (tokens x)"
      using pieces unfolding xs by (simp add: piece_valid_def)
    have delim: "CHR '','' = CHR '','' \<or> CHR '','' = CHR '')''" by simp
    have body: "lx_scan (steps x + Suc (Suc n)) (render x @ CHR '','' # CHR '')'' # ?tail) [] ?frame =
       lx_scan (Suc (Suc n)) (CHR '','' # CHR '')'' # ?tail) (rev (tokens x)) ?frame"
      using scan_piece[OF valid delim, of "Suc (Suc n)" "CHR '')'' # ?tail" "[]" ?frame]
      by (simp only: append_Nil2)
    have scan: "lx_scan (Suc (steps x + Suc (Suc n)))
        (CHR ''('' # render x @ CHR '','' # CHR '')'' # ?tail) a st =
        lx_scan n ?tail (Group Round (tokens x @ [ty_sym '','']) # a) st"
      by (simp only: scan_open body scan_tuple_comma scan_close rev.simps rev_rev_ident)
    have fuel: "tuple_scan_steps [steps x] + n = Suc (steps x + Suc (Suc n))"
      by (simp add: tuple_scan_steps_def)
    have tokens: "tuple_argument_tokens [tokens x] = tokens x @ [ty_sym '','']"
      by (simp add: tuple_argument_tokens_def)
    show ?thesis unfolding xs using scan
      by (simp only: list.map fuel tokens parens_def enclosure_def
          tuple_text.simps append_Cons append_Nil append_assoc rev.simps)
  next
    case False
    have text_eq: "tuple_text (map render xs) = parens (comma_join (map render xs))"
      using False by (cases xs; cases "tl xs"; simp)
    have body: "lx_scan (comma_list_steps steps xs + Suc n)
        (comma_join (map render xs) @ CHR '')'' # ?tail) [] ?frame =
        lx_scan (Suc n) (CHR '')'' # ?tail) (rev (join_tokens (ty_sym '','') (map tokens xs))) ?frame"
      using scan_comma_list[OF pieces, of "Suc n" ?tail "[]" ?frame]
      by (simp only: append_Nil2)
    have fuel: "tuple_scan_steps (map steps xs) + n = Suc (comma_list_steps steps xs + Suc n)"
      by (simp only: tuple_scan_steps_def tuple_count_map length_map if_not_P[OF False]; simp)
    have tokens: "tuple_argument_tokens (map tokens xs) = join_tokens (ty_sym '','') (map tokens xs)"
      by (simp only: tuple_argument_tokens_def length_map if_not_P[OF False] append_Nil2)
    show ?thesis unfolding text_eq parens_def enclosure_def
      by (simp only: fuel tokens append_Nil2 append_Nil append_Cons append_assoc
          scan_open body scan_close rev_rev_ident rev.simps)
  qed
qed

lemma scan_tuple_value:
  assumes pieces: "list_all (piece_valid steps render tokens) xs"
  shows "scans_as (tuple_scan_steps (map steps xs)) (tuple_text (map render xs))
       [Group Round (tuple_argument_tokens (map tokens xs))]"
  using scan_tuple_closed_piece[OF pieces]
  unfolding scans_as_def scans_closed_piece_def by blast

lemma scan_open_square:
  "lx_scan (Suc n) (CHR ''['' # s) a st = lx_scan n s [] ((Square,a) # st)"
  by (cases s; subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def
      lx_punctuation_def lx_delim_def spelling_view_def Let_def del: lx_scan.simps)

lemma scan_close_square:
  "lx_scan (Suc n) (CHR '']'' # s) a ((Square,outer) # st) =
     lx_scan n s (Group Square (rev a) # outer) st"
  by (cases s; subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def
      lx_punctuation_def lx_delim_def spelling_view_def Let_def del: lx_scan.simps)

private lemma scan_open_curly:
  "lx_scan (Suc n) (CHR ''{'' # rest) a st = lx_scan n rest [] ((Curly,a) # st)"
  by (cases rest; subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def
      lx_digit_def lx_punctuation_def lx_delim_def spelling_view_def Let_def del: lx_scan.simps)

private lemma scan_close_curly:
  "lx_scan (Suc n) (CHR ''}'' # rest) a ((Curly,outer) # st) =
    lx_scan n rest (Group Curly (rev a) # outer) st"
  by (cases rest; subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def
      lx_digit_def lx_punctuation_def lx_delim_def spelling_view_def Let_def del: lx_scan.simps)

lemma scan_braced_items:
  assumes empty: "input = [] \<Longrightarrow> ts = []"
    and start: "input \<noteq> [] \<Longrightarrow> \<exists>c cs. input = c # cs \<and> \<not> lx_space c"
    and scan: "\<And>q s b stack. lx_scan (steps + q) (input @ CHR '' '' # s) b stack =
                            lx_scan q (CHR '' '' # s) (rev ts @ b) stack"
  shows "lx_scan ((if input = [] then 2 else steps + 4) + n) (braces input @ rest) a st =
        lx_scan n rest (Group Curly ts # a) st"
proof (cases "input = []")
  case True
  have fuel: "2 + n = Suc (Suc n)" by simp
  show ?thesis using empty[OF True]
    by (simp only: braces_def True refl if_True fuel append_Cons append_Nil scan_open_curly scan_close_curly rev.simps)
next
  case False
  let ?frame = "(Curly,a) # st"
  let ?suffix = "CHR '' '' # CHR ''}'' # rest"
  let ?budget = "steps + Suc (Suc n)"
  obtain c cs where input: "input = c # cs" and c: "\<not> lx_space c" using start[OF False] by blast
  have first: "lx_scan (Suc (Suc ?budget)) (braces input @ rest) a st =
      lx_scan ?budget (input @ ?suffix) [] ?frame"
    by (simp only: braces_def False if_False input list.distinct append_assoc append_Cons append_Nil
        scan_open_curly skip_parameter_space[OF c])
  have body: "lx_scan ?budget (input @ ?suffix) [] ?frame =
      lx_scan (Suc (Suc n)) ?suffix (rev ts) ?frame"
    using scan[of "Suc (Suc n)" "CHR ''}'' # rest" "[]" ?frame]
    by (simp only: append_Nil2)
  have close: "\<not> lx_space (CHR ''}'')" by (simp add: lx_space_def)
  have fuel: "(steps + 4) + n = Suc (Suc ?budget)" by simp
  show ?thesis using trans[OF first body]
    by (simp only: False if_False fuel skip_parameter_space[OF close] scan_close_curly rev_rev_ident)
qed


lemma scan_array_closed_piece:
  assumes pieces: "list_all (piece_valid_before (CHR '']'') steps render tokens) xs"
  shows "scans_closed_piece (comma_list_steps steps xs + 2) (enclosure ''['' '']'' (comma_join (map render xs)))
    [Group Square (join_tokens (ty_sym '','') (map tokens xs))]"
  unfolding scans_closed_piece_def
proof (intro allI)
  fix n :: nat and c :: char and s :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
  have body: "lx_scan (comma_list_steps steps xs + Suc n)
      (comma_join (map render xs) @ CHR '']'' # c # s) [] ((Square,a) # st) =
      lx_scan (Suc n) (CHR '']'' # c # s)
        (rev (join_tokens (ty_sym '','') (map tokens xs))) ((Square,a) # st)"
    using scan_comma_list_before[OF pieces, of "Suc n" "c # s" "[]" "(Square,a) # st"] by (simp only: append_Nil2)
  have fuel: "comma_list_steps steps xs + 2 + n = Suc (comma_list_steps steps xs + Suc n)" by simp
  show "lx_scan (comma_list_steps steps xs + 2 + n)
      (enclosure ''['' '']'' (comma_join (map render xs)) @ c # s) a st =
      lx_scan n (c # s) (rev [Group Square (join_tokens (ty_sym '','') (map tokens xs))] @ a) st"
    by (simp only: fuel enclosure_def append_Cons append_assoc append_Nil
        scan_open_square body scan_close_square rev.simps rev_rev_ident)
qed

lemma scan_square_closed_piece:
  assumes valid: "scans_as steps text ts"
  shows "scans_closed_piece (steps + 2) (enclosure ''['' '']'' text) [Group Square ts]"
  unfolding scans_closed_piece_def
proof (intro allI)
  fix n c s a st
  have inside: "lx_scan (steps + Suc n) (text @ CHR '']'' # c # s) [] ((Square,a) # st) =
       lx_scan (Suc n) (CHR '']'' # c # s) (rev ts) ((Square,a) # st)"
    using scans[OF valid, where c="CHR '']''" and n="Suc n" and s="c # s" and a="[]" and st="(Square,a) # st"]
    by simp
  have fuel: "steps + 2 + n = Suc (steps + Suc n)" by simp
  show "lx_scan (steps + 2 + n) (enclosure ''['' '']'' text @ c # s) a st =
       lx_scan n (c # s) (rev [Group Square ts] @ a) st"
    unfolding fuel
    by (simp only: enclosure_def append_Cons append_assoc append_Nil
       scan_open_square inside scan_close_square rev.simps rev_rev_ident)
qed

end
end
