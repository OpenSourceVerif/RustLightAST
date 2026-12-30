theory Roundtrip_Macro_Items
  imports Roundtrip_Visibility Roundtrip_Name_Lexer RustLight_Syntax.Printer
begin

context begin

private lemma scan_macro_space:
  assumes "\<not> lx_space c"
  shows "lx_scan (Suc n) (CHR '' '' # c # rest) a st = lx_scan n (c # rest) a st"
  using assms by (subst lx_scan.simps; simp add: lx_space_def del: lx_scan.simps)

private lemma word_first:
  assumes "macro_word s"
  obtains c cs where "s = c # cs" "\<not> lx_space c" "c \<noteq> CHR 0xEF"
proof -
  obtain c cs where s: "s = c # cs" and c: "lx_name_start c"
    using assms by (cases s; auto simp: macro_word_def)
  show thesis by (rule that[OF s]; use c in \<open>auto simp: lx_name_start_def lx_space_def\<close>)
qed

private lemma macro_scan_word:
  assumes word: "macro_word s" and following: "\<not> lx_space c"
  shows "lx_scan (Suc (Suc n)) (s @ CHR '' '' # c # rest) a st =
         lx_scan n (c # rest) (Atom NameTok s # a) st"
proof -
  have name: "printed_identifier s"
    using word by (simp add: printed_identifier_def simple_identifier_def macro_word_def)
  show ?thesis using scan_printed_identifier[OF name, of "CHR '' ''" "Suc n" "c # rest" a st]
    by (simp only: scan_macro_space[OF following] simp_thms)
qed

private lemma digit_span:
  assumes all: "list_all lx_digit ds" and boundary: "\<not> lx_starts lx_num_char tail"
  shows "lx_span lx_num_char (ds @ tail) = (ds,tail)"
  using all
proof (induction ds)
  case Nil
  then show ?case using boundary by (cases tail; simp add: lx_span_def)
next
  case (Cons x xs)
  then show ?case by (simp add: lx_span_def lx_num_char_def)
qed

private lemma macro_num_info:
  assumes "macro_number s"
  shows "lx_next (s @ CHR '' '' # tail) = Some (LiteralTok,s,CHR '' '' # tail)"
proof -
  let ?ds = "takeWhile lx_digit s"
  let ?suf = "dropWhile lx_digit s"
  let ?rest = "CHR '' '' # tail"
  have shape: "s = ?ds @ ?suf" by simp
  have all: "list_all lx_digit ?ds" by (auto simp: list_all_iff dest: set_takeWhileD)
  have start: "lx_starts lx_digit s" and suffix:
    "?suf \<in> set [[], ''u8'', ''u16'', ''u32'', ''u64'', ''u128'', ''usize'',
       ''i8'', ''i16'', ''i32'', ''i64'', ''i128'', ''isize'']"
    using assms unfolding macro_number_def by blast+
  have info: "list_all (\<lambda>x. \<not> lx_starts lx_num_char (x @ '' '') \<and> list_all lx_name_char x
         \<and> (x = [] \<or> hd x \<notin> set ''box''))
    [[], ''u8'', ''u16'', ''u32'', ''u64'', ''u128'', ''usize'',
       ''i8'', ''i16'', ''i32'', ''i64'', ''i128'', ''isize'']" by eval
  have good: "\<not> lx_starts lx_num_char (?suf @ '' '')" "list_all lx_name_char ?suf"
      "?suf = [] \<or> hd ?suf \<notin> set ''box''" using info suffix unfolding list_all_iff by blast+
  have bound: "\<not> lx_starts lx_num_char (?suf @ ?rest)"
    using good(1) by (cases ?suf; simp only: append_Nil append_Cons lx_starts.simps)
  have scan: "lx_span lx_name_char (xs @ ?rest) = (xs,?rest)" if "list_all lx_name_char xs" for xs
    using that by (induction xs; simp add: lx_span_def lx_name_char_def lx_digit_def lx_name_start_def)
  note suffix_span = scan[OF good(2)]
  have digits: "lx_span lx_num_char (s @ ?rest) = (?ds,?suf @ ?rest)"
    using digit_span[OF all bound] by (simp only: append_assoc[symmetric] takeWhile_dropWhile_id)
  have valid: "lx_decimal (s @ ?rest) = Some (s,?rest)"
    unfolding lx_decimal_def digits lx_number_suffix_def Let_def prod.case suffix_span
    apply (rule if_P[THEN trans])
     apply (insert suffix)
     apply (simp only: list.set insert_iff empty_iff)
     apply (elim disjE; simp)
    by simp
  have radix: "take 2 (s @ ?rest) \<notin> set [''0b'', ''0o'', ''0x'']"
  proof -
    have impossible: "s \<noteq> CHR ''0'' # x # xs" if "x \<in> set ''box''" for x xs
    proof
      assume eq: "s = CHR ''0'' # x # xs"
      have bad: "\<not> lx_digit x" using that by (auto simp: lx_digit_def)
      have z: "lx_digit (CHR ''0'')" by eval
      show False using good(3)[unfolded eq] that by (simp add: bad z)
    qed
    show ?thesis
    proof (cases s)
      case Nil
      then show ?thesis by simp
    next
      case (Cons a xs)
      then show ?thesis using impossible by (cases xs; auto)
    qed
  qed
  obtain c cs where s: "s = c # cs" and c: "lx_digit c"
    using start by (cases s) auto
  have not_name: "\<not> lx_name_start c" using c by (auto simp: lx_digit_def lx_name_start_def)
  have numeric: "lx_numeric (s @ ?rest) = Some (s,?rest)"
    unfolding lx_numeric_def Let_def
    by (simp only: radix if_False valid)
  show ?thesis unfolding lx_next_def s append_Cons
    using numeric[unfolded s append_Cons] not_name c by simp
qed

private lemma number_first:
  assumes "macro_number s"
  obtains c cs where "s = c # cs" "\<not> lx_space c"
proof -
  obtain c cs where s: "s = c # cs" and c: "lx_digit c"
    using assms by (cases s; auto simp: macro_number_def)
  show thesis by (rule that[OF s]; use c in \<open>auto simp: lx_digit_def lx_space_def\<close>)
qed

private lemma macro_scan_number:
  assumes number: "macro_number s" and following: "\<not> lx_space c"
  shows "lx_scan (Suc (Suc n)) (s @ CHR '' '' # c # rest) a st =
         lx_scan n (c # rest) (Atom LiteralTok s # a) st"
proof -
  obtain x xs where s: "s = x # xs" and ok: "\<not> lx_space x" by (rule number_first[OF number])
  note lex = macro_num_info[OF number, of "c # rest"]
  show ?thesis unfolding s append_Cons
    by (subst lx_scan.simps; simp add: ok lex[unfolded s append_Cons] spelling_view_def
        scan_macro_space[OF following] del: lx_scan.simps)
qed

private lemma punct_first:
  assumes "macro_token_ok (Atom PunctTok s)"
  shows "\<exists>c cs. s = c # cs \<and> \<not> lx_space c"
  using assms by (simp only: macro_token_ok.simps list.set insert_iff empty_iff; elim disjE; simp add: lx_space_def)

private lemma macro_scan_punct:
  assumes punct: "macro_token_ok (Atom PunctTok s)" and following: "\<not> lx_space c"
  shows "lx_scan (Suc (Suc n)) (s @ CHR '' '' # c # rest) a st =
         lx_scan n (c # rest) (Atom PunctTok s # a) st"
proof -
  have step: "lx_scan (Suc (Suc n)) (s @ CHR '' '' # c # rest) a st =
         lx_scan (Suc n) (CHR '' '' # c # rest) (Atom PunctTok s # a) st"
    using punct
    by (simp only: macro_token_ok.simps list.set insert_iff empty_iff;
        elim disjE; subst lx_scan.simps;
        simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def lx_name_start_def
           lx_digit_def spelling_view_def Let_def del: lx_scan.simps)
  show ?thesis unfolding step by (rule scan_macro_space[OF following])
qed

private fun open_char where
  "open_char Round = CHR ''(''"
| "open_char Square = CHR ''[''"
| "open_char Curly = CHR ''{''"

private fun close_char where
  "close_char Round = CHR '')''"
| "close_char Square = CHR '']''"
| "close_char Curly = CHR ''}''"

private lemma close_not_space: "\<not> lx_space (close_char d)"
  by (cases d; simp add: lx_space_def)

private lemma group_spelling:
  "macro_tree_text (Group d ts) =
    open_char d # CHR '' '' # concat (map macro_tree_text ts) @ [close_char d,CHR '' '']"
  by (cases d; simp)

private lemma macro_atom_first:
  assumes "macro_token_ok (Atom k s)"
  shows "\<exists>c cs. s = c # cs \<and> \<not> lx_space c"
  using assms by (cases k; auto dest: punct_first elim: word_first number_first simp del: macro_token_ok.simps(3))

private lemma tokens_first:
  assumes "list_all macro_token_ok ts" "\<not> lx_space c"
  shows "\<exists>x xs. concat (map macro_tree_text ts) @ c # rest = x # xs \<and> \<not> lx_space x"
proof (cases ts)
  case Nil
  then show ?thesis using assms by simp
next
  case (Cons t tail)
  have valid: "macro_token_ok t" using assms(1) Cons by simp
  show ?thesis
  proof (cases t)
    case (Atom k s)
    then show ?thesis using macro_atom_first[OF valid[unfolded Atom]] by (auto simp: Cons)
  next
    case (Group d body)
    then show ?thesis by (cases d; simp add: Cons lx_space_def)
  qed
qed

primrec macro_steps :: "lexeme \<Rightarrow> nat" where
  "macro_steps (Atom _ _) = 2"
| "macro_steps (Group _ ts) = 4 + sum_list (map macro_steps ts)"

private lemma scan_macro_children:
  assumes ok: "list_all macro_token_ok ts" and boundary: "\<not> lx_space c"
    and single: "\<And>t n a st x xs. t \<in> set ts \<Longrightarrow> macro_token_ok t \<Longrightarrow> \<not> lx_space x \<Longrightarrow>
        lx_scan (macro_steps t + n) (macro_tree_text t @ x # xs) a st = lx_scan n (x # xs) (t # a) st"
  shows "lx_scan (sum_list (map macro_steps ts) + n) (concat (map macro_tree_text ts) @ c # rest) a st =
         lx_scan n (c # rest) (rev ts @ a) st"
  using ok single
proof (induction ts arbitrary: a)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  have head: "macro_token_ok t" and more: "list_all macro_token_ok ts" using Cons.prems(1) by simp_all
  obtain x xs where eq: "concat (map macro_tree_text ts) @ c # rest = x # xs" and x: "\<not> lx_space x"
    using tokens_first[OF more boundary, of rest] by blast
  have scan: "lx_scan (macro_steps t + (sum_list (map macro_steps ts) + n))
      (macro_tree_text t @ concat (map macro_tree_text ts) @ c # rest) a st =
      lx_scan (sum_list (map macro_steps ts) + n) (concat (map macro_tree_text ts) @ c # rest) (t # a) st"
    unfolding eq by (rule Cons.prems(2)[OF _ head x]; simp)
  have tail: "lx_scan (sum_list (map macro_steps ts) + n) (concat (map macro_tree_text ts) @ c # rest) (t # a) st =
      lx_scan n (c # rest) (rev ts @ t # a) st"
    by (rule Cons.IH[OF more]; rule Cons.prems(2); simp)
  show ?case using trans[OF scan tail] by (simp only: list.map sum_list.Cons concat.simps rev.simps add.assoc
     append_assoc append_Cons append_Nil)
qed

private lemma scan_macro_open:
  assumes "\<not> lx_space x"
  shows "lx_scan (Suc (Suc n)) (open_char d # CHR '' '' # x # xs) a st =
    lx_scan n (x # xs) [] ((d,a) # st)"
  by (cases d; subst lx_scan.simps;
        simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def lx_name_start_def
           lx_digit_def spelling_view_def Let_def scan_macro_space[OF assms] del: lx_scan.simps)

private lemma scan_macro_close:
  assumes "\<not> lx_space x"
  shows "lx_scan (Suc (Suc n)) (close_char d # CHR '' '' # x # xs) a ((d,b) # st) =
    lx_scan n (x # xs) (Group d (rev a) # b) st"
  by (cases d; subst lx_scan.simps;
        simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def lx_name_start_def
           lx_digit_def spelling_view_def Let_def scan_macro_space[OF assms] del: lx_scan.simps)

lemma scan_macro_tree:
  assumes valid: "macro_token_ok t" and boundary: "\<not> lx_space c"
  shows "lx_scan (macro_steps t + n) (macro_tree_text t @ c # rest) a st =
    lx_scan n (c # rest) (t # a) st"
  using valid boundary
proof (induction t arbitrary: n c rest a st)
  case (Atom k s)
  then show ?case
    by (cases k; simp only: macro_tree_text.simps macro_steps.simps append_assoc append_Cons append_Nil
          numeral_2_eq_2 add_Suc add_0; auto intro: macro_scan_number macro_scan_punct macro_scan_word
          simp del: macro_token_ok.simps(3) lx_scan.simps)
next
  case (Group d ts)
  let ?suffix = "CHR '' '' # c # rest"
  let ?xs = "concat (map macro_tree_text ts) @ close_char d # ?suffix"
  let ?k = "sum_list (map macro_steps ts) + Suc (Suc n)"
  have ok: "list_all macro_token_ok ts" using Group.prems(1) by simp
  obtain x xs where eq: "?xs = x # xs" and x: "\<not> lx_space x"
    using tokens_first[OF ok close_not_space, of d ?suffix] by blast
  have head: "lx_scan (Suc (Suc ?k)) (open_char d # CHR '' '' # ?xs) a st =
      lx_scan ?k ?xs [] ((d,a) # st)"
    unfolding eq by (rule scan_macro_open[OF x])
  have body: "lx_scan ?k ?xs [] ((d,a) # st) =
       lx_scan (Suc (Suc n)) (close_char d # ?suffix) (rev ts) ((d,a) # st)"
    using scan_macro_children[OF ok close_not_space[of d], where n="Suc (Suc n)" and rest="?suffix" and a="[]" and st="(d,a) # st"]
    by (simp only: append_Nil2; blast intro: Group.IH)
  have fuel: "macro_steps (Group d ts) + n = Suc (Suc ?k)" by simp
  show ?case using trans[OF head body]
    by (simp only: fuel group_spelling append_assoc append_Cons append_Nil
      scan_macro_close[OF Group.prems(2)] rev_rev_ident)
qed

lemma macro_token_fuel:
  assumes "macro_token_ok t"
  shows "macro_steps t \<le> length (macro_tree_text t)"
  using assms
proof (induction t)
  case (Atom k s)
  from macro_atom_first[OF Atom.prems] obtain c cs where "s = c # cs" by blast
  then show ?case by simp
next
  case (Group d ts)
  have each: "macro_steps x \<le> length (macro_tree_text x)" if "x \<in> set ts" for x
    using that Group.prems by (intro Group.IH; simp add: list_all_iff)
  have all: "sum_list (map macro_steps ts) \<le> length (concat (map macro_tree_text ts))"
    using each by (induction ts; simp; force intro: add_le_mono)
  show ?case using all by (cases d; simp)
qed

fun macro_tokens where
  "macro_tokens (MacroRules s lhs rhs) = [Atom NameTok ''macro_rules'',ty_sym ''!'', Atom NameTok s,
       Group Curly [Group Round lhs,ty_sym ''=>'',Group Curly rhs]]"
| "macro_tokens (MacroInvocation s args) = [Atom NameTok s, ty_sym ''!'', Group Round args,ty_sym '';'']"

fun macro_item_steps where
  "macro_item_steps (MacroRules s lhs rhs) =
     11 + macro_steps (Group Round lhs) + macro_steps (Group Curly rhs)"
| "macro_item_steps (MacroInvocation s args) = 5 + macro_steps (Group Round args)"

lemma macro_item_fuel:
  assumes "macro_shape m"
  shows "macro_item_steps m \<le> length (macro_item_text m)"
proof (cases m)
  case (MacroRules s lhs rhs)
  have valid: "macro_token_ok (Group Round lhs)" "macro_token_ok (Group Curly rhs)"
    using assms unfolding MacroRules by simp_all
  show ?thesis unfolding MacroRules using macro_token_fuel[OF valid(1)] macro_token_fuel[OF valid(2)]
    by (simp only: macro_item_steps.simps macro_item_text.simps length_append; simp; arith)
next
  case (MacroInvocation s args)
  have valid: "macro_token_ok (Group Round args)" and word: "macro_word s"
    using assms unfolding MacroInvocation by (simp_all add: macro_name_ok_def)
  obtain c cs where "s = c # cs" by (rule word_first[OF word])
  then show ?thesis unfolding MacroInvocation using macro_token_fuel[OF valid]
    by (simp only: macro_item_steps.simps macro_item_text.simps length_append; simp; arith)
qed

private lemma scan_macro_list:
  assumes ok: "list_all macro_token_ok ts" and boundary: "\<not> lx_space c"
  shows "lx_scan (sum_list (map macro_steps ts) + n) (concat (map macro_tree_text ts) @ c # rest) a st =
         lx_scan n (c # rest) (rev ts @ a) st"
  by (rule scan_macro_children[OF ok boundary]; rule scan_macro_tree; assumption)

private lemma scan_macro_semicolon:
  "lx_scan (Suc n) (CHR '';'' # rest) a st = lx_scan n rest (ty_sym '';'' # a) st"
  by (cases rest; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def
        lx_delim_def lx_name_start_def lx_digit_def ty_sym_def spelling_view_def Let_def del: lx_scan.simps)

private lemma scan_macro_brace:
  "lx_scan (Suc n) (CHR ''}'' # rest) a ((Curly,b)#st) = lx_scan n rest (Group Curly (rev a) # b) st"
  by (cases rest; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def
        lx_delim_def lx_name_start_def lx_digit_def spelling_view_def Let_def del: lx_scan.simps)

lemma macro_starts:
  "\<exists>c cs. (if macro_shape m then macro_item_text m else ''_'') = c # cs \<and>
        \<not> lx_space c \<and> c \<noteq> CHR 0xEF"
proof (cases "macro_shape m")
  case False
  then show ?thesis by (simp add: lx_space_def)
next
  case True
  then show ?thesis
  proof (cases m)
    case (MacroRules s lhs rhs)
    show ?thesis unfolding if_P[OF True] MacroRules by (simp add: lx_space_def)
  next
    case (MacroInvocation s args)
    have name: "macro_word s" using True unfolding MacroInvocation by (simp add: macro_name_ok_def)
    then obtain c cs where word: "s = c # cs" "\<not> lx_space c" "c \<noteq> CHR 0xEF"
      by (rule word_first)
    show ?thesis
      apply (subst if_P[OF True])
      unfolding MacroInvocation macro_item_text.simps word(1) append_Cons
      by (simp add: word(2,3))
  qed
qed

lemma scan_macro_item:
  assumes "macro_shape m"
  shows "lx_scan (macro_item_steps m + n) (macro_item_text m @ rest) a st =
         lx_scan n rest (rev (macro_tokens m) @ a) st"
proof (cases m)
  case (MacroInvocation s args)
  let ?call = "[Atom NameTok s, ty_sym ''!'', Group Round args]"
  have valid: "list_all macro_token_ok ?call"
    using assms unfolding MacroInvocation by (simp add: ty_sym_def macro_name_ok_def)
  have sep: "\<not> lx_space (CHR '';'')" by eval
  have eq: "macro_item_steps m + n = sum_list (map macro_steps ?call) + Suc n"
    unfolding MacroInvocation by (simp add: ty_sym_def)
  show ?thesis unfolding eq
    using scan_macro_list[OF valid sep, of "Suc n" rest a st]
    unfolding MacroInvocation by (simp add: ty_sym_def scan_macro_semicolon del: lx_scan.simps)
next
  case (MacroRules s lhs rhs)
  let ?start = "[Atom NameTok ''macro_rules'', ty_sym ''!'', Atom NameTok s]"
  let ?body = "[Group Round lhs,ty_sym ''=>'',Group Curly rhs]"
  let ?head = "rev ?start @ a"
  let ?k = "sum_list (map macro_steps ?body) + Suc n"
  let ?text = "concat (map macro_tree_text ?body) @ CHR ''}'' # rest"
  have key: "macro_word ''macro_rules''" by eval
  have valid: "list_all macro_token_ok ?start" "list_all macro_token_ok ?body"
    using assms unfolding MacroRules by (simp_all add: ty_sym_def key macro_name_ok_def)
  have open_ok: "\<not> lx_space (CHR ''{'')" and close_ok: "\<not> lx_space (CHR ''}'')" by eval+
  have eq: "macro_item_steps m + n = sum_list (map macro_steps ?start) + Suc (Suc ?k)"
    unfolding MacroRules by (simp add: ty_sym_def add.assoc)
  have start: "lx_scan (macro_item_steps m + n) (macro_item_text m @ rest) a st =
       lx_scan (Suc (Suc ?k)) (CHR ''{'' # CHR '' '' # ?text) ?head st"
    unfolding eq using scan_macro_list[OF valid(1) open_ok, of "Suc (Suc ?k)" "CHR '' '' # ?text" a st]
    unfolding MacroRules by (simp add: ty_sym_def del: lx_scan.simps)
  obtain c cs where spelling: "?text = c # cs" and c: "\<not> lx_space c"
    using tokens_first[OF valid(2) close_ok, of rest] by blast
  have enter: "lx_scan (Suc (Suc ?k)) (CHR ''{'' # CHR '' '' # ?text) ?head st =
       lx_scan ?k ?text [] ((Curly,?head)#st)"
    unfolding spelling using scan_macro_open[OF c, of ?k Curly cs ?head st] by (simp only: open_char.simps)
  have body: "lx_scan ?k ?text [] ((Curly,?head)#st) =
       lx_scan (Suc n) (CHR ''}'' # rest) (rev ?body) ((Curly,?head)#st)"
    using scan_macro_list[OF valid(2) close_ok, of "Suc n" rest "[]" "(Curly,?head)#st"] by (simp only: append_Nil2)
  show ?thesis using trans[OF start trans[OF enter body]]
    unfolding MacroRules by (simp only: scan_macro_brace rev_rev_ident macro_tokens.simps rev.simps
       append_assoc append_Cons append_Nil)
qed

lemma macro_tokens_head:
  "read_module_lints (macro_tokens m @ rest) = Some ([],macro_tokens m @ rest)"
  by (cases m; simp)

lemma read_printed_macro:
  assumes valid: "macro_shape m"
  shows "read_item (Suc n) tab (macro_tokens m @ rest) = Some (IMacro m,rest)"
proof (cases m)
  case (MacroRules s lhs rhs)
  have ok: "macro_shape (MacroRules s lhs rhs)" using valid unfolding MacroRules .
  show ?thesis unfolding MacroRules macro_tokens.simps
    by (subst read_item.simps(2); simp add: read_vis_def token_name_def ty_sym_def read_macro_def ok
         del: macro_shape.simps read_item.simps)
next
  case (MacroInvocation s args)
  have good: "decl_name s" and other: "s \<noteq> ''macro_rules''"
    using valid unfolding MacroInvocation by (simp_all add: macro_name_ok_def)
  have names: "s \<noteq> ''fn''" "s \<noteq> ''struct''" "s \<noteq> ''enum''" "s \<noteq> ''use''"
    "s \<noteq> ''mod''" "s \<noteq> ''impl''" "s \<noteq> ''trait''" "s \<noteq> ''type''" "s \<noteq> ''const''" "''pub'' \<noteq> s"
    using good by (auto simp: decl_name_def ty_ident_def)
  have ok: "macro_shape (MacroInvocation s args)" using valid unfolding MacroInvocation .
  show ?thesis unfolding MacroInvocation macro_tokens.simps
    by (subst read_item.simps(2); simp add: read_vis_def token_name_def ty_sym_def read_macro_def ok names other
         del: macro_shape.simps read_item.simps)
qed

private lemma macro_arm_names:
  assumes "macro_arm ts = Some (lhs,rhs)"
  shows "concat (map token_names ts) = concat (map token_names lhs) @ concat (map token_names rhs)"
  using assms by (induction ts rule: macro_arm.induct; auto simp: ty_sym_def split: if_splits)

private lemma read_macro_origin:
  assumes read: "read_macro tag ts = Some (m,rest)"
  shows "macro_shape m \<and> (\<exists>prefix. Atom NameTok tag # ts = prefix @ rest \<and>
    concat (map token_names prefix) = concat (map token_names (macro_tokens m)))"
proof -
  obtain bang head tok more where shape: "ts = bang # head # tok # more"
    using read by (auto simp: read_macro_def split: list.splits)
  have parse: "bang = ty_sym ''!''" "macro_shape m" "more = rest"
    using read unfolding shape read_macro_def
    by (auto simp: Option.bind_eq_Some_conv split: if_splits)
  have token: "(if tag = ''macro_rules'' then
           (case (head,tok) of (Atom NameTok s,Group Curly body) \<Rightarrow>
               map_option (\<lambda>(lhs,rhs). MacroRules s lhs rhs) (macro_arm body)
            | _ \<Rightarrow> None)
         else (case head of Group Round args \<Rightarrow>
            if tok = ty_sym '';'' then Some (MacroInvocation tag args) else None
          | _ \<Rightarrow> None)) = Some m"
    using read unfolding shape read_macro_def
    by (auto simp: Option.bind_eq_Some_conv split: if_splits)
  let ?pre = "[Atom NameTok tag,bang,head,tok]"
  have eq: "concat (map token_names ?pre) = concat (map token_names (macro_tokens m))"
  proof (cases "tag = ''macro_rules''")
    case True
    obtain s body lhs rhs where h: "head = Atom NameTok s" "tok = Group Curly body"
       "macro_arm body = Some (lhs,rhs)" "m = MacroRules s lhs rhs"
      using token True by (auto simp: map_option_eq_Some split: lexeme.splits lex_kind.splits delim.splits prod.splits)
    show ?thesis using macro_arm_names[OF h(3)] by (simp add: h parse True ty_sym_def)
  next
    case False
    then show ?thesis using token parse(1)
      by (auto simp: ty_sym_def split: lexeme.splits delim.splits if_splits)
  qed
  show ?thesis by (intro conjI[OF parse(2)] exI[of _ ?pre]; simp only: shape parse(3) eq append_Cons append_Nil simp_thms)
qed

lemma read_source_macro:
  assumes read: "read_item (Suc n) tab tokens = Some (IMacro m,rest)"
      and source: "list_all (source_token_valid tab) tokens"
  shows "macro_shape m \<and> printed_token_names_known tab (macro_tokens m) \<and>
    list_all (source_token_valid tab) rest"
proof -
  note dispatch = read[unfolded read_item.simps(2)]
  obtain pair where pair: "read_attrs (Suc n) tokens = Some pair"
    using dispatch[unfolded Option.bind_eq_Some_conv] by blast
  obtain attrs head where attrs: "read_attrs (Suc n) tokens = Some (attrs,head)"
    using pair by (cases pair) auto
  note after_attrs = dispatch[simplified attrs Option.bind.simps prod.case]
  obtain visibility where visibility: "read_vis head = Some visibility"
    using after_attrs[unfolded Option.bind_eq_Some_conv] by blast
  obtain v suffix where v: "read_vis head = Some (v,suffix)" using visibility by (cases visibility) auto
  note after_vis = after_attrs[simplified v Option.bind.simps prod.case]
  obtain tag body where tag: "suffix = Atom NameTok tag # body"
    using after_vis by (cases suffix; auto split: lexeme.splits lex_kind.splits)
  note raw = after_vis[simplified tag list.case lexeme.case lex_kind.case Let_def]
  have parsed: "read_macro tag body = Some (m,rest)"
    using raw
    apply (auto simp: Option.bind_eq_Some_conv map_option_eq_Some attributed_item_def
        split: if_splits prod.splits option.splits list.splits lexeme.splits delim.splits)
    subgoal for b
      apply (cases b; simp)
      subgoal for t ts
        apply (drule spec[where x=t], drule spec[where x=ts])
        apply (cases t; simp)
        subgoal for d xs
          apply (drule spec[where x=d], drule spec[where x=xs])
          by (cases d; auto)
        done
      done
    subgoal for b
      apply (cases b; simp)
      subgoal for t ts
        apply (drule spec[where x=t], drule spec[where x=ts])
        apply (cases t; simp)
        subgoal for d xs
          apply (drule spec[where x=d], drule spec[where x=xs])
          by (cases d; auto)
        done
      done
    done
  obtain prefix where pre: "tokens = prefix @ head" using read_attrs_is_prefix[OF attrs] by blast
  have valid: "list_all (source_token_valid tab) (Atom NameTok tag # body)"
    using source unfolding pre read_visibility_tokens[OF v] tag by (simp add: list_all_append)
  obtain used where ok: "macro_shape m" and taken: "Atom NameTok tag # body = used @ rest"
      and names: "concat (map token_names used) = concat (map token_names (macro_tokens m))"
    using read_macro_origin[OF parsed] by blast
  have known: "printed_token_names_known tab used" by (rule source_prefix_names_known[OF valid taken])
  show ?thesis using valid[unfolded taken] known ok by (simp add: list_all_append printed_token_names_known_def names)
qed

end
end
