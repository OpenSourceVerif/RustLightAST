theory Roundtrip_Name_Lexer
  imports RustLight_Syntax.Parser
begin

context begin

definition simple_identifier where
  "simple_identifier s = (lx_starts lx_name_start s \<and> list_all lx_name_char s)"

definition printed_identifier where
  "printed_identifier s = (simple_identifier s \<or> (\<exists>bare. s = ''r#'' @ bare \<and> simple_identifier bare))"

private lemma take_name_chars:
  assumes chars: "list_all lx_name_char s" and boundary: "\<not> lx_name_char c"
  shows "lx_span lx_name_char (s @ c # cs) = (s,c # cs)"
  using assms by (induction s; simp add: lx_span_def)

private lemma name_boundary:
  assumes "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''['' \<or> c = CHR ''.''"
  shows "\<not> lx_name_char c" "c \<noteq> CHR ''#''" "c \<noteq> CHR 0x22" "c \<noteq> CHR 0x27"
  using assms by (auto simp: lx_name_char_def lx_name_start_def lx_digit_def)

private lemma next_simple_name:
  assumes name: "simple_identifier s" and boundary: "\<not> lx_name_char c" "c \<noteq> CHR ''#''" "c \<noteq> CHR 0x22" "c \<noteq> CHR 0x27"
  shows "lx_next (s @ c # cs) = Some (NameTok, s, c # cs)"
proof -
  have span: "lx_span lx_name_char (s @ c # cs) = (s,c # cs)"
    using name boundary(1) by (auto simp: simple_identifier_def intro: take_name_chars)
  obtain first tail where s: "s = first # tail" and first: "lx_name_start first"
    using name by (cases s; auto simp: simple_identifier_def)
  have hashes: "lx_span ((=) (CHR ''#'')) (c # cs) = ([],c # cs)"
    using boundary(2) by (simp add: lx_span_def)
  have "lx_word (s @ c # cs) = Some (NameTok, s, c # cs)"
    unfolding lx_word_def span prod.case
    using boundary(3,4)
    by (simp add: hashes Let_def)
  then show ?thesis by (simp add: lx_next_def s first)
qed

private lemma next_raw_ident:
  assumes name: "simple_identifier s" and boundary: "\<not> lx_name_char c" "c \<noteq> CHR ''#''" "c \<noteq> CHR 0x22" "c \<noteq> CHR 0x27"
  shows "lx_next (''r#'' @ s @ c # cs) = Some (NameTok, ''r#'' @ s, c # cs)"
proof -
  have span: "lx_span lx_name_char (s @ c # cs) = (s,c # cs)"
    using name boundary(1) by (auto simp: simple_identifier_def intro: take_name_chars)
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

lemma scan_identifier_at_name_boundary:
  assumes name: "printed_identifier s" and boundary: "\<not> lx_name_char c" "c \<noteq> CHR ''#''" "c \<noteq> CHR 0x22" "c \<noteq> CHR 0x27"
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

lemma scan_identifier_before_postfix:
  assumes name: "printed_identifier s" and boundary: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or>
      c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''['' \<or> c = CHR ''.''"
  shows "lx_scan (Suc n) (s @ c # cs) a st = lx_scan n (c # cs) (Atom NameTok s # a) st"
  by (rule scan_identifier_at_name_boundary[OF name name_boundary[OF boundary]])

lemma scan_identifier_before_closure_bar:
  assumes "printed_identifier s"
  shows "lx_scan (Suc n) (s @ CHR ''|'' # cs) a st = lx_scan n (CHR ''|'' # cs) (Atom NameTok s # a) st"
  by (rule scan_identifier_at_name_boundary[OF assms]; simp add: lx_name_char_def lx_name_start_def lx_digit_def)

lemma scan_printed_identifier_at_separator:
  assumes name: "printed_identifier s" and boundary: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']''"
  shows "lx_scan (Suc n) (s @ c # cs) a st = lx_scan n (c # cs) (Atom NameTok s # a) st"
proof -
  have "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or>
       c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''['' \<or> c = CHR ''.''"
    using boundary by blast
  from scan_identifier_before_postfix[OF name this] show ?thesis .
qed

lemma scan_printed_identifier:
  assumes name: "printed_identifier s" and boundary: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':''"
  shows "lx_scan (Suc n) (s @ c # cs) a st =
         lx_scan n (c # cs) (Atom NameTok s # a) st"
proof -
  have sep: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or>
      c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']''" using boundary by blast
  show ?thesis by (rule scan_printed_identifier_at_separator[OF name sep])
qed


lemma scan_lifetime_at_boundary:
  assumes name_well_formed: "printed_identifier name"
    and boundary: "\<not> lx_name_char c" "c \<noteq> CHR 0x27" "c \<noteq> CHR ''#''"
  shows "lx_scan (Suc n) (CHR 0x27 # name @ c # rest) a st =
      lx_scan n (c # rest) (Atom NameTok (CHR 0x27 # name) # a) st"
proof -
  let ?after = "c # rest"
  have no_edge: "CHR 0x27 \<noteq> c" "CHR ''#'' \<noteq> c" using boundary by auto
  have name: "lx_apo (name @ ?after) = Some (NameTok,CHR 0x27 # name,?after)"
  proof (cases "simple_identifier name")
    case True
    have span: "lx_span lx_name_char (name @ ?after) = (name,?after)"
      using True boundary(1) unfolding simple_identifier_def by (blast intro: take_name_chars)
    obtain c cs where head: "name = c # cs" "lx_name_start c"
      using True unfolding simple_identifier_def by (cases name; auto)
    have start: "lx_starts lx_name_start (name @ ?after)" using head(2) unfolding head(1) by simp
    show ?thesis by (simp add: lx_apo_def start span Let_def no_edge)
  next
    case False
    obtain bare where name: "name = ''r#'' @ bare" and bare: "simple_identifier bare"
      using name_well_formed False unfolding printed_identifier_def by blast
    have tail_span: "lx_span lx_name_char (bare @ ?after) = (bare,?after)"
      using bare boundary(1) unfolding simple_identifier_def by (blast intro: take_name_chars)
    obtain c cs where head: "bare = c # cs" "lx_name_start c"
      using bare unfolding simple_identifier_def by (cases bare; auto)
    have not_apostrophe: "c \<noteq> CHR 0x27" using head(2) by (auto simp: lx_name_start_def)
    have span: "lx_span lx_name_char (name @ ?after) = (''r'', CHR ''#'' # bare @ ?after)"
      unfolding name by (simp add: lx_span_def lx_name_char_def lx_name_start_def lx_digit_def)
    have start: "lx_starts lx_name_start (bare @ ?after)" using head(2) unfolding head(1) by simp
    show ?thesis
      unfolding lx_apo_def span prod.case
      using start by (simp add: name lx_prepend_def lx_name_start_def tail_span no_edge)
  qed
  have token: "lx_next (CHR 0x27 # name @ ?after) = Some (NameTok,CHR 0x27 # name,?after)"
    by (simp add: lx_next_def name lx_name_start_def lx_digit_def)
  show ?thesis
    by (subst lx_scan.simps; simp add: token lx_space_def spelling_view_def del: lx_scan.simps)
qed

lemma scan_lifetime_before_space:
  assumes "printed_identifier name"
  shows "lx_scan (Suc n) (CHR 0x27 # name @ CHR '' '' # rest) a st =
      lx_scan n (CHR '' '' # rest) (Atom NameTok (CHR 0x27 # name) # a) st"
  by (rule scan_lifetime_at_boundary[OF assms]; simp add: lx_name_char_def lx_name_start_def lx_digit_def)

end
end
