theory Roundtrip_Visibility
  imports Roundtrip_Name_Lexer Roundtrip_Symbols Roundtrip_Source_Tokens
begin

context begin

fun visibility_tokens where
  "visibility_tokens Priv = []"
| "visibility_tokens Pub = [Atom NameTok ''pub'']"
| "visibility_tokens PubCrate = [Atom NameTok ''pub'', Group Round [Atom NameTok ''crate'']]"

fun visibility_steps where
  "visibility_steps Priv = 0"
| "visibility_steps Pub = 2"
| "visibility_steps PubCrate = 5"

lemma read_visibility:
  assumes "name \<noteq> ''pub''"
  shows "read_vis (visibility_tokens v @ Atom NameTok name # rest) = Some (v, Atom NameTok name # rest)"
  using assms by (cases v; simp add: read_vis_def token_name_def)

lemma visibility_fuel: "visibility_steps v \<le> length (vis_text v)"
  by (cases v) simp_all

private lemma visibility_space:
  assumes "\<not> lx_space c"
  shows "lx_scan (Suc n) (CHR '' '' # c # rest) a st = lx_scan n (c # rest) a st"
  using assms by (subst lx_scan.simps; simp add: lx_space_def del: lx_scan.simps)

private lemma visibility_open_round:
  "lx_scan (Suc n) (CHR ''('' # s) a st = lx_scan n s [] ((Round, a) # st)"
  by (cases s; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def spelling_view_def Let_def del: lx_scan.simps)

private lemma visibility_close_round:
  "lx_scan (Suc n) (CHR '')'' # s) a ((Round, outer) # st) =
    lx_scan n s (Group Round (rev a) # outer) st"
  by (cases s; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def spelling_view_def Let_def del: lx_scan.simps)

lemma scan_visibility:
  assumes following: "\<not> lx_space c"
  shows "lx_scan (visibility_steps v + n) (vis_text v @ c # rest) a st =
      lx_scan n (c # rest) (rev (visibility_tokens v) @ a) st"
proof -
  have pub: "printed_identifier ''pub''" and crate: "printed_identifier ''crate''"
    by (simp_all add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have sep_space: "CHR '' '' = CHR ''('' \<or> CHR '' '' = CHR '' '' \<or> CHR '' '' = CHR '')'' \<or>
      CHR '' '' = CHR '';'' \<or> CHR '' '' = CHR '','' \<or> CHR '' '' = CHR '':''" by simp
  have sep_open: "CHR ''('' = CHR ''('' \<or> CHR ''('' = CHR '' '' \<or> CHR ''('' = CHR '')'' \<or>
      CHR ''('' = CHR '';'' \<or> CHR ''('' = CHR '','' \<or> CHR ''('' = CHR '':''" by simp
  have sep_close: "CHR '')'' = CHR ''('' \<or> CHR '')'' = CHR '' '' \<or> CHR '')'' = CHR '')'' \<or>
      CHR '')'' = CHR '';'' \<or> CHR '')'' = CHR '','' \<or> CHR '')'' = CHR '':''" by simp
  show ?thesis
  proof (cases v)
    case Priv
    then show ?thesis by (simp del: lx_scan.simps)
  next
    case Pub
    have read: "lx_scan (Suc (Suc n)) (''pub '' @ c # rest) a st =
        lx_scan (Suc n) (CHR '' '' # c # rest) (Atom NameTok ''pub'' # a) st"
      using scan_printed_identifier[OF pub sep_space, of "Suc n" "c # rest" a st]
      by (simp only: append_Cons append_Nil)
    have fuel: "2 + n = Suc (Suc n)" by simp
    show ?thesis unfolding Pub using read by (simp only: visibility_steps.simps vis_text.simps
        visibility_tokens.simps fuel read visibility_space[OF following] rev.simps append_Cons append_Nil)
  next
    case PubCrate
    let ?acc = "Atom NameTok ''pub'' # a"
    let ?frame = "(Round, ?acc) # st"
    let ?tail = "CHR '')'' # CHR '' '' # c # rest"
    have read_pub: "lx_scan (Suc (Suc (Suc (Suc (Suc n))))) (''pub(crate) '' @ c # rest) a st =
        lx_scan (Suc (Suc (Suc (Suc n)))) (''(crate) '' @ c # rest) ?acc st"
      using scan_printed_identifier[OF pub sep_open, of "Suc (Suc (Suc (Suc n)))" "''crate) '' @ c # rest" a st]
      by (simp only: append_Cons append_Nil)
    have read_crate: "lx_scan (Suc (Suc (Suc n))) (''crate'' @ ?tail) [] ?frame =
        lx_scan (Suc (Suc n)) ?tail [Atom NameTok ''crate''] ?frame"
      using scan_printed_identifier[OF crate sep_close, of "Suc (Suc n)" "CHR '' '' # c # rest" "[]" "?frame"]
      by (simp only: append_Cons append_Nil)
    have fuel: "5 + n = Suc (Suc (Suc (Suc (Suc n))))" by simp
    show ?thesis unfolding PubCrate using read_pub
      by (simp only: visibility_steps.simps vis_text.simps visibility_tokens.simps fuel append_Cons append_Nil
          visibility_open_round read_crate[unfolded append_Cons append_Nil] visibility_close_round
          visibility_space[OF following] rev.simps)
  qed
qed


lemma read_visibility_tokens:
  assumes "read_vis original = Some (v,rest)"
  shows "original = visibility_tokens v @ rest"
proof (cases "ty_starts (token_name ''pub'') original")
  case False
  with assms show ?thesis
    by (simp add: read_vis_def)
next
  case True
  obtain tail where pre: "original = Atom NameTok ''pub'' # tail"
  proof (cases original)
    case Nil
    with True show ?thesis by simp
  next
    case (Cons t tail)
    with True have "ty_same_atom (token_name ''pub'') t" by simp
    then have "t = Atom NameTok ''pub''" by (cases t; simp add: token_name_def)
    with Cons show ?thesis using that by blast
  qed
  have reads: "(case tail of [] \<Rightarrow> Some (Pub,[])
      | first # more \<Rightarrow> (if first = Group Round [token_name ''crate'']
          then Some (PubCrate,more) else Some (Pub,first # more))) = Some (v,rest)"
    using assms True unfolding read_vis_def pre by simp
  show ?thesis unfolding pre using reads
    by (cases tail; auto simp: token_name_def split: if_splits)
qed

lemma read_visibility_names_known:
  assumes "read_vis ts = Some (v,rest)" "list_all (source_token_valid tab) ts"
  shows "printed_token_names_known tab (visibility_tokens v)"
  by (rule source_prefix_names_known[OF assms(2) read_visibility_tokens[OF assms(1)]])

end

end
