theory Roundtrip_Symbols
  imports RustLight_Syntax.Parser RustLight_Syntax.Printer
begin

context begin

text \<open>Appending a spelling does not change any previously assigned symbol.\<close>

private lemma checked_index_value:
  assumes "checked_index n = Some i"
  shows "index_value i = n"
  using assms by (auto simp: checked_index_def index_value_def unat_of_nat integer_of_nat_eq_of_nat mod_less split: if_splits)

private lemma next_index_value:
  assumes "index_next i = Some j"
  shows "index_value j = Suc (index_value i)"
  using assms by (simp add: index_next_def checked_index_value)

private lemma match_position:
  assumes "symbol_position bytes start names = Some (i, True)"
  shows "\<exists>n<length names. index_value i = index_value start + n \<and> names ! n = bytes"
  using assms
proof (induction names arbitrary: start)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "bytes = x")
    case True
    with Cons.prems show ?thesis by (intro exI[of _ 0]; simp add: same_bytes_def)
  next
    case False
    then obtain j where step: "index_next start = Some j" and tail: "symbol_position bytes j xs = Some (i, True)"
      using Cons.prems by (cases "index_next start"; simp_all add: same_bytes_def)
    from Cons.IH[OF tail] obtain n where "n < length xs" "index_value i = index_value j + n" "xs ! n = bytes"
      by blast
    then show ?thesis by (intro exI[of _ "Suc n"]; simp add: next_index_value[OF step])
  qed
qed

lemma symbol_spelling:
  assumes "symbol tab s = Some i"
  shows "spelling tab i = Some (source_bytes s)"
proof (cases tab)
  case (SymTab names)
  from assms obtain n where found: "symbol_position (source_bytes s) 0 names = Some (i, True)"
    unfolding SymTab symbol_def by (cases "symbol_position (source_bytes s) 0 names"; auto split: prod.splits bool.splits)
  obtain n where "n < length names" "index_value i = index_value 0 + n" "names ! n = source_bytes s"
    using match_position[OF found] by blast
  then show ?thesis unfolding SymTab by (simp add: at_index_def index_value_def zero_ast_index_def)
qed

lemma printed_name:
  assumes "symbol tab s = Some i"
  shows "name_text tab i = s"
proof -
  have "source_chars (source_bytes t) = t" for t
    by (induction t) (simp_all add: source_bytes_def source_chars_def
          char_of_byte_def byte_of_char_def unat_of_nat)
  with symbol_spelling[OF assms] show ?thesis by (simp add: name_text_def)
qed

private lemma left_match:
  assumes "symbol_position bytes start names = Some (i, True)"
  shows "symbol_position bytes start (names @ extra) = Some (i, True)"
  using assms by (induction names arbitrary: start; auto simp: same_bytes_def Option.bind_eq_Some_conv split: option.splits)

private lemma added_match:
  assumes "symbol_position bytes start names = Some (i, False)"
  shows "symbol_position bytes start (names @ [bytes]) = Some (i, True)"
  using assms by (induction names arbitrary: start; auto simp: same_bytes_def Option.bind_eq_Some_conv split: option.splits)

private lemma intern_lookup:
  assumes "intern tab bytes = Some (tab', i)"
  shows "lookup_symbol tab' bytes = Some i"
  using assms
  by (cases tab; auto simp: left_match added_match split: option.splits prod.splits bool.splits)

private lemma intern_keeps:
  assumes "intern tab fresh = Some (tab', j)" and "lookup_symbol tab bytes = Some i"
  shows "lookup_symbol tab' bytes = Some i"
  using assms
  by (cases tab; auto simp: left_match split: option.splits prod.splits bool.splits)

private definition add_names where
  "add_names names tab = fold
    (\<lambda>s state. Option.bind state (\<lambda>t. map_option fst (intern t (source_bytes s)))) names (Some tab)"

private lemma add_names_step [simp]:
  "add_names [] tab = Some tab"
  "add_names (s # ss) tab = Option.bind (intern tab (source_bytes s)) (\<lambda>(t,i). add_names ss t)"
proof -
  show "add_names [] tab = Some tab" by (simp add: add_names_def)
  have "fold (\<lambda>s state. Option.bind state (\<lambda>t. map_option fst (intern t (source_bytes s)))) ss None = None"
    by (induction ss) simp_all
  then show "add_names (s # ss) tab = Option.bind (intern tab (source_bytes s)) (\<lambda>(t,i). add_names ss t)"
    by (cases "intern tab (source_bytes s)"; auto simp: add_names_def)
qed

private lemma names_kept:
  assumes "add_names names tab = Some tab'" and "symbol tab s = Some i"
  shows "symbol tab' s = Some i"
  using assms by (induction names arbitrary: tab; auto simp: Option.bind_eq_Some_conv symbol_def
      split: option.splits prod.splits intro: intern_keeps)

private lemma names_added:
  assumes "add_names names tab = Some tab'" and "s \<in> set names"
  shows "\<exists>i. symbol tab' s = Some i"
  using assms
proof (induction names arbitrary: tab)
  case Nil
  then show ?case by simp
next
  case (Cons name names)
  then obtain extended i where current: "intern tab (source_bytes name) = Some (extended, i)"
    and rest: "add_names names extended = Some tab'"
    by (auto simp: Option.bind_eq_Some_conv split: option.splits prod.splits)
  from Cons.prems(2) have "s = name \<or> s \<in> set names" by simp
  then show ?case
  proof
    assume "s = name"
    then have "symbol extended s = Some i" using intern_lookup[OF current] by (simp add: symbol_def)
    then show ?case using names_kept[OF rest] by blast
  next
    assume "s \<in> set names"
    then show ?case using Cons.IH[OF rest] by blast
  qed
qed

lemma intern_tokens_lookup:
  assumes "intern_tokens tab tokens = Some tab'"
    and "s \<in> set ([] # concat (map token_names tokens))"
  shows "\<exists>i. symbol tab' s = Some i"
  using assms unfolding intern_tokens_def add_names_def[symmetric] by (rule names_added)

lemma intern_tokens_keeps:
  assumes "intern_tokens tab tokens = Some tab'" "symbol tab s = Some i"
  shows "symbol tab' s = Some i"
  using assms unfolding intern_tokens_def add_names_def[symmetric] by (rule names_kept)

private lemma intern_existing:
  assumes "symbol tab s = Some i"
  shows "intern tab (source_bytes s) = Some (tab,i)"
  using assms by (cases tab; auto simp: symbol_def split: option.splits prod.splits bool.splits)

lemma intern_known_tokens:
  assumes "list_all (\<lambda>s. symbol tab s \<noteq> None) ([] # concat (map token_names tokens))"
  shows "intern_tokens tab tokens = Some tab"
proof -
  have "list_all (\<lambda>s. symbol tab s \<noteq> None) names \<Longrightarrow> add_names names tab = Some tab" for names
    by (induction names; auto simp: intern_existing split: option.splits)
  with assms show ?thesis unfolding intern_tokens_def add_names_def[symmetric] by blast
qed

end

end
