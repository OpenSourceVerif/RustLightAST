theory Roundtrip_Use
  imports Roundtrip_Function_Prefix Roundtrip_Binary_Expressions Roundtrip_Source_Tokens
begin

context begin

datatype use_form = UseName string sym_id
  | UseAlias string sym_id string sym_id
  | UseStar
  | UseAbsolute sym_id use_form
  | UseAt string sym_id use_form
  | UseGroup "use_form list"

definition use_name where
  "use_name tab s i = (printed_identifier s \<and> ty_ident s \<and> symbol tab s = Some i)"

definition alias_symbol where
  "alias_symbol tab s i = (printed_identifier s \<and> use_alias_name s \<and> symbol tab s = Some i)"

fun use_valid where
  "use_valid tab (UseName s i) = use_name tab s i"
| "use_valid tab (UseAlias s i a j) = (use_name tab s i \<and> alias_symbol tab a j)"
| "use_valid _ UseStar = True"
| "use_valid tab (UseAbsolute root t) = (symbol tab [] = Some root \<and> use_valid tab t)"
| "use_valid tab (UseAt s i t) = (use_name tab s i \<and> use_valid tab t)"
| "use_valid tab (UseGroup ts) = list_all (use_valid tab) ts"

fun use_form_ast where
  "use_form_ast (UseName s i) = UName i"
| "use_form_ast (UseAlias s i a j) = URename i j"
| "use_form_ast UseStar = UGlob"
| "use_form_ast (UseAbsolute root t) = UPath root (use_form_ast t)"
| "use_form_ast (UseAt s i t) = UPath i (use_form_ast t)"
| "use_form_ast (UseGroup ts) = UGroup (map use_form_ast ts)"

fun use_form_tokens where
  "use_form_tokens (UseName s i) = [Atom NameTok s]"
| "use_form_tokens (UseAlias s i a j) = [Atom NameTok s, token_name ''as'', Atom NameTok a]"
| "use_form_tokens UseStar = [ty_sym ''*'']"
| "use_form_tokens (UseAbsolute root t) = ty_sym ''::'' # use_form_tokens t"
| "use_form_tokens (UseAt s i t) = Atom NameTok s # ty_sym ''::'' # use_form_tokens t"
| "use_form_tokens (UseGroup ts) = [Group Curly (join_tokens (ty_sym '','') (map use_form_tokens ts))]"

fun use_form_text where
  "use_form_text (UseName s i) = s"
| "use_form_text (UseAlias s i a j) = s @ '' as '' @ a"
| "use_form_text UseStar = ''*''"
| "use_form_text (UseAbsolute root t) = ''::'' @ use_form_text t"
| "use_form_text (UseAt s i t) = s @ ''::'' @ use_form_text t"
| "use_form_text (UseGroup ts) = braces (comma_join (map use_form_text ts))"

private lemma name_print:
  "use_name tab s i \<Longrightarrow> name_text tab i = s"
  using printed_name by (auto simp: use_name_def)

lemma print_use_form:
  assumes "use_valid tab t"
  shows "use_text tab (use_form_ast t) = use_form_text t"
  using assms
proof (induction t)
  case (UseAlias s i a j)
  have name: "use_name tab s i" and alias_text: "name_text tab j = a"
    using UseAlias.prems printed_name by (auto simp: alias_symbol_def)
  show ?case by (simp only: use_form_ast.simps use_text.simps use_form_text.simps name_print[OF name] alias_text)
next
  case (UseGroup ts)
  have group_render: "map (use_text tab \<circ> use_form_ast) ts = map use_form_text ts"
    using UseGroup.prems UseGroup.IH
    by (intro map_cong[OF refl]; simp add: list_all_iff)
  show ?case by (simp only: use_form_ast.simps use_text.simps map_map group_render use_form_text.simps)
qed (simp_all add: name_print printed_name)

private lemma flat_use_form:
  "use_form_tokens t \<noteq> [] \<and> flat_chunk (ty_sym '','') (use_form_tokens t)"
  by (induction t; simp add: flat_chunk_def token_name_def ty_sym_def)

private lemma use_member_weight:
  "xs \<in> set xss \<Longrightarrow> weight xs \<le> weight (join_tokens (ty_sym '','') xss)"
proof (induction xss)
  case Nil
  then show ?case by simp
next
  case (Cons a xss)
  show ?case
  proof (cases "xs = a")
    case True
    then show ?thesis by simp
  next
    case False
    from Cons.prems False have member: "xs \<in> set xss" and nonempty: "xss \<noteq> []" by auto
    from Cons.IH[OF member] show ?thesis using nonempty by (simp add: ty_sym_def)
  qed
qed

private lemma use_tree_stop:
  assumes "rest = [] \<or> ty_starts (ty_sym '';'') rest"
  shows "\<not> ty_starts (ty_sym ''::'') rest" "\<not> ty_starts (token_name ''as'') rest"
proof -
  have "rest = [] \<or> (\<exists>xs. rest = ty_sym '';'' # xs)"
  proof (cases rest)
    case Nil
    then show ?thesis by simp
  next
    case (Cons t tail)
    then have "ty_same_atom (ty_sym '';'') t" using assms by simp
    then have "t = ty_sym '';''" by (cases t; simp only: ty_sym_def ty_same_atom.simps simp_thms; blast)
    with Cons show ?thesis by blast
  qed
  then show "\<not> ty_starts (ty_sym ''::'') rest" "\<not> ty_starts (token_name ''as'') rest"
    by (elim disjE exE; simp add: token_name_def ty_sym_def)+
qed

lemma read_use_form:
  assumes valid: "use_valid tab t" and budget: "weight (use_form_tokens t) \<le> n"
    and delim: "rest = [] \<or> ty_starts (ty_sym '';'') rest"
  shows "read_use_tree n tab (use_form_tokens t @ rest) = Some (use_form_ast t,rest)"
  using valid budget delim
proof (induction t arbitrary: n rest)
  case (UseName s i)
  then obtain k where n: "n = Suc k" by (cases n; auto)
  have name: "ty_ident s" and lookup: "symbol tab s = Some i"
    using UseName.prems by (simp_all add: use_name_def)
  show ?case unfolding n use_form_tokens.simps use_form_ast.simps append_Cons append_Nil
    by (subst read_use_tree.simps(2); simp add: lookup name use_tree_stop[OF UseName.prems(3)] del: read_use_tree.simps)
next
  case (UseAlias s i a j)
  then obtain k where n: "n = Suc k" by (cases n; auto simp: token_name_def)
  have name: "ty_ident s" and lookup: "symbol tab s = Some i" "symbol tab a = Some j"
    and decl_alias: "use_alias_name a" using UseAlias.prems by (simp_all add: use_name_def alias_symbol_def)
  show ?case unfolding n use_form_tokens.simps use_form_ast.simps append_Cons append_Nil
    by (subst read_use_tree.simps(2); simp add: lookup name decl_alias ty_sym_def token_name_def del: read_use_tree.simps)
next
  case UseStar
  then show ?case by (cases n; simp add: ty_sym_def)
next
  case (UseAbsolute root t)
  then obtain k where n: "n = Suc k" by (cases n; auto simp: ty_sym_def)
  from UseAbsolute.prems have root: "symbol tab [] = Some root" and good: "use_valid tab t"
    and enough: "weight (use_form_tokens t) \<le> k" by (simp_all add: n ty_sym_def)
  have tail: "read_use_tree k tab (use_form_tokens t @ rest) = Some (use_form_ast t,rest)"
    by (rule UseAbsolute.IH[OF good enough UseAbsolute.prems(3)])
  show ?case unfolding n use_form_tokens.simps use_form_ast.simps append_Cons
    by (subst read_use_tree.simps(2); simp add: root tail ty_sym_def del: read_use_tree.simps)
next
  case (UseAt s i t)
  then obtain k where n: "n = Suc k" by (cases n; auto)
  from UseAt.prems have name: "ty_ident s" and lookup: "symbol tab s = Some i" and good: "use_valid tab t"
    and enough: "weight (use_form_tokens t) \<le> k" by (simp_all add: n ty_sym_def use_name_def)
  have tail: "read_use_tree k tab (use_form_tokens t @ rest) = Some (use_form_ast t,rest)"
    by (rule UseAt.IH[OF good enough UseAt.prems(3)])
  show ?case unfolding n use_form_tokens.simps use_form_ast.simps append_Cons
    by (subst read_use_tree.simps(2); simp add: lookup name tail ty_sym_def del: read_use_tree.simps)
next
  case (UseGroup ts)
  let ?body = "join_tokens (ty_sym '','') (map use_form_tokens ts)"
  from UseGroup.prems obtain k where n: "n = Suc k"
    by (cases n; auto simp: weight_def)
  from UseGroup.prems have inner: "weight ?body \<le> k"
    by (simp add: n weight_def)
  have fields: "list_all (\<lambda>x. whole (read_use_tree k tab) (use_form_tokens x) = Some (use_form_ast x)) ts"
    unfolding list_all_iff
  proof (intro ballI)
    fix t
    assume member: "t \<in> set ts"
    have tokens: "use_form_tokens t \<in> set (map use_form_tokens ts)" using member by simp
    have needed: "weight (use_form_tokens t) \<le> k" using use_member_weight[OF tokens] inner by arith
    have good: "use_valid tab t" using member UseGroup.prems(1) by (simp add: list_all_iff)
    have read: "read_use_tree k tab (use_form_tokens t @ []) = Some (use_form_ast t,[])"
      by (rule UseGroup.IH[OF member good needed]; simp)
    from read show "whole (read_use_tree k tab) (use_form_tokens t) = Some (use_form_ast t)"
      by (simp only: append_Nil2 whole_def option.case prod.case list.case)
  qed
  have csv: "ty_csv ?body = map use_form_tokens ts"
    by (rule csv_of_joined_tokens; simp add: list_all_iff flat_use_form)
  have items: "ty_map_options (whole (read_use_tree k tab)) (ty_csv ?body) = Some (map use_form_ast ts)"
    unfolding csv by (rule read_complete_list[where reader="whole (read_use_tree k tab)" and encode=use_form_tokens and expected=use_form_ast, OF fields])
  show ?case unfolding n use_form_tokens.simps use_form_ast.simps append_Cons append_Nil
    by (subst read_use_tree.simps(2); simp only: list.case lexeme.case delim.case items option.map)
qed

fun use_form_steps :: "use_form \<Rightarrow> nat" where
  "use_form_steps (UseName s i) = 1"
| "use_form_steps (UseAlias s i a j) = 5"
| "use_form_steps UseStar = 1"
| "use_form_steps (UseAbsolute root t) = Suc (use_form_steps t)"
| "use_form_steps (UseAt s i t) = 2 + use_form_steps t"
| "use_form_steps (UseGroup ts) =
      (if ts = [] then 2 else 4 + comma_list_steps id (map use_form_steps ts))"

private lemma comma_steps_map:
  "comma_list_steps id (map f xs) = comma_list_steps f xs"
  by (induction xs; simp)

private lemma valid_word_start:
  "printed_identifier name \<Longrightarrow> \<exists>c cs. name = c # cs \<and> \<not> lx_space c"
  by (cases name; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)

private lemma use_form_start:
  assumes "use_valid tab t"
  shows "\<exists>c cs. use_form_text t = c # cs \<and> \<not> lx_space c"
  using assms
proof (cases t)
  case (UseName s i)
  have "printed_identifier s" using assms unfolding UseName by (simp only: use_valid.simps use_name_def; blast)
  from valid_word_start[OF this] show ?thesis unfolding UseName use_form_text.simps .
next
  case (UseAlias s i a j)
  have "printed_identifier s" using assms unfolding UseAlias by (simp only: use_valid.simps use_name_def; blast)
  from valid_word_start[OF this] obtain c cs where "s = c # cs" "\<not> lx_space c" by blast
  then show ?thesis unfolding UseAlias use_form_text.simps by (simp only: append_Cons; blast)
next
  case (UseAt s i child)
  have "printed_identifier s" using assms unfolding UseAt by (simp only: use_valid.simps use_name_def; blast)
  from valid_word_start[OF this] obtain c cs where "s = c # cs" "\<not> lx_space c" by blast
  then show ?thesis unfolding UseAt use_form_text.simps by (simp only: append_Cons; blast)
next
  case (UseGroup ts)
  show ?thesis unfolding UseGroup use_form_text.simps
    by (simp add: braces_def lx_space_def split: if_splits)
qed (simp_all add: lx_space_def)

private lemma scan_use_word_gap:
  assumes word: "printed_identifier word" and first: "\<not> lx_space c"
  shows "lx_scan (Suc (Suc n)) (word @ CHR '' '' # c # rest) a st =
      lx_scan n (c # rest) (Atom NameTok word # a) st"
proof -
  have space: "CHR '' '' = CHR ''('' \<or> CHR '' '' = CHR '' '' \<or> CHR '' '' = CHR '')'' \<or>
      CHR '' '' = CHR '';'' \<or> CHR '' '' = CHR '','' \<or> CHR '' '' = CHR '':''" by simp
  show ?thesis by (simp only: scan_printed_identifier[OF word space] scan_space[OF first])
qed

private lemma scan_use_separator:
  "lx_scan (Suc n) (''::'' @ rest) a st = lx_scan n rest (ty_sym ''::'' # a) st"
  by (cases rest; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_name_start_def lx_digit_def
        lx_punctuation_def lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

private lemma use_group_text_nonempty:
  assumes "list_all (use_valid tab) ts"
  shows "comma_join (map use_form_text ts) = [] \<longleftrightarrow> ts = []"
proof (cases ts)
  case Nil
  then show ?thesis by (simp add: comma_join_def)
next
  case (Cons t ts)
  have head: "use_valid tab t" using assms unfolding Cons by simp
  from use_form_start[OF head] obtain c cs where got: "use_form_text t = c # cs" by blast
  show ?thesis unfolding Cons by (cases ts; simp add: comma_join_def got)
qed

lemma scan_use_form:
  assumes valid: "use_valid tab t"
     and sep: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':''"
  shows "lx_scan (use_form_steps t + n) (use_form_text t @ c # rest) a st =
        lx_scan n (c # rest) (rev (use_form_tokens t) @ a) st"
  using valid sep
proof (induction t arbitrary: n c rest a st)
  case (UseName name i)
  have id: "printed_identifier name" using UseName.prems by (simp add: use_name_def)
  have fuel: "1 + n = Suc n" by simp
  show ?case using scan_printed_identifier[OF id UseName.prems(2), of n rest a st]
    by (simp only: use_form_steps.simps use_form_text.simps use_form_tokens.simps fuel rev.simps append_Cons append_Nil)
next
  case (UseAlias name i alias_name j)
  have names: "printed_identifier name" "printed_identifier alias_name" using UseAlias.prems by (simp_all add: use_name_def alias_symbol_def)
  have as_keyword: "printed_identifier ''as''" by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  have a_start: "\<not> lx_space (CHR ''a'')" by (simp add: lx_space_def)
  obtain x xs where alias_name: "alias_name = x # xs" and x: "\<not> lx_space x"
    using valid_word_start[OF names(2)] by blast
  let ?tail = "alias_name @ c # rest"
  have read_as: "lx_scan (Suc (Suc (Suc n))) (''as '' @ ?tail) (Atom NameTok name # a) st =
      lx_scan (Suc n) ?tail (Atom NameTok ''as'' # Atom NameTok name # a) st"
    using scan_use_word_gap[OF as_keyword x, of "Suc n" "xs @ c # rest" "Atom NameTok name # a" st]
    by (simp only: alias_name append_Cons append_Nil append_assoc)
  have read_left: "lx_scan (Suc (Suc (Suc (Suc (Suc n))))) (name @ '' as '' @ ?tail) a st =
      lx_scan (Suc (Suc (Suc n))) (''as '' @ ?tail) (Atom NameTok name # a) st"
    using scan_use_word_gap[OF names(1) a_start, of "Suc (Suc (Suc n))" "''s '' @ ?tail" a st]
    by (simp only: append_Cons append_Nil append_assoc)
  have budget: "5 + n = Suc (Suc (Suc (Suc (Suc n))))" by simp
  show ?case using trans[OF read_left trans[OF read_as scan_printed_identifier[OF names(2) UseAlias.prems(2)]]]
    by (simp only: use_form_steps.simps use_form_text.simps use_form_tokens.simps budget
       rev.simps append_Cons append_Nil append_assoc token_name_def)
next
  case UseStar
  show ?case using UseStar.prems(2)
    by (elim disjE; simp only: use_form_steps.simps use_form_text.simps use_form_tokens.simps
        rev.simps append_Cons append_Nil One_nat_def add_Suc add_0;
        subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def
        lx_punctuation_def lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)
next
  case (UseAbsolute root t)
  have good: "use_valid tab t" using UseAbsolute.prems by simp
  show ?case using UseAbsolute.IH[OF good UseAbsolute.prems(2), of n rest "ty_sym ''::'' # a" st]
    by (simp only: use_form_steps.simps use_form_text.simps use_form_tokens.simps scan_use_separator[unfolded append_Cons append_Nil]
        add_Suc rev.simps append_assoc append_Cons append_Nil)
next
  case (UseAt name i t)
  have id: "printed_identifier name" and good: "use_valid tab t"
    using UseAt.prems by (simp_all add: use_name_def)
  have colon: "CHR '':'' = CHR ''('' \<or> CHR '':'' = CHR '' '' \<or> CHR '':'' = CHR '')'' \<or>
      CHR '':'' = CHR '';'' \<or> CHR '':'' = CHR '','' \<or> CHR '':'' = CHR '':''" by simp
  let ?text = "use_form_text t @ c # rest"
  let ?k = "use_form_steps t + n"
  let ?acc = "Atom NameTok name # a"
  have head: "lx_scan (Suc (Suc ?k)) (name @ ''::'' @ ?text) a st =
      lx_scan (Suc ?k) (''::'' @ ?text) ?acc st"
    using scan_printed_identifier[OF id colon, of "Suc ?k" "CHR '':'' # ?text" a st]
    by (simp only: append_Cons append_Nil append_assoc)
  have fuel: "2 + use_form_steps t + n = Suc (Suc ?k)" by simp
  show ?case using trans[OF head trans[OF scan_use_separator
      UseAt.IH[OF good UseAt.prems(2), of n rest "ty_sym ''::'' # ?acc" st]]]
    by (simp only: use_form_steps.simps use_form_text.simps use_form_tokens.simps fuel append_assoc
        rev.simps append_Cons append_Nil)
next
  case (UseGroup ts)
  let ?body = "comma_join (map use_form_text ts)"
  let ?tokens = "join_tokens (ty_sym '','') (map use_form_tokens ts)"
  let ?steps = "comma_list_steps use_form_steps ts"
  have good: "list_all (use_valid tab) ts" using UseGroup.prems by simp
  have empty: "?body = [] \<longleftrightarrow> ts = []" by (rule use_group_text_nonempty[OF good])
  have start: "?body \<noteq> [] \<Longrightarrow> \<exists>c cs. ?body = c # cs \<and> \<not> lx_space c"
  proof -
    assume "?body \<noteq> []"
    then obtain t ts' where ts: "ts = t # ts'" using empty by (cases ts) auto
    have "use_valid tab t" using good unfolding ts by simp
    from use_form_start[OF this] obtain x xs where eq: "use_form_text t = x # xs" and x: "\<not> lx_space x"
      by blast
    show ?thesis using x unfolding ts by (cases ts'; simp add: comma_join_def eq)
  qed
  have pieces: "list_all (piece_valid_before (CHR '' '') use_form_steps use_form_text use_form_tokens) ts"
    unfolding list_all_iff
  proof (intro ballI)
    fix t
    assume member: "t \<in> set ts"
    have valid: "use_valid tab t" using good member by (simp add: list_all_iff)
    have scan: "lexes_piece_before (CHR '' '') (use_form_steps t) (use_form_text t) (use_form_tokens t)"
      unfolding lexes_piece_before_def
    proof (intro allI impI)
      fix n a st c rest
      assume "c = CHR '','' \<or> c = CHR '' ''"
      then have sep: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':''" by blast
      show "lx_scan (use_form_steps t + n) (use_form_text t @ c # rest) a st =
        lx_scan n (c # rest) (rev (use_form_tokens t) @ a) st"
        by (rule UseGroup.IH[OF member valid sep])
    qed
    show "piece_valid_before (CHR '' '') use_form_steps use_form_text use_form_tokens t"
      using scan use_form_start[OF valid] by (simp add: piece_valid_before_def)
  qed
  have lexed: "lx_scan (?steps + k) (?body @ CHR '' '' # rest') a' st' =
        lx_scan k (CHR '' '' # rest') (rev ?tokens @ a') st'" for k rest' a' st'
    by (rule scan_comma_list_before[OF pieces])
  have no_tokens: "?body = [] \<Longrightarrow> ?tokens = []" by (simp add: empty)
  have out: "lx_scan ((if ?body = [] then 2 else ?steps + 4) + n)
        (braces ?body @ c # rest) a st = lx_scan n (c # rest) (Group Curly ?tokens # a) st"
    by (rule scan_braced_items; fact no_tokens start lexed)
  show ?case using out
    by (simp only: use_form_steps.simps use_form_text.simps use_form_tokens.simps empty comma_steps_map
        add.commute[of 4] rev.simps append_Cons append_Nil)
qed

lemma use_form_fuel:
  assumes "use_valid tab t"
  shows "use_form_steps t \<le> length (use_form_text t)"
  using assms
proof (induction t)
  case (UseName s i)
  have "printed_identifier s" using UseName.prems by (simp only: use_valid.simps use_name_def; blast)
  then show ?case using valid_word_start[of s] by auto
next
  case (UseAlias s i a j)
  have words: "printed_identifier s" "printed_identifier a"
    using UseAlias.prems by (simp only: use_valid.simps use_name_def alias_symbol_def; blast)+
  have "1 \<le> length s" "1 \<le> length a" using valid_word_start[OF words(1)] valid_word_start[OF words(2)] by auto
  then show ?case by (simp only: use_form_steps.simps use_form_text.simps length_append; simp; arith)
next
  case (UseGroup ts)
  have good: "list_all (use_valid tab) ts" using UseGroup.prems by simp
  have bounds: "list_all (\<lambda>t. use_form_steps t \<le> length (use_form_text t)) ts"
    using UseGroup.IH good by (auto simp only: list_all_iff)
  have le: "comma_list_steps use_form_steps ts \<le> length (comma_join (map use_form_text ts))"
    by (rule comma_list_fuel[OF bounds])
  have empty: "comma_join (map use_form_text ts) = [] \<longleftrightarrow> ts = []"
    by (rule use_group_text_nonempty[OF good])
  show ?case using le by (cases "ts = []"; simp add: braces_def empty comma_steps_map)
qed (simp_all add: add_le_mono)


definition use_item_tokens where
  "use_item_tokens attrs v t =
     function_prefix_tokens attrs v @ Atom NameTok ''use'' # use_form_tokens t @ [ty_sym '';'']"

definition use_item_text where
  "use_item_text attrs v t = function_prefix_text attrs v @ ''use '' @ use_form_text t @ '';''"

definition use_item_steps where
  "use_item_steps attrs v t = function_prefix_steps attrs v + 3 + use_form_steps t"

lemma read_use_item:
  assumes attrs: "list_all attribute_valid attrs" "list_all is_item_attr attrs"
     and budget: "length attrs \<le> k" "weight (use_form_tokens t) \<le> k"
     and good: "use_valid tab t"
  shows "read_item (Suc k) tab (use_item_tokens attrs v t @ rest) =
       Some (attributed_item attrs (IUse v (use_form_ast t)),rest)"
proof -
  let ?tail = "ty_sym '';'' # rest"
  let ?tokens = "use_form_tokens t @ ?tail"
  let ?head = "Atom NameTok ''use'' # ?tokens"
  have attrs: "read_attrs (Suc k) (use_item_tokens attrs v t @ rest) =
      Some (attrs,visibility_tokens v @ ?head)"
    using read_attrs_before_keyword[OF attrs(1) budget(1), of v "''use''" ?tokens]
    by (simp only: use_item_tokens_def append_assoc append_Cons append_Nil)
  have vis: "read_vis (visibility_tokens v @ ?head) = Some (v, ?head)" by (rule read_visibility; simp)
  have stop: "?tail = [] \<or> ty_starts (ty_sym '';'') ?tail" by (simp add: ty_sym_def)
  have tree: "read_use_tree k tab ?tokens = Some (use_form_ast t, ?tail)"
    by (rule read_use_form[OF good budget(2) stop])
  have semi: "after_token (ty_sym '';'') ?tail = Some rest" by (simp add: after_token_def ty_sym_def)
  show ?thesis by (subst read_item.simps(2); simp add: attrs vis tree semi assms(2) Let_def del: read_item.simps)
qed

lemma print_use_item:
  assumes "use_valid tab t"
  shows "item_text tab (attributed_item attrs (IUse v (use_form_ast t))) = use_item_text attrs v t"
  using print_use_form[OF assms]
  by (cases attrs; simp add: use_item_text_def function_prefix_text_def attributed_item_def)

lemma scan_use_item:
  assumes attrs: "list_all attribute_valid attrs" and good: "use_valid tab t"
  shows "lx_scan (use_item_steps attrs v t + n) (use_item_text attrs v t @ rest) a st =
      lx_scan n rest (rev (use_item_tokens attrs v t) @ a) st"
proof -
  let ?tail = "use_form_text t @ CHR '';'' # rest"
  let ?acc = "rev (function_prefix_tokens attrs v) @ a"
  let ?n = "use_form_steps t + Suc n"
  have u: "\<not> lx_space (CHR ''u'')" by (simp add: lx_space_def)
  have keyword: "printed_identifier ''use''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
  obtain c cs where t: "use_form_text t = c # cs" and c: "\<not> lx_space c"
    using use_form_start[OF good] by blast
  have prefix: "lx_scan (function_prefix_steps attrs v + Suc (Suc ?n))
        (function_prefix_text attrs v @ ''use '' @ ?tail) a st =
      lx_scan (Suc (Suc ?n)) (''use '' @ ?tail) ?acc st"
    using scan_function_prefix[OF attrs u, of v "Suc (Suc ?n)" "''se '' @ ?tail" a st]
    by (simp only: append_Cons append_Nil append_assoc)
  have head: "lx_scan (Suc (Suc ?n)) (''use '' @ ?tail) ?acc st =
       lx_scan ?n ?tail (Atom NameTok ''use'' # ?acc) st"
    using scan_use_word_gap[OF keyword c, of ?n "cs @ CHR '';'' # rest" ?acc st]
    by (simp only: t append_Cons append_Nil append_assoc)
  have semicolon: "CHR '';'' = CHR ''('' \<or> CHR '';'' = CHR '' '' \<or> CHR '';'' = CHR '')'' \<or>
        CHR '';'' = CHR '';'' \<or> CHR '';'' = CHR '','' \<or> CHR '';'' = CHR '':''" by simp
  have body: "lx_scan ?n ?tail (Atom NameTok ''use'' # ?acc) st =
      lx_scan (Suc n) (CHR '';'' # rest) (rev (use_form_tokens t) @ Atom NameTok ''use'' # ?acc) st"
    by (rule scan_use_form[OF good semicolon])
  have end_item: "lx_scan (Suc n) (CHR '';'' # rest) acc st =
    lx_scan n rest (ty_sym '';'' # acc) st" for acc
    by (cases rest; subst lx_scan.simps; simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def
        lx_punctuation_def lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)
  have fuel: "use_item_steps attrs v t + n = function_prefix_steps attrs v + Suc (Suc ?n)"
    by (simp add: use_item_steps_def)
  show ?thesis using trans[OF prefix trans[OF head trans[OF body end_item]]]
    by (simp only: fuel use_item_text_def use_item_tokens_def append_assoc rev_append
       rev.simps append_Cons append_Nil)
qed

lemma use_item_fuel:
  assumes "list_all attribute_valid attrs" "use_valid tab t"
  shows "use_item_steps attrs v t \<le> length (use_item_text attrs v t)"
  using function_prefix_fuel[OF assms(1), of v] use_form_fuel[OF assms(2)]
  unfolding use_item_steps_def use_item_text_def
  by (simp only: length_append; simp; arith)

private lemma read_source_alias:
  assumes "take_use_alias tab ts = Some (i,rest)" and "list_all lexer_identifiers ts"
  obtains s where "alias_symbol tab s i"
proof -
  obtain s where shape: "ts = Atom NameTok s # rest"
    and valid: "use_alias_name s" and known: "symbol tab s = Some i"
    using assms(1) by (induction tab ts rule: take_use_alias.induct;
        auto simp: map_option_eq_Some split: if_splits)
  have printed: "printed_identifier s"
  proof (cases "s = ''_''")
    case True
    then show ?thesis by (simp add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def lx_digit_def)
  next
    case False
    then have decl: "decl_name s" using valid by (simp add: use_alias_name_def)
    show ?thesis using assms(2) decl unfolding shape decl_name_def ty_ident_def
      by (simp only: list_all_simps lexer_identifiers.simps; blast dest: printed_lifetime_prefix)
  qed
  show ?thesis using that printed valid known by (auto simp: alias_symbol_def)
qed

private lemma all_tl:
  "list_all P ts \<Longrightarrow> list_all P (tl ts)"
  by (cases ts) simp_all

private lemma source_has_alias_keyword:
  assumes "list_all (source_token_valid tab) ts" "ty_starts (token_name ''as'') ts"
  shows "symbol tab ''as'' \<noteq> None"
proof -
  obtain t rest where ts: "ts = t # rest" using assms(2) by (cases ts) auto
  have "t = token_name ''as''" using assms(2) unfolding ts
    by (cases t; simp add: token_name_def)
  with assms(1) show ?thesis unfolding ts by (simp add: source_token_valid_def token_name_def)
qed

private lemma names_known_append:
  "printed_token_names_known tab (xs @ ys) \<longleftrightarrow>
      printed_token_names_known tab xs \<and> printed_token_names_known tab ys"
  by (simp add: printed_token_names_known_def list_all_append)

private lemma names_known_name:
  assumes "use_name tab s i"
  shows "printed_token_names_known tab [Atom NameTok s]"
proof -
  have life: "hd s \<noteq> CHR 0x27" and known: "symbol tab s = Some i"
    using assms unfolding use_name_def ty_ident_def by blast+
  then show ?thesis by (simp add: printed_token_names_known_def)
qed

private lemma names_known_join:
  assumes "list_all (printed_token_names_known tab) tss"
  shows "printed_token_names_known tab (join_tokens (ty_sym '','') tss)"
  using assms by (induction tss; simp add: names_known_append printed_token_names_known_def
      ty_sym_def list_all_append; cases tss; simp add: ty_sym_def list_all_append)

private lemma names_known_use_group:
  assumes "list_all (\<lambda>form. printed_token_names_known tab (use_form_tokens form)) ts"
  shows "printed_token_names_known tab (use_form_tokens (UseGroup ts))"
proof -
  have "list_all (printed_token_names_known tab) (map use_form_tokens ts)"
    using assms unfolding list_all_iff by simp
  from names_known_join[OF this] show ?thesis by (simp add: printed_token_names_known_def)
qed

lemma read_known_use_source:
  assumes read: "read_use_tree n tab ts = Some (u,rest)"
    and lexed: "list_all (source_token_valid tab) ts"
  shows "\<exists>form. (use_valid tab form \<and> printed_token_names_known tab (use_form_tokens form)) \<and> use_form_ast form = u"
  using read lexed
proof (induction n arbitrary: ts u rest)
  case 0
  then show ?case by simp
next
  case (Suc n)
  obtain tok tail where ts: "ts = tok # tail"
    using Suc.prems(1) by (cases ts; simp)
  from Suc.prems(2) have tok: "source_token_valid tab tok" and tail: "list_all (source_token_valid tab) tail"
    unfolding ts by simp_all
  show ?case
  proof (cases tok)
    case (Group delim body)
    then have d: "delim = Curly"
      using Suc.prems(1) unfolding ts by (cases delim; simp_all)
    have u: "u = UGroup us"
      if "ty_map_options (whole (read_use_tree n tab)) (ty_csv body) = Some us" for us
      using Suc.prems(1) that unfolding ts Group d by simp_all
    obtain us where parsed: "ty_map_options (whole (read_use_tree n tab)) (ty_csv body) = Some us"
      using Suc.prems(1) unfolding ts Group d by (cases "ty_map_options (whole (read_use_tree n tab)) (ty_csv body)"; simp_all)
    have groups: "list_all (list_all (source_token_valid tab)) (ty_csv body)"
      by (rule ty_csv_keeps_tokens[OF source_valid_curly]; fact tok[unfolded Group d])
    have field: "\<exists>form. (use_valid tab form \<and> printed_token_names_known tab (use_form_tokens form)) \<and> use_form_ast form = v"
      if "list_all (source_token_valid tab) xs" "whole (read_use_tree n tab) xs = Some v" for xs v
    proof -
      have part: "read_use_tree n tab xs = Some (v,[])"
        using that(2) by (auto simp: whole_def split: option.splits prod.splits list.splits)
      show ?thesis by (rule Suc.IH[OF part that(1)])
    qed
    let ?ready = "\<lambda>form. use_valid tab form \<and> printed_token_names_known tab (use_form_tokens form)"
    have images: "\<exists>xs. list_all ?ready xs \<and> map use_form_ast xs = us"
      apply (rule successful_list_reader_images[where input_valid="list_all (source_token_valid tab)"
            and ts="ty_csv body" and read="whole (read_use_tree n tab)"
            and valid="?ready" and ast=use_form_ast])
      subgoal by (fact parsed)
      subgoal by (fact groups)
      subgoal for s v using field[of s v] by blast
      done
    then obtain forms where good: "list_all ?ready forms" and ast: "map use_form_ast forms = us" by blast
    have validity: "use_valid tab (UseGroup forms)" using good
      unfolding use_valid.simps list_all_iff by blast
    have names: "printed_token_names_known tab (use_form_tokens (UseGroup forms))"
      by (rule names_known_use_group; use good in \<open>simp only: list_all_iff; blast\<close>)
    show ?thesis by (intro exI[of _ "UseGroup forms"]; simp only: validity names
        use_form_ast.simps ast u[OF parsed] simp_thms)
  next
    case (Atom k name)
    show ?thesis
    proof (cases k)
      case PunctTok
      show ?thesis
      proof (cases "name = ''*''")
        case True
        have "u = UGlob" using Suc.prems(1) unfolding ts Atom PunctTok True by simp
        then show ?thesis by (intro exI[of _ UseStar]; simp add: printed_token_names_known_def ty_sym_def)
      next
        case False
        obtain root v where root: "symbol tab [] = Some root"
          and more: "read_use_tree n tab tail = Some (v,rest)" and u: "u = UPath root v"
          using Suc.prems(1) False unfolding ts Atom PunctTok
          by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits if_splits)
        obtain form where "use_valid tab form" "use_form_ast form = v"
          and known_form: "printed_token_names_known tab (use_form_tokens form)" using Suc.IH[OF more tail] by blast
        then show ?thesis using root by (intro exI[of _ "UseAbsolute root form"];
            simp add: u printed_token_names_known_def ty_sym_def)
      qed
    next
      case NameTok
      have cond: "ty_ident name"
        using Suc.prems(1) unfolding ts Atom NameTok
        by (subst (asm) read_use_tree.simps(2); simp only: list.case lexeme.case lex_kind.case; split if_split_asm; simp)
      have printed: "printed_identifier name"
        using tok cond unfolding Atom NameTok source_token_valid_def ty_ident_def by (simp only: lexer_identifiers.simps; blast dest: printed_lifetime_prefix)
      have step: "Option.bind (symbol tab name)
        (\<lambda>i. if ty_starts (ty_sym ''::'') tail then
             map_option (apfst (UPath i)) (read_use_tree n tab (tl tail))
          else if ty_starts (token_name ''as'') tail then
             map_option (apfst (URename i)) (take_use_alias tab (tl tail))
          else Some (UName i,tail)) = Some (u,rest)"
        using Suc.prems(1) unfolding ts Atom NameTok
        by (subst (asm) read_use_tree.simps(2);
            simp only: list.case lexeme.case lex_kind.case if_P[OF cond])
      obtain i where known: "symbol tab name = Some i"
        using step unfolding Option.bind_eq_Some_conv by blast
      have use_name: "use_name tab name i" by (simp only: use_name_def printed cond known simp_thms)
      have branch: "(if ty_starts (ty_sym ''::'') tail then
             map_option (apfst (UPath i)) (read_use_tree n tab (tl tail))
          else if ty_starts (token_name ''as'') tail then
             map_option (apfst (URename i)) (take_use_alias tab (tl tail))
          else Some (UName i,tail)) = Some (u,rest)"
        using step by (simp only: known Option.bind.simps)
      have lexed_tail: "list_all (source_token_valid tab) (tl tail)" by (rule all_tl[OF tail])
      show ?thesis
      proof (cases "ty_starts (ty_sym ''::'') tail")
        case True
        obtain v where read: "read_use_tree n tab (tl tail) = Some (v,rest)" and u: "u = UPath i v"
          using branch True by (auto simp: map_option_eq_Some split: prod.splits)
        obtain form where "use_valid tab form" "use_form_ast form = v"
          and known_form: "printed_token_names_known tab (use_form_tokens form)"
          using Suc.IH[OF read lexed_tail] by blast
        have name_known: "printed_token_names_known tab [Atom NameTok name]" by (rule names_known_name[OF use_name])
        show ?thesis using \<open>use_valid tab form\<close> \<open>use_form_ast form = v\<close> known_form use_name name_known
          by (intro exI[of _ "UseAt name i form"]; simp add: u printed_token_names_known_def ty_sym_def)
      next
        case False
        note no_path = False
        show ?thesis
        proof (cases "ty_starts (token_name ''as'') tail")
          case True
          obtain j where read: "take_use_alias tab (tl tail) = Some (j,rest)" and u: "u = URename i j"
            using branch no_path True by (auto simp: map_option_eq_Some split: prod.splits)
          obtain alias_name where "alias_symbol tab alias_name j"
            by (rule read_source_alias[OF read source_tokens_are_lexed[OF lexed_tail]])
          moreover have keyword: "symbol tab ''as'' \<noteq> None" by (rule source_has_alias_keyword[OF tail True])
          moreover have name_known: "printed_token_names_known tab [Atom NameTok name]" by (rule names_known_name[OF use_name])
          moreover have alias_known: "printed_token_names_known tab [Atom NameTok alias_name]"
            using calculation(1) by (auto simp: alias_symbol_def use_alias_name_def decl_name_def ty_ident_def printed_token_names_known_def)
          ultimately show ?thesis using use_name
            by (intro exI[of _ "UseAlias name i alias_name j"]; simp add: u printed_token_names_known_def token_name_def)
        next
          case False
          have "u = UName i"
            using branch[unfolded if_not_P[OF no_path] if_not_P[OF False]]
            by (simp only: option.inject prod.inject; blast)
          then show ?thesis using use_name names_known_name[OF use_name]
            by (intro exI[of _ "UseName name i"]; simp only: use_valid.simps use_form_ast.simps use_form_tokens.simps; blast)
        qed
      qed
    qed (use Suc.prems(1) Atom ts in simp_all)
  qed
qed


lemma read_source_use_item_parts:
  assumes "read_item n tab tokens = Some (attributed_item expected (IUse v tree), rest)"
  obtains fuel head body after where
    "n = Suc fuel"
    "read_attrs n tokens = Some (expected,head)"
    "read_vis head = Some (v,Atom NameTok ''use'' # body)"
    "read_use_tree fuel tab body = Some (tree,after)"
    "after_token (ty_sym '';'') after = Some rest"
    "list_all is_item_attr expected"
proof -
  obtain fuel where n: "n = Suc fuel" using assms by (cases n) auto
  have result: "read_item (Suc fuel) tab tokens = Some (attributed_item expected (IUse v tree),rest)" using assms unfolding n .
  note dispatch = result[unfolded read_item.simps(2)]
  obtain prefix where prefix: "read_attrs (Suc fuel) tokens = Some prefix"
    using dispatch[unfolded Option.bind_eq_Some_conv] by blast
  obtain attrs head where attrs: "read_attrs (Suc fuel) tokens = Some (attrs,head)"
    using prefix by (cases prefix) auto
  note after_attrs = dispatch[simplified attrs Option.bind.simps prod.case]
  obtain visible where visible: "read_vis head = Some visible"
    using after_attrs[unfolded Option.bind_eq_Some_conv] by blast
  obtain vis suffix where vis: "read_vis head = Some (vis,suffix)"
    using visible by (cases visible) auto
  note after_vis = after_attrs[simplified vis Option.bind.simps prod.case]
  obtain tag body where tag: "suffix = Atom NameTok tag # body"
    using after_vis by (cases suffix; auto split: lexeme.splits lex_kind.splits)
  note raw = after_vis[simplified tag list.case lexeme.case lex_kind.case Let_def]
  obtain after where original: "attrs = expected" "tag = ''use''" "vis = v"
    "read_use_tree fuel tab body = Some (tree, after)"
    "after_token (ty_sym '';'') after = Some rest"
    "list_all is_item_attr expected"
    using raw by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some attributed_item_def
        split: if_splits prod.splits option.splits list.splits lexeme.splits delim.splits;
        metis lexeme_list_front delim.exhaust)
  show ?thesis by (rule that[OF n]; use attrs vis tag original n in simp_all)
qed

lemma read_source_use_item_source:
  assumes read: "read_item n tab tokens = Some (attributed_item expected (IUse v tree),rest)"
    and valid: "list_all (source_token_valid tab) tokens"
  obtains form where "use_valid tab form" "use_form_ast form = tree"
    "printed_token_names_known tab (use_form_tokens form)"
    "source_token_valid tab (Atom NameTok ''use'')" "list_all (source_token_valid tab) rest"
    "printed_token_names_known tab (visibility_tokens v)"
    "list_all attribute_valid expected"
    "printed_token_names_known tab (outer_attribute_tokens expected)" "list_all is_item_attr expected"
proof -
  obtain fuel head body after where n: "n = Suc fuel" and attrs: "read_attrs n tokens = Some (expected,head)"
    and vis: "read_vis head = Some (v,Atom NameTok ''use'' # body)" and read: "read_use_tree fuel tab body = Some (tree,after)"
    and semi: "after_token (ty_sym '';'') after = Some rest" and allow: "list_all is_item_attr expected"
    by (rule read_source_use_item_parts[OF read])
  obtain prefix where prefix: "tokens = prefix @ head" using read_attrs_is_prefix[OF attrs] by blast
  obtain vis_prefix where vis_prefix: "head = vis_prefix @ Atom NameTok ''use'' # body"
    using read_visibility_tokens[OF vis] by blast
  have keyword: "source_token_valid tab (Atom NameTok ''use'')" and body: "list_all (source_token_valid tab) body"
    using valid unfolding prefix vis_prefix by (simp_all add: list_all_append)
  obtain form where form: "use_valid tab form" "printed_token_names_known tab (use_form_tokens form)" "use_form_ast form = tree"
    using read_known_use_source[OF read body] by blast
  obtain used where took: "body = used @ after" using read_use_tree_is_prefix[OF read] by blast
  have after: "list_all (source_token_valid tab) after" using body unfolding took by (simp add: list_all_append)
  have rest_valid: "list_all (source_token_valid tab) rest"
    using after semi by (cases after; auto simp: after_token_def split: if_splits)
  have head_valid: "list_all (source_token_valid tab) head" using valid unfolding prefix by (simp add: list_all_append)
  have visibility: "printed_token_names_known tab (visibility_tokens v)"
    by (rule read_visibility_names_known[OF vis head_valid])
  have attributes: "list_all attribute_valid expected" using read_source_attrs_valid[OF valid attrs] .
  have outer: "printed_token_names_known tab (outer_attribute_tokens expected)"
    by (rule read_source_outer_attribute_names[OF valid attrs])
  show ?thesis by (rule that[OF form(1,3,2) keyword rest_valid visibility attributes outer allow])
qed

end

end
