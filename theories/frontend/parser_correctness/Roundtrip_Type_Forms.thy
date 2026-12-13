theory Roundtrip_Type_Forms
  imports Roundtrip_Scalar_Types Roundtrip_Symbols Roundtrip_Delimited_Lists Roundtrip_Source_Tokens
begin

context begin

fun path_end where
  "path_end (Atom PunctTok sep # Atom NameTok next # rest) = (sep \<noteq> ''::'')"
| "path_end _ = True"

fun written_path_tokens where
  "written_path_tokens [] = []"
| "written_path_tokens (entry # entries) =
    Atom NameTok (fst entry) # (if entries = [] then [] else ty_sym ''::'' # written_path_tokens entries)"

definition written_path_names where
  "written_path_names tab = list_all (\<lambda>(s,i). ty_ident s \<and> symbol tab s = Some i)"

private lemma read_final_path_segment:
  assumes lookup: "symbol tab s = Some i" and name: "ty_ident s" and boundary: "path_end rest"
  shows "path_segments tab (Atom NameTok s # rest) = Some ([i],rest)"
proof (cases rest)
  case Nil
  then show ?thesis using lookup name by simp
next
  case (Cons a more)
  show ?thesis
  proof (cases a)
    case (Group delim body)
    then show ?thesis using Cons lookup name by simp
  next
    case (Atom kind word)
    show ?thesis
    proof (cases more)
      case Nil
      then show ?thesis using Cons Atom lookup name by (cases kind; simp)
    next
      case (Cons b tail)
      note shape = \<open>rest = a # more\<close> Atom Cons
      show ?thesis
      proof (cases b)
        case (Group delim body)
        then show ?thesis using shape lookup name by (cases kind; simp)
      next
        case (Atom k n)
        then show ?thesis using shape lookup name boundary
          by (cases kind; cases k; simp_all)
      qed
    qed
  qed
qed

lemma read_written_path_segments:
  assumes valid: "written_path_names tab ns" and nonempty: "ns \<noteq> []" and ends: "path_end rest"
  shows "path_segments tab (written_path_tokens ns @ rest) = Some (map snd ns, rest)"
  using valid nonempty
proof (induction ns)
  case Nil
  then show ?case by simp
next
  case (Cons entry ns)
  obtain s i where pair: "entry = (s,i)" by (cases entry) auto
  have lookup: "symbol tab s = Some i" and name: "ty_ident s" and remaining: "written_path_names tab ns"
    using Cons.prems unfolding pair written_path_names_def by simp_all
  show ?case
  proof (cases ns)
    case Nil
    show ?thesis using read_final_path_segment[OF lookup name ends]
      by (simp only: pair Nil written_path_tokens.simps if_True refl list.map append_Cons append_Nil snd_conv fst_conv)
  next
    case (Cons first tail)
    let ?tokens = "written_path_tokens ns @ rest"
    have more: "path_segments tab ?tokens = Some (map snd ns, rest)"
      by (rule Cons.IH[OF remaining]; simp add: Cons)
    obtain x xs where tokens: "?tokens = Atom NameTok x # xs" unfolding Cons by auto
    have take: "path_segments tab (Atom NameTok s # ty_sym ''::'' # ?tokens) = Some (i # map snd ns, rest)"
      unfolding tokens using lookup name more[unfolded tokens] by (simp add: ty_sym_def)
    show ?thesis using take unfolding pair
      by (simp add: Cons)
  qed
qed

lemma read_relative_written_path:
  assumes "written_path_names tab ns" "ns \<noteq> []" "path_end rest"
  shows "read_path tab (written_path_tokens ns @ rest) = Some (map snd ns, rest)"
proof -
  obtain s ss where ns: "ns = s # ss" using assms by (cases ns) auto
  from read_written_path_segments[OF assms] show ?thesis unfolding ns
    by (simp only: written_path_tokens.simps append_Cons read_path.simps)
qed

lemma read_absolute_written_path:
  assumes "written_path_names tab ns" "ns \<noteq> []" "path_end rest" "symbol tab [] = Some root"
  shows "read_path tab (ty_sym ''::'' # written_path_tokens ns @ rest) =
      Some (root # map snd ns, rest)"
  using read_written_path_segments[OF assms(1-3)] assms(4) by (simp add: ty_sym_def)

lemma print_relative_written_path:
  assumes "written_path_names tab ns"
  shows "path_text tab (map snd ns) = text_join ''::'' (map fst ns)"
proof -
  have names: "map (name_text tab \<circ> snd) ns = map fst ns" using assms
    unfolding written_path_names_def
    by (intro map_cong[OF refl]; auto simp: list_all_iff comp_def printed_name split: prod.splits)
  show ?thesis by (simp only: path_text_def map_map names)
qed

lemma print_absolute_written_path:
  assumes "written_path_names tab ns" "ns \<noteq> []" "symbol tab [] = Some root"
  shows "path_text tab (root # map snd ns) = ''::'' @ text_join ''::'' (map fst ns)"
  using print_relative_written_path[OF assms(1)] assms(2)
  by (simp add: path_text_def printed_name[OF assms(3)])

fun relative_path_steps where
  "relative_path_steps [] = 0"
| "relative_path_steps (e # es) = (if es = [] then 1 else 2 + relative_path_steps es)"

private lemma scan_double_colon:
  "lx_scan (Suc n) (''::'' @ rest) a st = lx_scan n rest (ty_sym ''::'' # a) st"
  by (cases rest; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_name_start_def lx_digit_def
        lx_punctuation_def lx_delim_def spelling_view_def Let_def ty_sym_def del: lx_scan.simps)

lemma scan_relative_path_before_postfix:
  assumes names: "list_all (\<lambda>x. printed_identifier (fst x)) es"
    and boundary: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''['' \<or> c = CHR ''.''"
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
    show ?thesis using scan_identifier_before_postfix[OF name boundary, of n rest a st]
      by (simp only: True refl if_True relative_path_steps.simps list.map text_join.simps
        written_path_tokens.simps rev.simps append_Cons append_Nil fuel)
  next
    case False
    let ?tail = "text_join ''::'' (map fst es) @ c # rest"
    let ?k = "relative_path_steps es + n"
    let ?acc = "Atom NameTok (fst entry) # a"
    have delim: "CHR '':'' = CHR ''('' \<or> CHR '':'' = CHR '' '' \<or> CHR '':'' = CHR '')'' \<or>
        CHR '':'' = CHR '';'' \<or> CHR '':'' = CHR '','' \<or> CHR '':'' = CHR '':'' \<or> CHR '':'' = CHR '']''" by simp
    have head: "lx_scan (Suc (Suc ?k)) (fst entry @ ''::'' @ ?tail) a st =
      lx_scan (Suc ?k) (''::'' @ ?tail) ?acc st"
      using scan_printed_identifier_at_separator[OF name delim, of "Suc ?k" "CHR '':'' # ?tail" a st]
      by (simp only: append_Cons append_Nil append_assoc)
    have scanned: "lx_scan (Suc (Suc ?k)) (fst entry @ ''::'' @ ?tail) a st =
      lx_scan n (c # rest) (rev (written_path_tokens es) @ ty_sym ''::'' # ?acc) st"
      by (rule trans[OF head trans[OF scan_double_colon Cons.IH[OF more]]])
    show ?thesis using scanned
      by (simp add: False add.assoc del: lx_scan.simps)
  qed
qed

lemma scan_absolute_path_before_postfix:
  assumes names: "list_all (\<lambda>x. printed_identifier (fst x)) es"
    and boundary: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''['' \<or> c = CHR ''.''"
  shows "lx_scan (Suc (relative_path_steps es + n)) (''::'' @ text_join ''::'' (map fst es) @ c # rest) a st =
      lx_scan n (c # rest) (rev (ty_sym ''::'' # written_path_tokens es) @ a) st"
  using scan_relative_path_before_postfix[OF names boundary, of n rest "ty_sym ''::'' # a" st]
  by (simp only: scan_double_colon[unfolded append_Cons append_Nil] rev.simps append_assoc append_Cons append_Nil)

lemma scan_relative_path:
  assumes names: "list_all (\<lambda>x. printed_identifier (fst x)) es"
    and boundary: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']''"
  shows "lx_scan (relative_path_steps es + n) (text_join ''::'' (map fst es) @ c # rest) a st =
        lx_scan n (c # rest) (rev (written_path_tokens es) @ a) st"
  using scan_relative_path_before_postfix[OF names] boundary by blast

lemma scan_absolute_path:
  assumes names: "list_all (\<lambda>x. printed_identifier (fst x)) es"
    and boundary: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']''"
  shows "lx_scan (Suc (relative_path_steps es + n)) (''::'' @ text_join ''::'' (map fst es) @ c # rest) a st =
      lx_scan n (c # rest) (rev (ty_sym ''::'' # written_path_tokens es) @ a) st"
  using scan_absolute_path_before_postfix[OF names] boundary by blast

lemma relative_path_fuel:
  assumes "list_all (\<lambda>x. printed_identifier (fst x)) es"
  shows "relative_path_steps es \<le> length (text_join ''::'' (map fst es))"
  using assms
proof (induction es)
  case Nil
  show ?case by simp
next
  case (Cons e es)
  have id: "printed_identifier (fst e)" and more: "list_all (\<lambda>x. printed_identifier (fst x)) es"
    using Cons.prems by simp_all
  have "1 \<le> length (fst e)" using id by (cases "fst e"; auto simp: printed_identifier_def simple_identifier_def)
  then show ?case using Cons.IH[OF more] by (cases es; simp; arith)
qed

private lemma type_path_head:
  assumes "ty_ident name"
  shows "name \<noteq> ''_''" "name \<noteq> ''dyn''"
proof -
  have "\<not> ty_ident ''_''" "\<not> ty_ident ''dyn''" by eval+
  then show "name \<noteq> ''_''" "name \<noteq> ''dyn''" using assms by blast+
qed

lemma read_relative_plain_type:
  assumes known: "written_path_names tab ns" and nonempty: "ns \<noteq> []"
    and boundary: "path_end rest" "ty_open_angles rest = None"
  shows "read_type (Suc n) tab (written_path_tokens ns @ rest) =
      Some (path_type tab (map snd ns) [],rest)"
proof -
  obtain s i more where ns: "ns = (s,i) # more" using nonempty by (cases ns; auto)
  have head: "ty_ident s" using known unfolding ns written_path_names_def by simp
  have path: "read_path tab (written_path_tokens ns @ rest) = Some (map snd ns, rest)"
    by (rule read_relative_written_path[OF known nonempty boundary(1)])
  have prefix: "written_path_tokens ns @ rest =
      Atom NameTok s # (if more = [] then [] else ty_sym ''::'' # written_path_tokens more) @ rest"
    unfolding ns by (simp only: written_path_tokens.simps fst_conv append_Cons)
  have read: "read_path tab (Atom NameTok s #
      (if more = [] then [] else ty_sym ''::'' # written_path_tokens more) @ rest) = Some (map snd ns, rest)"
    using path unfolding prefix .
  from boundary(2) show ?thesis unfolding prefix
    by (subst read_type.simps(2); simp only: list.case lexeme.case lex_kind.case
        if_not_P[OF type_path_head(1)[OF head]] if_not_P[OF type_path_head(2)[OF head]]
        read Option.bind.simps prod.case option.case)
qed

lemma read_absolute_plain_type:
  assumes known: "written_path_names tab ns" and nonempty: "ns \<noteq> []"
    and root: "symbol tab [] = Some i" and boundary: "path_end rest" "ty_open_angles rest = None"
  shows "read_type (Suc n) tab (ty_sym ''::'' # written_path_tokens ns @ rest) =
      Some (path_type tab (i # map snd ns) [],rest)"
proof -
  have path: "read_path tab (ty_sym ''::'' # written_path_tokens ns @ rest) = Some (i # map snd ns, rest)"
    by (rule read_absolute_written_path[OF known nonempty boundary(1) root])
  have flags: "''::'' \<noteq> ''&''" "''::'' \<noteq> ''&&''" "''::'' \<noteq> ''!''" by eval+
  show ?thesis
    apply (subst read_type.simps(2))
    using path[unfolded ty_sym_def] boundary(2)
    by (simp only: ty_sym_def list.case lexeme.case lex_kind.case Option.bind.simps prod.case option.case if_True if_False flags simp_thms)
qed

datatype plain_type_path = PlainRelative "(string \<times> sym_id) list"
  | PlainAbsolute sym_id "(string \<times> sym_id) list"

fun plain_type_ids where
  "plain_type_ids (PlainRelative ns) = map snd ns"
| "plain_type_ids (PlainAbsolute root ns) = root # map snd ns"

fun plain_type_tokens where
  "plain_type_tokens (PlainRelative ns) = written_path_tokens ns"
| "plain_type_tokens (PlainAbsolute root ns) = ty_sym ''::'' # written_path_tokens ns"

fun plain_type_text where
  "plain_type_text (PlainRelative ns) = text_join ''::'' (map fst ns)"
| "plain_type_text (PlainAbsolute root ns) = ''::'' @ text_join ''::'' (map fst ns)"

fun plain_type_steps where
  "plain_type_steps (PlainRelative ns) = relative_path_steps ns"
| "plain_type_steps (PlainAbsolute root ns) = Suc (relative_path_steps ns)"

definition plain_named_type where
  "plain_named_type p = TyAdt (source_path (plain_type_ids p)) []"

fun plain_path_valid where
  "plain_path_valid tab (PlainRelative ns) =
      (ns \<noteq> [] \<and> written_path_names tab ns \<and> list_all (\<lambda>n. printed_identifier (fst n)) ns)"
| "plain_path_valid tab (PlainAbsolute root ns) =
      (ns \<noteq> [] \<and> written_path_names tab ns \<and> list_all (\<lambda>n. printed_identifier (fst n)) ns
        \<and> symbol tab [] = Some root)"

definition plain_type_valid where
  "plain_type_valid tab p = (plain_path_valid tab p \<and>
     path_type tab (plain_type_ids p) [] = plain_named_type p)"

lemma read_plain_named_type:
  assumes good: "plain_type_valid tab p" and stop: "path_end rest" "ty_open_angles rest = None"
  shows "read_type (Suc n) tab (plain_type_tokens p @ rest) = Some (plain_named_type p,rest)"
proof -
  have ready: "plain_path_valid tab p" and ast: "path_type tab (plain_type_ids p) [] = plain_named_type p"
    using good unfolding plain_type_valid_def by auto
  show ?thesis
  proof (cases p)
    case (PlainRelative ns)
    have names: "written_path_names tab ns" "ns \<noteq> []" using ready unfolding PlainRelative by simp_all
    show ?thesis using read_relative_plain_type[OF names stop, of n] ast
      unfolding PlainRelative by (simp only: plain_type_tokens.simps plain_type_ids.simps)
  next
    case (PlainAbsolute root ns)
    have names: "written_path_names tab ns" "ns \<noteq> []" "symbol tab [] = Some root"
      using ready unfolding PlainAbsolute by simp_all
    show ?thesis using read_absolute_plain_type[OF names stop, of n] ast
      unfolding PlainAbsolute by (simp only: plain_type_tokens.simps plain_type_ids.simps append_Cons)
  qed
qed

lemma print_plain_named_type:
  assumes "plain_type_valid tab p"
  shows "type_text tab (plain_named_type p) = plain_type_text p"
proof -
  have valid: "plain_path_valid tab p" using assms unfolding plain_type_valid_def by blast
  show ?thesis unfolding plain_named_type_def
    using valid by (cases p; simp add: print_relative_written_path print_absolute_written_path angles_def)
qed

lemma scan_plain_named_type:
  assumes good: "plain_type_valid tab p"
    and stop: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']''"
  shows "lx_scan (plain_type_steps p + n) (plain_type_text p @ c # rest) a st =
      lx_scan n (c # rest) (rev (plain_type_tokens p) @ a) st"
proof (cases p)
  case (PlainRelative ns)
  have names: "list_all (\<lambda>n. printed_identifier (fst n)) ns" using good unfolding PlainRelative plain_type_valid_def by simp
  show ?thesis using scan_relative_path[OF names stop, of n rest a st]
    unfolding PlainRelative by (simp only: plain_type_text.simps plain_type_steps.simps plain_type_tokens.simps)
next
  case (PlainAbsolute root ns)
  have names: "list_all (\<lambda>n. printed_identifier (fst n)) ns" using good unfolding PlainAbsolute plain_type_valid_def by simp
  show ?thesis using scan_absolute_path[OF names stop, of n rest a st]
    unfolding PlainAbsolute by (simp only: plain_type_text.simps plain_type_steps.simps plain_type_tokens.simps
        append_assoc add_Suc)
qed

lemma plain_type_fuel:
  assumes "plain_type_valid tab p"
  shows "plain_type_steps p \<le> length (plain_type_text p)"
proof (cases p)
  case (PlainRelative ns)
  have names: "list_all (\<lambda>n. printed_identifier (fst n)) ns"
    using assms unfolding PlainRelative plain_type_valid_def by simp
  show ?thesis using relative_path_fuel[OF names] unfolding PlainRelative by simp
next
  case (PlainAbsolute root ns)
  have names: "list_all (\<lambda>n. printed_identifier (fst n)) ns"
    using assms unfolding PlainAbsolute plain_type_valid_def by simp
  show ?thesis using relative_path_fuel[OF names] unfolding PlainAbsolute by (simp; arith)
qed


lemma plain_type_start:
  assumes "plain_type_valid tab p"
  shows "\<exists>c cs. plain_type_text p = c # cs \<and> \<not> lx_space c"
proof (cases p)
  case (PlainRelative ns)
  obtain s i tail where shape: "ns = (s,i) # tail"
    using assms unfolding PlainRelative plain_type_valid_def by (cases ns; auto)
  have id: "printed_identifier s" using assms unfolding PlainRelative shape plain_type_valid_def by simp
  obtain c cs where word: "s = c # cs" and start: "\<not> lx_space c"
    using id by (cases s; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)
  show ?thesis unfolding PlainRelative shape
    using start by (cases tail; simp add: word)
next
  case (PlainAbsolute root ns)
  show ?thesis unfolding PlainAbsolute by (simp add: lx_space_def)
qed

datatype printed_type_form = ScalarTypeForm ty | PathTypeForm plain_type_path

fun printed_type_form_valid where
  "printed_type_form_valid tab (ScalarTypeForm t) = (scalar_type t \<and> scalar_type_names tab t)"
| "printed_type_form_valid tab (PathTypeForm t) = plain_type_valid tab t"

fun printed_type_form_ast where
  "printed_type_form_ast (ScalarTypeForm t) = t"
| "printed_type_form_ast (PathTypeForm t) = plain_named_type t"

fun printed_type_form_tokens where
  "printed_type_form_tokens (ScalarTypeForm t) = [scalar_type_token t]"
| "printed_type_form_tokens (PathTypeForm t) = plain_type_tokens t"

fun printed_type_form_text where
  "printed_type_form_text (ScalarTypeForm t) = type_text initial_symtab t"
| "printed_type_form_text (PathTypeForm t) = plain_type_text t"

fun printed_type_form_steps where
  "printed_type_form_steps (ScalarTypeForm t) = scalar_type_scan_steps t"
| "printed_type_form_steps (PathTypeForm t) = plain_type_steps t"

lemma read_type_form_before_delimiter:
  assumes valid: "printed_type_form_valid tab t" and delimiter: "sep = '';'' \<or> sep = ''=''"
  shows "read_type (Suc k) tab (printed_type_form_tokens t @ ty_sym sep # rest) =
    Some (printed_type_form_ast t,ty_sym sep # rest)"
proof (cases t)
  case (ScalarTypeForm ty)
  have scalar: "scalar_type ty" "scalar_type_names tab ty" using valid unfolding ScalarTypeForm by simp_all
  show ?thesis unfolding ScalarTypeForm printed_type_form_tokens.simps printed_type_form_ast.simps append_Cons append_Nil
    by (rule read_scalar_type_before_delimiter[OF scalar]; use delimiter in blast)
next
  case (PathTypeForm path)
  have good: "plain_type_valid tab path" using valid unfolding PathTypeForm by simp
  have not_path: "sep \<noteq> ''::''" using delimiter by auto
  have stop: "path_end (ty_sym sep # rest)"
  proof (cases rest)
    case Nil
    then show ?thesis by (simp add: ty_sym_def)
  next
    case (Cons t ts)
    show ?thesis
    proof (cases t)
      case (Atom kind spelling)
      then show ?thesis unfolding Cons using not_path by (cases kind; simp add: ty_sym_def)
    next
      case (Group d child)
      then show ?thesis unfolding Cons by (simp add: ty_sym_def)
    qed
  qed
  have no_angles: "ty_open_angles (ty_sym sep # rest) = None" using delimiter by (auto simp: ty_sym_def)
  show ?thesis unfolding PathTypeForm printed_type_form_tokens.simps printed_type_form_ast.simps
    by (rule read_plain_named_type[OF good stop no_angles])
qed

lemma type_form_starts:
  assumes "printed_type_form_valid tab t"
  shows "\<exists>c cs. printed_type_form_text t = c # cs \<and> \<not> lx_space c"
proof (cases t)
  case (ScalarTypeForm ty)
  have "scalar_type ty" using assms unfolding ScalarTypeForm by simp
  from scalar_type_start[OF this, of initial_symtab] show ?thesis unfolding ScalarTypeForm printed_type_form_text.simps .
next
  case (PathTypeForm path)
  have "plain_type_valid tab path" using assms unfolding PathTypeForm by simp
  from plain_type_start[OF this] show ?thesis unfolding PathTypeForm printed_type_form_text.simps .
qed

lemma scan_type_form_delimited:
  assumes "printed_type_form_valid tab t"
    and sep: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '','' \<or> c = CHR '';'' \<or> c = CHR '']''"
  shows "lx_scan (printed_type_form_steps t + n) (printed_type_form_text t @ c # rest) a st =
     lx_scan n (c # rest) (rev (printed_type_form_tokens t) @ a) st"
proof (cases t)
  case (ScalarTypeForm ty)
  have scalar: "scalar_type ty" using assms unfolding ScalarTypeForm by simp
  have boundary: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '','' \<or> c = CHR '';'' \<or>
      c = CHR '']'' \<or> c = CHR ''|''" using sep by blast
  show ?thesis using lex_scalar_type_delimited[OF scalar boundary, of n initial_symtab rest a st]
    unfolding ScalarTypeForm by (simp only: printed_type_form_steps.simps printed_type_form_text.simps
        printed_type_form_tokens.simps rev.simps append_Cons append_Nil)
next
  case (PathTypeForm path)
  have good: "plain_type_valid tab path" using assms unfolding PathTypeForm by simp
  have words: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or>
       c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']''" using sep by blast
  show ?thesis unfolding PathTypeForm printed_type_form_steps.simps printed_type_form_text.simps printed_type_form_tokens.simps
    by (rule scan_plain_named_type[OF good words])
qed

lemma scan_type_form_before_semicolon:
  assumes "printed_type_form_valid tab t"
  shows "lx_scan (printed_type_form_steps t + n) (printed_type_form_text t @ CHR '';'' # rest) a st =
     lx_scan n (CHR '';'' # rest) (rev (printed_type_form_tokens t) @ a) st"
  by (rule scan_type_form_delimited[OF assms]; simp)

lemma print_type_form:
  "printed_type_form_valid tab t \<Longrightarrow>
      type_text tab (printed_type_form_ast t) = printed_type_form_text t"
  by (cases t; simp add: scalar_type_text_independent print_plain_named_type)

lemma type_form_fuel:
  "printed_type_form_valid tab t \<Longrightarrow>
   printed_type_form_steps t \<le> length (printed_type_form_text t)"
  by (cases t; simp add: scalar_type_fuel plain_type_fuel)

lemma read_type_form_terminal:
  assumes "printed_type_form_valid tab t"
  shows "read_type (Suc k) tab (printed_type_form_tokens t) = Some (printed_type_form_ast t,[])"
proof (cases t)
  case (ScalarTypeForm ty)
  have valid: "scalar_type ty" "scalar_type_names tab ty" using assms unfolding ScalarTypeForm by simp_all
  show ?thesis unfolding ScalarTypeForm printed_type_form_tokens.simps printed_type_form_ast.simps
    by (rule read_scalar_type_terminal[OF valid])
next
  case (PathTypeForm path)
  have valid: "plain_type_valid tab path" using assms unfolding PathTypeForm by simp
  have stop: "path_end []" "ty_open_angles [] = None" by simp_all
  have "read_type (Suc k) tab (plain_type_tokens path @ []) = Some (plain_named_type path,[])"
    by (rule read_plain_named_type[OF valid stop])
  then show ?thesis unfolding PathTypeForm by simp
qed

lemma read_type_form_before_body:
  assumes "printed_type_form_valid tab t"
  shows "read_type (Suc k) tab (printed_type_form_tokens t @ Group Curly body # rest) =
    Some (printed_type_form_ast t, Group Curly body # rest)"
proof (cases t)
  case (ScalarTypeForm ty)
  have valid: "scalar_type ty" "scalar_type_names tab ty" using assms unfolding ScalarTypeForm by simp_all
  show ?thesis unfolding ScalarTypeForm printed_type_form_tokens.simps printed_type_form_ast.simps append_Cons append_Nil
    by (rule read_scalar_type[OF valid])
next
  case (PathTypeForm path)
  have valid: "plain_type_valid tab path" using assms unfolding PathTypeForm by simp
  have stop: "path_end (Group Curly body # rest)" "ty_open_angles (Group Curly body # rest) = None" by simp_all
  show ?thesis unfolding PathTypeForm printed_type_form_tokens.simps printed_type_form_ast.simps
    by (rule read_plain_named_type[OF valid stop])
qed

lemma type_form_tokens_nonempty:
  assumes "printed_type_form_valid tab t"
  shows "printed_type_form_tokens t \<noteq> []"
proof (cases t)
  case (ScalarTypeForm t)
  then show ?thesis by simp
next
  case (PathTypeForm p)
  have path: "plain_path_valid tab p" using assms unfolding PathTypeForm by (simp add: plain_type_valid_def)
  show ?thesis
  proof (cases p)
    case (PlainRelative ns)
    have "ns \<noteq> []" using path unfolding PlainRelative by simp
    then show ?thesis unfolding PathTypeForm PlainRelative by (cases ns; simp)
  next
    case (PlainAbsolute root ns)
    then show ?thesis unfolding PathTypeForm by simp
  qed
qed

lemma flat_type_form:
  assumes valid: "printed_type_form_valid tab t" and sep: "sep \<noteq> ''!''" "sep \<noteq> ''::''"
  shows "flat_chunk (ty_sym sep) (printed_type_form_tokens t)"
proof (cases t)
  case (ScalarTypeForm t)
  have "scalar_type t" using valid unfolding ScalarTypeForm by simp
  then show ?thesis unfolding ScalarTypeForm printed_type_form_tokens.simps
    using sep(1) by (cases t; simp add: flat_chunk_def ty_sym_def)
next
  case (PathTypeForm p)
  have flat: "flat_chunk (ty_sym sep) (written_path_tokens names)" for names
    using sep(2) by (induction names; simp add: flat_chunk_def ty_sym_def)
  show ?thesis
  proof (cases p)
    case (PlainRelative ns)
    show ?thesis unfolding PathTypeForm PlainRelative printed_type_form_tokens.simps plain_type_tokens.simps by (rule flat)
  next
    case (PlainAbsolute root ns)
    have ne: "''::'' \<noteq> sep" using sep(2) by blast
    show ?thesis unfolding PathTypeForm PlainAbsolute printed_type_form_tokens.simps plain_type_tokens.simps
      using flat[of ns] ne by (simp add: flat_chunk_def ty_sym_def)
  qed
qed

private lemma last_path_segment_result:
  assumes "path_end tail"
  shows "path_segments tab (Atom NameTok name # tail) =
     map_option (\<lambda>i. ([i],tail)) (if ty_ident name then symbol tab name else None)"
proof (cases tail)
  case Nil
  then show ?thesis by simp
next
  case (Cons t more)
  show ?thesis
  proof (cases t)
    case (Group d ts)
    then show ?thesis using Cons by simp
  next
    case (Atom k s)
    show ?thesis
    proof (cases more)
      case Nil
      then show ?thesis using Cons Atom by (cases k; simp_all)
    next
      case (Cons t' after)
      show ?thesis
      proof (cases t')
        case (Group d ts)
        then show ?thesis using \<open>tail = t # more\<close> Atom Cons by (cases k; simp_all)
      next
        case (Atom kind s')
        then show ?thesis using assms \<open>tail = t # more\<close> \<open>t = Atom k s\<close> Cons
          by (cases k; cases kind; simp_all)
      qed
    qed
  qed
qed

private lemma path_spelling_from_source:
  assumes "ty_ident s" "source_token_valid tab (Atom NameTok s)"
  shows "printed_identifier s"
  using assms unfolding ty_ident_def source_token_valid_def
  by (simp only: lexer_identifiers.simps; blast dest: printed_lifetime_prefix)

lemma path_segments_image:
  assumes read: "path_segments tab tokens = Some (ids,rest)"
    and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>names. names \<noteq> [] \<and> written_path_names tab names
       \<and> list_all (\<lambda>n. printed_identifier (fst n)) names
       \<and> map snd names = ids \<and> tokens = written_path_tokens names @ rest"
  using read source
proof (induction tokens arbitrary: ids rest rule: length_induct)
  case (1 tokens)
  obtain s tail where tokens: "tokens = Atom NameTok s # tail"
  proof (cases tokens)
    case Nil
    then show ?thesis using "1.prems"(1) by simp
  next
    case (Cons t tail)
    show ?thesis
    proof (cases t)
      case (Group d ts)
      then show ?thesis using "1.prems"(1) Cons by simp
    next
      case (Atom kind name)
      show ?thesis using "1.prems"(1) Cons Atom
        by (cases kind; simp add: that)
    qed
  qed
  have name_source: "source_token_valid tab (Atom NameTok s)" and tail_source: "list_all (source_token_valid tab) tail"
    using "1.prems"(2) unfolding tokens by simp_all
  show ?case
  proof (cases "path_end tail")
    case True
    obtain i where name: "ty_ident s" and lookup: "symbol tab s = Some i"
      and result: "ids = [i]" "rest = tail"
      using "1.prems"(1) unfolding tokens last_path_segment_result[OF True]
      by (auto simp: map_option_eq_Some split: if_splits)
    show ?thesis using name lookup result path_spelling_from_source[OF name name_source]
      unfolding tokens by (intro exI[of _ "[(s,i)]"]; simp add: written_path_names_def)
  next
    case False
    obtain s' after where tail: "tail = ty_sym ''::'' # Atom NameTok s' # after"
    proof (cases tail)
      case Nil
      with False show ?thesis by simp
    next
      case (Cons first more)
      show ?thesis
      proof (cases more)
        case Nil
        then show ?thesis using False Cons by simp
      next
        case (Cons second after)
        have shape: "tail = first # second # after"
          using \<open>tail = first # more\<close> Cons by simp
        have block: "\<not> path_end (first # second # after)" using False unfolding shape .
        have "\<exists>name. first = ty_sym ''::'' \<and> second = Atom NameTok name"
        proof (cases first)
          case (Group d ts)
          then show ?thesis using block by simp
        next
          case (Atom kind word)
          show ?thesis
          proof (cases second)
            case (Group d ts)
            then show ?thesis using block \<open>first = Atom kind word\<close> by (cases kind; simp)
          next
            case (Atom k s')
            from block show ?thesis unfolding \<open>first = Atom kind word\<close> Atom
              by (cases kind; cases k; simp add: ty_sym_def)
          qed
        qed
        then show ?thesis using shape that by blast
      qed
    qed
    obtain i more where name: "ty_ident s" and lookup: "symbol tab s = Some i"
      and subpath: "path_segments tab (Atom NameTok s' # after) = Some (more,rest)"
      and ids: "ids = i # more"
      using "1.prems"(1) unfolding tokens tail ty_sym_def
      by (auto simp: Option.bind_eq_Some_conv split: prod.splits if_splits)
    have length: "length (Atom NameTok s' # after) < length tokens" by (simp add: tokens tail)
    have source: "list_all (source_token_valid tab) (Atom NameTok s' # after)"
      using tail_source unfolding tail by simp
    obtain names where names: "names \<noteq> []" "written_path_names tab names"
        "list_all (\<lambda>n. printed_identifier (fst n)) names"
        "map snd names = more" "Atom NameTok s' # after = written_path_tokens names @ rest"
      using "1.IH"[rule_format, OF length subpath source] by blast
    show ?thesis using names name lookup path_spelling_from_source[OF name name_source]
      unfolding tokens tail ids
      by (intro exI[of _ "(s,i) # names"]; simp only: written_path_tokens.simps written_path_names_def
            list.map list_all_simps list.distinct prod.case snd_conv fst_conv if_not_P[OF names(1)]
            append_Cons names(5) if_False simp_thms)
  qed
qed

lemma read_path_image:
  assumes read: "read_path tab tokens = Some (ids,rest)"
    and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>p. plain_path_valid tab p \<and> plain_type_ids p = ids \<and> tokens = plain_type_tokens p @ rest"
proof (cases tokens)
  case Nil
  then show ?thesis using read by simp
next
  case (Cons first more)
  show ?thesis
  proof (cases first)
    case (Group d ts)
    then show ?thesis using read Cons by simp
  next
    case (Atom kind s)
    show ?thesis
    proof (cases kind)
      case NameTok
      have parse: "path_segments tab tokens = Some (ids,rest)"
        using read unfolding Cons Atom NameTok by (simp only: read_path.simps)
      obtain names where names: "names \<noteq> []" "written_path_names tab names"
        "list_all (\<lambda>n. printed_identifier (fst n)) names"
        "map snd names = ids" "tokens = written_path_tokens names @ rest"
        using path_segments_image[OF parse source] by blast
      show ?thesis using names by (intro exI[of _ "PlainRelative names"]; simp)
    next
      case PunctTok
      obtain root rest_ids where scope: "s = ''::''" and root: "symbol tab [] = Some root"
        and parse: "path_segments tab more = Some (rest_ids,rest)" and ids: "ids = root # rest_ids"
        using read unfolding Cons Atom PunctTok
        by (auto simp: Option.bind_eq_Some_conv split: prod.splits if_splits)
      have valid: "list_all (source_token_valid tab) more" using source unfolding Cons by simp
      obtain names where names: "names \<noteq> []" "written_path_names tab names"
        "list_all (\<lambda>n. printed_identifier (fst n)) names"
        "map snd names = rest_ids" "more = written_path_tokens names @ rest"
        using path_segments_image[OF parse valid] by blast
      show ?thesis
        by (intro exI[of _ "PlainAbsolute root names"]; simp add: names Cons Atom PunctTok scope root ids ty_sym_def)
    qed (use read Cons Atom in simp_all)
  qed
qed


private lemma adt_shape_from_path:
  assumes "path_type tab ids args = TyAdt p []"
  shows "p = source_path ids \<and> args = []"
  using assms unfolding path_type_def named_type_def qualified_type_def Let_def
  by (auto split: list.splits option.splits if_splits)

private lemma source_written_path_names:
  assumes "written_path_names tab names"
  shows "printed_token_names_known tab (written_path_tokens names)"
  using assms
proof (induction names)
  case Nil
  then show ?case by (simp add: printed_token_names_known_def)
next
  case (Cons entry names)
  obtain s i where entry: "entry = (s,i)" by (cases entry)
  have valid: "ty_ident s" and id: "symbol tab s = Some i"
    and rest: "written_path_names tab names"
    using Cons.prems unfolding entry written_path_names_def by simp_all
  have regular: "hd s \<noteq> CHR 0x27" using valid unfolding ty_ident_def by blast
  show ?case using id regular Cons.IH[OF rest]
    by (cases names; simp add: entry printed_token_names_known_def ty_sym_def)
qed

lemma plain_path_tokens_known:
  assumes "plain_path_valid tab path"
  shows "printed_token_names_known tab (plain_type_tokens path)"
  using assms by (cases path; auto simp: printed_token_names_known_def ty_sym_def
    dest: source_written_path_names[unfolded printed_token_names_known_def])

abbreviation qualified_path_type_reader where
  "qualified_path_type_reader n tab ts \<equiv> do {
       (ids,after) \<leftarrow> read_path tab ts;
       case ty_open_angles after of
         None \<Rightarrow> Some (path_type tab ids [],after)
       | Some (body,rest) \<Rightarrow> map_option (\<lambda>args. (path_type tab ids args,rest))
           (ty_map_options (whole (read_type n tab)) (ty_csv body))
     }"

lemma source_path_reader_type:
  assumes read: "qualified_path_type_reader n tab ts = Some (t,rest)"
    and source: "list_all (source_token_valid tab) ts"
  obtains p args where "plain_path_valid tab p" "t = path_type tab (plain_type_ids p) args"
    "list_all (source_token_valid tab) rest"
proof -
  obtain ids after where path: "read_path tab ts = Some (ids,after)"
    using read by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  obtain p where valid: "plain_path_valid tab p" and ids: "plain_type_ids p = ids"
    and input: "ts = plain_type_tokens p @ after" using read_path_image[OF path source] by blast
  have after_valid: "list_all (source_token_valid tab) after" using source unfolding input by (simp add: list_all_append)
  show ?thesis
  proof (cases "ty_open_angles after")
    case None
    have result: "t = path_type tab (plain_type_ids p) []" and end_valid: "list_all (source_token_valid tab) rest"
      using read path after_valid None unfolding ids by simp_all
    show ?thesis by (rule that[OF valid result end_valid])
  next
    case (Some pair)
    obtain body remaining where pair: "pair = (body,remaining)" by (cases pair)
    obtain args where result: "t = path_type tab (plain_type_ids p) args" and terminal: "remaining = rest"
      using read path Some pair unfolding ids by (auto simp: map_option_eq_Some)
    have angles: "ty_open_angles after = Some (body,rest)" using Some pair terminal by simp
    have rest: "list_all (source_token_valid tab) rest"
      using ty_angle_result_has_source_tokens[OF after_valid angles] by blast
    show ?thesis by (rule that[OF valid result rest])
  qed
qed

private lemma qualified_path_type_source:
  assumes read: "qualified_path_type_reader n tab ts = Some (TyAdt q [],rest)"
    and source: "list_all (source_token_valid tab) ts"
  shows "\<exists>p. plain_type_valid tab p \<and> plain_named_type p = TyAdt q [] \<and> list_all (source_token_valid tab) rest"
proof -
  obtain p args where p: "plain_path_valid tab p" and shape: "TyAdt q [] = path_type tab (plain_type_ids p) args"
    and rest: "list_all (source_token_valid tab) rest"
    by (rule source_path_reader_type[OF read source])
  from adt_shape_from_path[OF shape[symmetric]] have target: "q = source_path (plain_type_ids p)" and args: "args = []"
    by simp_all
  show ?thesis using p shape rest
    by (intro exI[of _ p]; simp add: plain_type_valid_def plain_named_type_def target args)
qed

private lemma source_group_contents:
  "source_token_valid tab (Group d ts) \<Longrightarrow> list_all (source_token_valid tab) ts"
  by (simp add: source_token_valid_def list_all_iff)

private lemma grouped_adt_type_value:
  assumes "(case ts of [] \<Rightarrow> TyUnit | [t] \<Rightarrow> if grouped then t else TyTuple [t]
      | _ \<Rightarrow> TyTuple ts) = TyAdt q []"
  shows "ts = [TyAdt q []]"
  using assms by (cases ts; auto split: list.splits if_splits)

lemma read_source_plain_adt_type:
  assumes "read_type n tab ts = Some (TyAdt q [],rest)"
    and "list_all (source_token_valid tab) ts"
  shows "\<exists>p. plain_type_valid tab p \<and> plain_named_type p = TyAdt q [] \<and> list_all (source_token_valid tab) rest"
  using assms
proof (induction n arbitrary: ts q rest)
  case 0
  then show ?case by simp
next
  case (Suc n)
  obtain t tail where ts: "ts = t # tail" using Suc.prems(1) by (cases ts; simp)
  show ?case
  proof (cases t)
    case (Atom k word)
    have reader: "qualified_path_type_reader n tab ts = Some (TyAdt q [],rest)"
    proof (cases k)
      case PunctTok
      show ?thesis using Suc.prems(1) unfolding ts Atom PunctTok
        apply (subst (asm) read_type.simps(2))
        by (auto simp: Let_def map_option_eq_Some split: if_splits prod.splits list.splits option.splits)
    next
      case NameTok
      show ?thesis using Suc.prems(1) unfolding ts Atom NameTok
        apply (subst (asm) read_type.simps(2))
        by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split:
              if_splits lexeme.splits lex_kind.splits list.splits delim.splits prod.splits)
    qed (use Suc.prems(1) in \<open>simp_all add: ts Atom\<close>)
    show ?thesis by (rule qualified_path_type_source[OF reader Suc.prems(2)])
  next
    case (Group d body)
    have round: "d = Round"
      using Suc.prems(1) unfolding ts Group
      apply (subst (asm) read_type.simps(2))
      by (cases d; auto simp: Option.bind_eq_Some_conv map_option_eq_Some split:
           list.splits lexeme.splits lex_kind.splits prod.splits if_splits)
    obtain types where read: "ty_map_options (whole (read_type n tab)) (ty_csv body) = Some types"
      and grouped: "(case types of [] \<Rightarrow> TyUnit | [t] \<Rightarrow>
        if ty_parts (ty_sym '','') body = [body] then t else TyTuple [t]
        | _ \<Rightarrow> TyTuple types) = TyAdt q []"
      and rest: "tail = rest"
      using Suc.prems(1) unfolding ts Group round
      apply (subst (asm) read_type.simps(2))
      by (simp only: list.case lexeme.case delim.case map_option_eq_Some prod.inject; blast)
    have types: "types = [TyAdt q []]"
      by (rule grouped_adt_type_value[OF grouped])
    have shape: "ty_csv body \<noteq> []" using read types by (cases "ty_csv body"; simp)
    obtain chunk more where chunks: "ty_csv body = chunk # more" using shape by (cases "ty_csv body"; auto)
    have parsed: "read_type n tab chunk = Some (TyAdt q [],[])"
      using read unfolding chunks types
      by (cases "whole (read_type n tab) chunk";
          auto simp: whole_def map_option_eq_Some split: option.splits prod.splits list.splits)
    have all: "list_all (source_token_valid tab) body"
      by (rule source_group_contents[where d=d]; use Suc.prems(2) in \<open>simp add: ts Group\<close>)
    have chunk: "list_all (source_token_valid tab) chunk"
      using ty_csv_keeps_tokens[OF all] unfolding chunks by simp
    obtain p where "plain_type_valid tab p" "plain_named_type p = TyAdt q []"
      using Suc.IH[OF parsed chunk] by blast
    moreover have "list_all (source_token_valid tab) rest" using Suc.prems(2) unfolding ts rest by simp
    ultimately show ?thesis by blast
  qed
qed


private lemma written_path_has_names:
  assumes "written_path_names tab names"
  shows "path_names tab (map snd names) = map fst names \<and>
       list_all (\<lambda>s. symbol tab s \<noteq> None) (map fst names)"
  using assms
proof (induction names)
  case Nil
  then show ?case by (simp add: path_names_def)
next
  case (Cons x xs)
  obtain s i where x: "x = (s,i)" by (cases x)
  have sym: "symbol tab s = Some i" and rest: "written_path_names tab xs"
    using Cons.prems unfolding x written_path_names_def by simp_all
  show ?case using Cons.IH[OF rest] sym printed_name[OF sym]
    by (simp add: x path_names_def name_text_def)
qed

private lemma plain_path_names_known:
  assumes "plain_path_valid tab p"
  shows "list_all (\<lambda>s. symbol tab s \<noteq> None) (path_names tab (plain_type_ids p))"
proof (cases p)
  case (PlainRelative names)
  have "written_path_names tab names" using assms unfolding PlainRelative by simp
  from written_path_has_names[OF this] show ?thesis unfolding PlainRelative by simp
next
  case (PlainAbsolute root names)
  have written: "written_path_names tab names" and sym: "symbol tab [] = Some root"
    using assms unfolding PlainAbsolute by simp_all
  have root: "path_names tab (root # map snd names) = [] # path_names tab (map snd names)"
    using printed_name[OF sym] by (simp only: path_names_def list.map name_text_def)
  have path: "path_names tab (map snd names) = map fst names"
    using written_path_has_names[OF written] by blast
  show ?thesis using written_path_has_names[OF written, THEN conjunct2] sym
    unfolding PlainAbsolute plain_type_ids.simps root path by simp
qed

private lemma qualified_type_is_not_scalar:
  "\<not> scalar_type (qualified_type names p args)"
  unfolding qualified_type_def by (cases args; auto simp: Let_def split: list.splits if_splits)

private lemma integer_type_spelling:
  assumes "map_of int_types s = Some i"
  shows "integer_type_text i = s"
proof -
  have member: "(s,i) \<in> set int_types" using assms by (rule map_of_SomeD)
  show ?thesis using member by (cases i; simp add: int_types_def integer_type_text_def)
qed

private lemma scalar_named_type_spelling:
  assumes "scalar_type (named_type s p args)"
  shows "scalar_type_token (named_type s p args) = Atom NameTok s"
proof -
  have args: "args = []"
    using assms unfolding named_type_def by (cases args; auto split: list.splits if_splits)
  have scalar: "scalar_type (named_type s p [])" using assms unfolding args .
  have "scalar_type_token (named_type s p []) = Atom NameTok s"
  proof (cases "s = ''bool'' \<or> s = ''str''")
    case True
    then show ?thesis by (auto simp: named_type_def)
  next
    case False
    have names: "s \<noteq> ''bool''" "s \<noteq> ''str''" "s \<noteq> ''BigInt''" "s \<noteq> ''Self''"
      using False scalar by (auto simp: named_type_def)
    show ?thesis
    proof (cases "map_of int_types s")
      case None
      then show ?thesis using scalar names by (simp add: named_type_def)
    next
      case (Some i)
      show ?thesis using names Some integer_type_spelling[OF Some] by (simp add: named_type_def)
    qed
  qed
  then show ?thesis unfolding args .
qed

private lemma scalar_from_source_path:
  assumes read: "qualified_path_type_reader n tab tokens = Some (t,rest)"
    and source: "list_all (source_token_valid tab) tokens" and scalar: "scalar_type t"
  shows "scalar_type_names tab t \<and> list_all (source_token_valid tab) rest"
proof -
  obtain p args where path: "plain_path_valid tab p"
    and type: "t = path_type tab (plain_type_ids p) args" and rest: "list_all (source_token_valid tab) rest"
    by (rule source_path_reader_type[OF read source])
  obtain s where names: "path_names tab (plain_type_ids p) = [s]" and named: "t = named_type s (plain_type_ids p) args"
    using scalar unfolding type path_type_def Let_def
    by (auto simp: qualified_type_is_not_scalar split: list.splits)
  have sym: "symbol tab s \<noteq> None" using plain_path_names_known[OF path] unfolding names by simp
  have tok: "scalar_type_token t = Atom NameTok s" using scalar unfolding named by (rule scalar_named_type_spelling)
  have int_head: "hd (integer_type_text i) \<noteq> CHR 0x27" for i
    by (cases i; simp add: int_types_def integer_type_text_def)
  have no_lifetime: "hd s \<noteq> CHR 0x27" using scalar tok by (cases t; auto simp: int_head)
  show ?thesis using rest sym no_lifetime by (simp add: scalar_type_names_def tok)
qed

private lemma grouped_scalar_result:
  assumes result: "(case ts of [] \<Rightarrow> TyUnit | [u] \<Rightarrow> if grouped then u else TyTuple [u]
     | _ \<Rightarrow> TyTuple ts) = t" and scalar: "scalar_type t"
  shows "t = TyUnit \<or> ts = [t]"
  using assms by (cases ts; auto split: list.splits if_splits)

lemma read_source_scalar_type:
  assumes read: "read_type n tab tokens = Some (t,rest)"
    and source: "list_all (source_token_valid tab) tokens" and scalar: "scalar_type t"
  shows "scalar_type_names tab t \<and> list_all (source_token_valid tab) rest"
  using read source scalar
proof (induction n arbitrary: tokens t rest)
  case 0
  then show ?case by simp
next
  case (Suc n)
  obtain first tail where tokens: "tokens = first # tail" using Suc.prems(1) by (cases tokens; simp)
  show ?case
  proof (cases first)
    case (Atom k s)
    show ?thesis
    proof (cases k)
      case PunctTok
      show ?thesis
      proof (cases "s = ''!''")
        case True
        have v: "t = TyNever" and rest: "rest = tail" using Suc.prems(1) unfolding tokens Atom PunctTok True by simp_all
        show ?thesis using Suc.prems(2) unfolding v rest tokens by (simp add: scalar_type_names_def)
      next
        case False
        have parsed: "qualified_path_type_reader n tab tokens = Some (t,rest)"
          using Suc.prems(1,3) False unfolding tokens Atom PunctTok
          apply (subst (asm) read_type.simps(2))
          by (auto simp: Let_def map_option_eq_Some split: if_splits list.splits option.splits prod.splits)
        show ?thesis by (rule scalar_from_source_path[OF parsed Suc.prems(2,3)])
      qed
    next
      case NameTok
      have parsed: "qualified_path_type_reader n tab tokens = Some (t,rest)"
        using Suc.prems(1,3) unfolding tokens Atom NameTok
        apply (subst (asm) read_type.simps(2))
        by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split:
            if_splits lexeme.splits lex_kind.splits list.splits delim.splits prod.splits)
      show ?thesis by (rule scalar_from_source_path[OF parsed Suc.prems(2,3)])
    qed (use Suc.prems(1) in \<open>simp_all add: tokens Atom\<close>)
  next
    case (Group d body)
    have d: "d = Round"
      using Suc.prems(1,3) unfolding tokens Group
      apply (subst (asm) read_type.simps(2))
      by (cases d; auto simp: Option.bind_eq_Some_conv map_option_eq_Some split:
          list.splits lexeme.splits lex_kind.splits prod.splits if_splits)
    obtain ts where parsed: "ty_map_options (whole (read_type n tab)) (ty_csv body) = Some ts"
      and result: "(case ts of [] \<Rightarrow> TyUnit | [u] \<Rightarrow>
         if ty_parts (ty_sym '','') body = [body] then u else TyTuple [u]
         | _ \<Rightarrow> TyTuple ts) = t"
      and tail: "tail = rest"
      using Suc.prems(1) unfolding tokens Group d
      apply (subst (asm) read_type.simps(2))
      by (simp only: list.case lexeme.case delim.case map_option_eq_Some prod.inject; blast)
    have rest: "list_all (source_token_valid tab) rest" using Suc.prems(2) unfolding tokens tail by simp
    show ?thesis
    proof (cases "t = TyUnit")
      case True
      then show ?thesis using rest by (simp add: scalar_type_names_def)
    next
      case False
      have unit: "ts = [t]" using grouped_scalar_result[OF result Suc.prems(3)] False by blast
      obtain part more where parts: "ty_csv body = part # more" using parsed unit by (cases "ty_csv body"; auto)
      have part_read: "read_type n tab part = Some (t,[])"
        using parsed unfolding parts unit
        by (cases "whole (read_type n tab) part"; auto simp: whole_def map_option_eq_Some split: option.splits prod.splits list.splits)
      have grp: "source_token_valid tab (Group d body)" using Suc.prems(2) unfolding tokens Group by simp
      have body: "list_all (source_token_valid tab) body" using grp by (simp add: source_token_valid_def list_all_iff)
      have part: "list_all (source_token_valid tab) part" using ty_csv_keeps_tokens[OF body] unfolding parts by simp
      show ?thesis using Suc.IH[OF part_read part Suc.prems(3)] rest by simp
    qed
  qed
qed

definition simple_source_type where
  "simple_source_type t = (scalar_type t \<or> (\<exists>p. t = TyAdt p []))"

lemma read_source_type_form:
  assumes read: "read_type k tab tokens = Some (t,rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and simple: "simple_source_type t"
  obtains f where "printed_type_form_valid tab f" "printed_type_form_ast f = t"
    "printed_token_names_known tab (printed_type_form_tokens f)"
    "list_all (source_token_valid tab) rest"
proof (cases "scalar_type t")
  case True
  have known: "scalar_type_names tab t" and rest: "list_all (source_token_valid tab) rest"
    using read_source_scalar_type[OF read source True] by simp_all
  have ready: "printed_type_form_valid tab (ScalarTypeForm t)" using True known by simp
  have ast: "printed_type_form_ast (ScalarTypeForm t) = t" by simp
  have names: "printed_token_names_known tab (printed_type_form_tokens (ScalarTypeForm t))"
    using known by (simp add: printed_token_names_known_def scalar_type_names_def)
  show ?thesis by (rule that[OF ready ast names rest])
next
  case False
  obtain p where t: "t = TyAdt p []" using simple False unfolding simple_source_type_def by blast
  obtain path where path: "plain_type_valid tab path" "plain_named_type path = t"
    and rest: "list_all (source_token_valid tab) rest"
    using read_source_plain_adt_type[OF read[unfolded t] source] unfolding t by blast
  have ready: "printed_type_form_valid tab (PathTypeForm path)" using path(1) by simp
  have ast: "printed_type_form_ast (PathTypeForm path) = t" using path(2) by simp
  have names: "printed_token_names_known tab (printed_type_form_tokens (PathTypeForm path))"
    using path(1) unfolding plain_type_valid_def by (simp add: plain_path_tokens_known)
  show ?thesis by (rule that[OF ready ast names rest])
qed

end

end
