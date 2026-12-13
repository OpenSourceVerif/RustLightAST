theory Roundtrip_Scalar_Types
  imports Roundtrip_Name_Lexer Roundtrip_Symbols
begin

context begin

fun scalar_type :: "ty \<Rightarrow> bool" where
  "scalar_type TyUnit = True"
| "scalar_type TyBool = True"
| "scalar_type (TyInt i) = True"
| "scalar_type TyStr = True"
| "scalar_type TyNever = True"
| "scalar_type _ = False"

fun scalar_type_token where
  "scalar_type_token TyUnit = Group Round []"
| "scalar_type_token TyBool = Atom NameTok ''bool''"
| "scalar_type_token (TyInt i) = Atom NameTok (integer_type_text i)"
| "scalar_type_token TyStr = Atom NameTok ''str''"
| "scalar_type_token _ = Atom PunctTok ''!''"

definition scalar_type_names where
  "scalar_type_names tab t = list_all (\<lambda>s. symbol tab s \<noteq> None) (token_names (scalar_type_token t))"

private lemma type_name_ref:
  assumes "symbol tab s = Some i"
  shows "path_type tab [i] [] = named_type s [i] []"
  using symbol_spelling[OF assms] printed_name[OF assms]
  by (simp add: path_type_def path_names_def name_text_def)

private lemma read_named_scalar:
  assumes lookup: "symbol tab s = Some i" and name: "ty_ident s" "s \<noteq> ''_''" "s \<noteq> ''dyn''"
  shows "read_type (Suc k) tab (Atom NameTok s # Group Curly ts # rest) =
    Some (named_type s [i] [], Group Curly ts # rest)"
  using lookup name
  by (simp add: type_name_ref[OF lookup] del: read_type.simps(1))

private lemma read_named_scalar_terminal:
  assumes lookup: "symbol tab s = Some i" and name: "ty_ident s" "s \<noteq> ''_''" "s \<noteq> ''dyn''"
  shows "read_type (Suc k) tab ([Atom NameTok s]) =
    Some (named_type s [i] [], [])"
  using lookup name
  by (simp add: type_name_ref[OF lookup] del: read_type.simps(1))

private lemma integer_type_token_known:
  "ty_ident (integer_type_text i)"
  "integer_type_text i \<noteq> ''_''"
  "integer_type_text i \<noteq> ''dyn''"
  "hd (integer_type_text i) \<noteq> CHR 0x27"
  "printed_identifier (integer_type_text i)"
  "named_type (integer_type_text i) path [] = TyInt i"
  by (cases i; simp add: integer_type_text_def int_types_def ty_ident_def
      printed_identifier_def simple_identifier_def lx_name_char_def lx_name_start_def lx_digit_def named_type_def)+

lemma read_scalar_type:
  assumes scalar: "scalar_type t" and names: "scalar_type_names tab t"
  shows "read_type (Suc k) tab (scalar_type_token t # Group Curly ts # rest) = Some (t, Group Curly ts # rest)"
  using scalar
proof (cases t)
  case TyUnit
  then show ?thesis by (simp add: ty_csv_def ty_parts_def)
next
  case TyBool
  then obtain i where "symbol tab ''bool'' = Some i" using names
    by (auto simp: scalar_type_names_def split: option.splits)
  then show ?thesis unfolding TyBool by (simp add: read_named_scalar ty_ident_def named_type_def del: read_type.simps)
next
  case (TyInt i)
  then obtain n where "symbol tab (integer_type_text i) = Some n" using names integer_type_token_known(4)[of i]
    by (auto simp: scalar_type_names_def split: option.splits)
  from read_named_scalar[OF this integer_type_token_known(1-3)[of i], of k ts rest]
  show ?thesis unfolding TyInt by (simp only: scalar_type_token.simps integer_type_token_known(6))
next
  case TyStr
  then obtain i where "symbol tab ''str'' = Some i" using names
    by (auto simp: scalar_type_names_def split: option.splits)
  then show ?thesis unfolding TyStr by (simp add: read_named_scalar ty_ident_def named_type_def del: read_type.simps)
next
  case TyNever
  then show ?thesis by simp
qed simp_all

private lemma read_named_scalar_before_where:
  assumes lookup: "symbol tab s = Some i" and name: "ty_ident s" "s \<noteq> ''_''" "s \<noteq> ''dyn''"
  shows "read_type (Suc k) tab (Atom NameTok s # token_name ''where'' # rest) =
    Some (named_type s [i] [], token_name ''where'' # rest)"
  using lookup name
  by (simp add: type_name_ref[OF lookup] token_name_def del: read_type.simps(1))

lemma read_scalar_type_before_where:
  assumes scalar: "scalar_type t" and names: "scalar_type_names tab t"
  shows "read_type (Suc k) tab (scalar_type_token t # token_name ''where'' # rest) = Some (t, token_name ''where'' # rest)"
  using scalar
proof (cases t)
  case TyUnit
  then show ?thesis by (simp add: ty_csv_def ty_parts_def)
next
  case TyBool
  then obtain i where "symbol tab ''bool'' = Some i" using names
    by (auto simp: scalar_type_names_def split: option.splits)
  then show ?thesis unfolding TyBool by (simp add: read_named_scalar_before_where ty_ident_def named_type_def del: read_type.simps)
next
  case (TyInt i)
  then obtain n where "symbol tab (integer_type_text i) = Some n" using names integer_type_token_known(4)[of i]
    by (auto simp: scalar_type_names_def split: option.splits)
  from read_named_scalar_before_where[OF this integer_type_token_known(1-3)[of i], of k rest]
  show ?thesis unfolding TyInt by (simp only: scalar_type_token.simps integer_type_token_known(6))
next
  case TyStr
  then obtain i where "symbol tab ''str'' = Some i" using names
    by (auto simp: scalar_type_names_def split: option.splits)
  then show ?thesis unfolding TyStr by (simp add: read_named_scalar_before_where ty_ident_def named_type_def del: read_type.simps)
next
  case TyNever
  then show ?thesis by simp
qed simp_all

lemma read_scalar_type_terminal:
  assumes scalar: "scalar_type t" and names: "scalar_type_names tab t"
  shows "read_type (Suc k) tab ([scalar_type_token t]) = Some (t, [])"
  using scalar
proof (cases t)
  case TyUnit
  then show ?thesis by (simp add: ty_csv_def ty_parts_def)
next
  case TyBool
  then obtain i where "symbol tab ''bool'' = Some i" using names
    by (auto simp: scalar_type_names_def split: option.splits)
  then show ?thesis unfolding TyBool by (simp add: read_named_scalar_terminal ty_ident_def named_type_def del: read_type.simps)
next
  case (TyInt i)
  then obtain n where "symbol tab (integer_type_text i) = Some n" using names integer_type_token_known(4)[of i]
    by (auto simp: scalar_type_names_def split: option.splits)
  from read_named_scalar_terminal[OF this integer_type_token_known(1-3)[of i], of k]
  show ?thesis unfolding TyInt by (simp only: scalar_type_token.simps integer_type_token_known(6))
next
  case TyStr
  then obtain i where "symbol tab ''str'' = Some i" using names
    by (auto simp: scalar_type_names_def split: option.splits)
  then show ?thesis unfolding TyStr by (simp add: read_named_scalar_terminal ty_ident_def named_type_def del: read_type.simps)
next
  case TyNever
  then show ?thesis by simp
qed simp_all

fun scalar_type_scan_steps where
  "scalar_type_scan_steps TyUnit = 2"
| "scalar_type_scan_steps _ = 1"

lemma lex_scalar_type:
  assumes "scalar_type t"
  shows "lx_scan (scalar_type_scan_steps t + n) (type_text tab t @ CHR '' '' # rest) a st =
    lx_scan n (CHR '' '' # rest) (scalar_type_token t # a) st"
  using assms
proof (cases t)
  case TyUnit
  then show ?thesis
    apply (simp only: scalar_type_scan_steps.simps type_text.simps scalar_type_token.simps append_Cons append_Nil)
    apply (subst lx_scan.simps)
    apply (simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def lx_punctuation_def lx_delim_def Let_def del: lx_scan.simps)
    apply (subst lx_scan.simps)
    by (simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def lx_punctuation_def lx_delim_def Let_def del: lx_scan.simps)
next
  case TyBool
  have "printed_identifier ''bool''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_char_def lx_name_start_def)
  from scan_printed_identifier_at_separator[OF this, of "CHR '' ''" n rest a st] show ?thesis unfolding TyBool by (simp del: lx_scan.simps)
next
  case TyStr
  have "printed_identifier ''str''"
    by (simp add: printed_identifier_def simple_identifier_def lx_name_char_def lx_name_start_def)
  from scan_printed_identifier_at_separator[OF this, of "CHR '' ''" n rest a st] show ?thesis unfolding TyStr by (simp del: lx_scan.simps)
next
  case (TyInt i)
  from scan_printed_identifier_at_separator[OF integer_type_token_known(5)[of i], of "CHR '' ''" n rest a st]
  show ?thesis unfolding TyInt by (simp del: lx_scan.simps)
next
  case TyNever
  then show ?thesis
    apply (simp only: scalar_type_scan_steps.simps type_text.simps scalar_type_token.simps append_Cons append_Nil)
    apply (subst lx_scan.simps)
    by (simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def lx_punctuation_def lx_delim_def
      spelling_view_def Let_def del: lx_scan.simps)
qed simp_all


lemma lex_scalar_type_delimited:
  assumes scalar: "scalar_type t" and boundary: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '','' \<or> c = CHR '';'' \<or> c = CHR '']'' \<or> c = CHR ''|''"
  shows "lx_scan (scalar_type_scan_steps t + n) (type_text tab t @ c # rest) a st =
    lx_scan n (c # rest) (scalar_type_token t # a) st"
proof -
  have delim: "\<not> lx_name_char c" "c \<noteq> CHR ''#''" "c \<noteq> CHR 0x22" "c \<noteq> CHR 0x27"
    using boundary by (auto simp: lx_name_char_def lx_name_start_def lx_digit_def)
  have one: "1 + n = Suc n" by simp
  have open_round: "lx_scan (Suc k) (CHR ''('' # ts) acc stk = lx_scan k ts [] ((Round, acc) # stk)"
    for k ts acc stk
    by (cases ts; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def spelling_view_def Let_def del: lx_scan.simps)
  have close_round: "lx_scan (Suc k) (CHR '')'' # ts) acc ((Round, outer) # stk) =
      lx_scan k ts (Group Round (rev acc) # outer) stk" for k ts acc outer stk
    by (cases ts; subst lx_scan.simps; simp add: lx_space_def lx_next_def lx_punctuation_def lx_delim_def
      lx_name_start_def lx_digit_def spelling_view_def Let_def del: lx_scan.simps)
  from scalar show ?thesis
  proof (cases t)
    case TyUnit
    have two: "2 + n = Suc (Suc n)" by simp
    show ?thesis unfolding TyUnit
      by (simp only: scalar_type_scan_steps.simps type_text.simps scalar_type_token.simps two
          append_Cons append_Nil open_round close_round rev.simps)
  next
    case TyBool
    have name: "printed_identifier ''bool''"
      by (simp add: printed_identifier_def simple_identifier_def lx_name_char_def lx_name_start_def)
    from scan_identifier_at_name_boundary[OF name delim, of n rest a st] show ?thesis unfolding TyBool
      by (simp only: scalar_type_scan_steps.simps type_text.simps scalar_type_token.simps one)
  next
    case TyStr
    have name: "printed_identifier ''str''"
      by (simp add: printed_identifier_def simple_identifier_def lx_name_char_def lx_name_start_def)
    from scan_identifier_at_name_boundary[OF name delim, of n rest a st] show ?thesis unfolding TyStr
      by (simp only: scalar_type_scan_steps.simps type_text.simps scalar_type_token.simps one)
  next
    case (TyInt i)
    from scan_identifier_at_name_boundary[OF integer_type_token_known(5)[of i] delim, of n rest a st]
    show ?thesis unfolding TyInt
      by (simp only: scalar_type_scan_steps.simps type_text.simps scalar_type_token.simps one)
  next
    case TyNever
    show ?thesis unfolding TyNever scalar_type_scan_steps.simps scalar_type_token.simps type_text.simps one
      using boundary
      by (elim disjE; simp only: append_Cons append_Nil; subst lx_scan.simps;
          simp add: lx_next_def lx_space_def lx_name_start_def lx_digit_def lx_punctuation_def lx_delim_def
            spelling_view_def Let_def del: lx_scan.simps)
  qed simp_all
qed

lemma scalar_type_start:
  assumes "scalar_type t"
  shows "\<exists>c cs. type_text tab t = c # cs \<and> \<not> lx_space c"
  using assms
proof (cases t)
  case (TyInt i)
  then show ?thesis by (cases i; simp add: lx_space_def integer_type_text_def int_types_def)
qed (auto simp: lx_space_def)

lemma scalar_type_fuel:
  assumes "scalar_type t"
  shows "scalar_type_scan_steps t \<le> length (type_text tab t)"
  using assms
proof (cases t)
  case (TyInt i)
  then show ?thesis by (cases i; simp add: integer_type_text_def int_types_def)
qed simp_all


lemma scalar_type_text_independent:
  assumes "scalar_type t"
  shows "type_text tab t = type_text tab' t"
  using assms by (cases t) simp_all

private lemma delimiter_type_name_ref:
  assumes "symbol tab s = Some i"
  shows "path_type tab [i] [] = named_type s [i] []"
  using symbol_spelling[OF assms] printed_name[OF assms]
  by (simp add: path_type_def path_names_def name_text_def)

private lemma read_named_scalar_before_delimiter:
  assumes lookup: "symbol tab s = Some i" and name: "ty_ident s" "s \<noteq> ''_''" "s \<noteq> ''dyn''"
  assumes sep: "sep = ''='' \<or> sep = '';''"
  shows "read_type (Suc k) tab (Atom NameTok s # ty_sym sep # rest) =
    Some (named_type s [i] [], ty_sym sep # rest)"
proof -
  have path: "path_segments tab (Atom NameTok s # ty_sym sep # rest) =
    Some ([i], ty_sym sep # rest)"
  proof (cases rest)
    case Nil
    then show ?thesis using lookup name sep by (simp add: ty_sym_def)
  next
    case (Cons a as)
    show ?thesis
    proof (cases a)
      case (Atom kind word)
      show ?thesis using lookup name sep unfolding Cons Atom by (cases kind; auto simp: ty_sym_def)
    next
      case Group
      then show ?thesis using lookup name sep unfolding Cons by (simp add: ty_sym_def)
    qed
  qed
  show ?thesis
    using lookup name sep
    by (auto simp: path[unfolded ty_sym_def] delimiter_type_name_ref[OF lookup] ty_sym_def
        del: read_type.simps(1))
qed

private lemma delimiter_integer_type_token_known:
  "ty_ident (integer_type_text i)"
  "integer_type_text i \<noteq> ''_''"
  "integer_type_text i \<noteq> ''dyn''"
  "hd (integer_type_text i) \<noteq> CHR 0x27"
  "printed_identifier (integer_type_text i)"
  "named_type (integer_type_text i) path [] = TyInt i"
  by (cases i; simp add: integer_type_text_def int_types_def ty_ident_def
      printed_identifier_def simple_identifier_def lx_name_char_def lx_name_start_def lx_digit_def named_type_def)+

lemma read_scalar_type_before_delimiter:
  assumes scalar: "scalar_type t" and names: "scalar_type_names tab t"
  assumes sep: "sep = ''='' \<or> sep = '';''"
  shows "read_type (Suc k) tab (scalar_type_token t # ty_sym sep # rest) = Some (t, ty_sym sep # rest)"
  using scalar
proof (cases t)
  case TyUnit
  then show ?thesis by (simp add: ty_csv_def ty_parts_def)
next
  case TyBool
  then obtain i where "symbol tab ''bool'' = Some i" using names
    by (auto simp: scalar_type_names_def split: option.splits)
  then show ?thesis unfolding TyBool by (simp add: read_named_scalar_before_delimiter[OF _ _ _ _ sep] ty_ident_def named_type_def del: read_type.simps)
next
  case (TyInt i)
  then obtain n where "symbol tab (integer_type_text i) = Some n" using names delimiter_integer_type_token_known(4)[of i]
    by (auto simp: scalar_type_names_def split: option.splits)
  from read_named_scalar_before_delimiter[OF this delimiter_integer_type_token_known(1-3)[of i] sep, of k rest]
  show ?thesis unfolding TyInt by (simp only: scalar_type_token.simps delimiter_integer_type_token_known(6))
next
  case TyStr
  then obtain i where "symbol tab ''str'' = Some i" using names
    by (auto simp: scalar_type_names_def split: option.splits)
  then show ?thesis unfolding TyStr by (simp add: read_named_scalar_before_delimiter[OF _ _ _ _ sep] ty_ident_def named_type_def del: read_type.simps)
next
  case TyNever
  then show ?thesis by simp
qed simp_all


end

end
