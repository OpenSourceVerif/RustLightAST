theory Roundtrip_Literal_Patterns
  imports Roundtrip_Range_Patterns Roundtrip_Source_Expressions
begin

context begin

fun is_or_pattern where
  "is_or_pattern (POr ps) = True"
| "is_or_pattern _ = False"

definition comma_pattern_piece where
  "comma_pattern_piece f =
    (binder_separators_clear (match_pattern_tokens f) \<and>
      match_pattern_tokens f \<noteq> [] \<and> opaque_angle_chunk (ty_sym '','') 0 (match_pattern_tokens f) \<and>
      (\<not> is_or_pattern (match_pattern_ast f) \<longrightarrow> ty_sym ''|'' \<notin> set (match_pattern_tokens f)))"

definition literal_pattern_form where
  "literal_pattern_form l t =
     \<lparr>match_pattern_ast = PLit l, match_pattern_text = binary_text 0 t,
      match_pattern_tokens = binary_tokens 0 t, match_pattern_steps = binary_steps 0 t\<rparr>"

private lemma number_pattern_from_token:
  assumes "read_lit (Atom LiteralTok literal_word) = Some l"
  shows "read_pattern (Suc n) tab [Atom LiteralTok literal_word] = Some (PLit l)"
  using assms by (subst read_pattern.simps(2); simp add: Let_def read_integer_range_pattern_def ty_sym_def
    del: read_pattern.simps)

private lemma read_literal_binary_pattern:
  assumes expr: "binary_ast t = expr_node (ELit l)" and valid: "binary_tree_valid tab t"
  shows "read_pattern (Suc n) tab (binary_tokens 0 t) = Some (PLit l)"
proof (cases t)
  case (Number k)
  have same: "l = LInt (int k) None" using expr unfolding Number by (simp add: expr_node_def)
  show ?thesis unfolding Number same binary_tokens.simps
    by (rule number_pattern_from_token[OF read_decimal])
next
  case (TypedNumber k ty)
  have same: "l = LInt (int k) (Some ty)" using expr unfolding TypedNumber by (simp add: expr_node_def)
  show ?thesis unfolding TypedNumber same binary_tokens.simps
    by (rule number_pattern_from_token[OF read_printed_typed_decimal])
next
  case (StringValue bs)
  have same: "l = LStr bs" using expr unfolding StringValue by (simp add: expr_node_def)
  show ?thesis unfolding StringValue same binary_tokens.simps
    by (rule number_pattern_from_token[OF read_printed_string])
next
  case (ByteStringValue bs)
  have same: "l = LByteStr bs" using expr unfolding ByteStringValue by (simp add: expr_node_def)
  show ?thesis unfolding ByteStringValue same binary_tokens.simps
    by (rule number_pattern_from_token[OF read_printed_byte_string])
next
  case (ByteValue b)
  have same: "l = LByte b" using expr unfolding ByteValue by (simp add: expr_node_def)
  show ?thesis unfolding ByteValue same binary_tokens.simps
    by (rule number_pattern_from_token[OF read_printed_byte])
next
  case (CharValue c)
  have same: "l = LChar c" using expr unfolding CharValue by (simp add: expr_node_def)
  have scalar: "unicode_scalar c" using valid unfolding CharValue by simp
  show ?thesis unfolding CharValue same binary_tokens.simps
    by (rule number_pattern_from_token[OF read_printed_character[OF scalar]])
next
  case UnitValue
  have same: "l = LUnit" using expr unfolding UnitValue by (simp add: expr_node_def)
  show ?thesis unfolding UnitValue same binary_tokens.simps
    by (subst read_pattern.simps(2); simp add: Let_def read_integer_range_pattern_def ty_sym_def)
next
  case (BooleanValue b)
  have same: "l = LBool b" using expr unfolding BooleanValue by (simp add: expr_node_def)
  show ?thesis unfolding BooleanValue same binary_tokens.simps
    by (cases b; subst read_pattern.simps(2); simp add: Let_def read_integer_range_pattern_def ty_sym_def read_lit_def)
next
  case (InfixValue op lhs rhs)
  show ?thesis
  proof (cases op)
    case (OrdinaryInfix b)
    show ?thesis using expr unfolding InfixValue OrdinaryInfix by (simp add: expr_node_def)
  next
    case (AssignmentInfix maybe)
    show ?thesis using expr unfolding InfixValue AssignmentInfix by (cases maybe; simp add: expr_node_def)
  qed
qed (use expr in \<open>simp_all add: expr_node_def\<close>)

private lemma binary_literal_token_form:
  assumes expr: "binary_ast t = expr_node (ELit l)"
  shows "(\<exists>s. binary_tokens 0 t = [Atom LiteralTok s]) \<or>
     binary_tokens 0 t = [Group Round []] \<or>
     binary_tokens 0 t = [token_name ''true''] \<or> binary_tokens 0 t = [token_name ''false'']"
proof (cases t)
  case (BooleanValue b)
  show ?thesis unfolding BooleanValue by (cases b; simp add: token_name_def)
next
  case (InfixValue op lhs rhs)
  show ?thesis
  proof (cases op)
    case (OrdinaryInfix b)
    show ?thesis using expr unfolding InfixValue OrdinaryInfix by (simp add: expr_node_def)
  next
    case (AssignmentInfix maybe)
    show ?thesis using expr unfolding InfixValue AssignmentInfix by (cases maybe; simp add: expr_node_def)
  qed
qed (use expr in \<open>auto simp: expr_node_def del: literal_text.simps decimal_text.simps\<close>)


private lemma literal_pattern_comma_piece:
  "binary_ast t = expr_node (ELit l) \<Longrightarrow> comma_pattern_piece (literal_pattern_form l t)"
  using binary_literal_token_form[of t l]
  unfolding comma_pattern_piece_def binder_separators_clear_def literal_pattern_form_def match_rendered_pattern.select_convs
  by (auto intro!: flat_chunk_angle_opaque simp: flat_chunk_def ty_sym_def token_name_def)


private lemma literal_binder_edge:
  assumes expr: "binary_ast t = expr_node (ELit l)" and valid: "binary_tree_valid tab t"
  shows "binder_pattern_form (literal_pattern_form l t)"
proof -
  have colon: "opaque_angle_chunk (ty_sym '':'') 0 (binary_tokens 0 t)"
    using binary_literal_token_form[OF expr]
    by (auto intro!: flat_chunk_angle_opaque simp: flat_chunk_def ty_sym_def token_name_def)
  have head: "binder_front (binary_text 0 t)"
  proof (cases t)
    case (Number d)
    show ?thesis using decimal_starts_digit[of d] unfolding Number
      by (auto simp: binder_front_def lx_digit_def del: decimal_text.simps)
  next
    case (TypedNumber d tag)
    obtain c cs where first: "decimal_text d = c # cs" "lx_digit c" using decimal_starts_digit[of d] by blast
    show ?thesis using first(2) unfolding TypedNumber binary_text.simps typed_decimal_layout first(1)
      by (auto simp: binder_front_def lx_digit_def)
  next
    case (BooleanValue b)
    show ?thesis by (cases b; simp add: BooleanValue binder_front_def)
  next
    case (InfixValue op lhs rhs)
    show ?thesis
    proof (cases op)
      case (OrdinaryInfix b)
      show ?thesis using expr unfolding InfixValue OrdinaryInfix by (simp add: expr_node_def)
    next
      case (AssignmentInfix maybe)
      show ?thesis using expr unfolding InfixValue AssignmentInfix by (cases maybe; simp add: expr_node_def)
    qed
  next
    case (CharValue v)
    obtain cs where first: "literal_text (LChar v) = CHR 0x27 # cs" using character_literal_start by blast
    show ?thesis unfolding CharValue by (simp add: first binder_front_def del: literal_text.simps)
  qed (use expr in \<open>auto simp: binder_front_def quoted_string_def quoted_bytes_def expr_node_def\<close>)
  have scan: "scans_at_binder_separator (binary_steps 0 t) (binary_text 0 t) (binary_tokens 0 t)"
    unfolding scans_at_binder_separator_def
  proof (intro allI impI)
    fix n c rest a st
    assume sep: "c = CHR ''|'' \<or> c = CHR '':''"
    have nonname: "\<not> lx_name_char c"
      using sep by (auto simp: lx_name_char_def lx_name_start_def lx_digit_def)
    have nonstart: "\<not> lx_name_start c" using nonname by (auto simp: lx_name_char_def)
    show "lx_scan (binary_steps 0 t + n) (binary_text 0 t @ c # rest) a st =
        lx_scan n (c # rest) (rev (binary_tokens 0 t) @ a) st"
    proof (cases t)
      case (Number d)
      have num: "lx_scan (Suc n) (decimal_text d @ c # rest) a st =
          lx_scan n (c # rest) (Atom LiteralTok (decimal_text d) # a) st"
        by (rule scan_decimal_before_punctuation; use sep in blast)
      show ?thesis unfolding Number using num by (simp del: decimal_text.simps)
    next
      case (TypedNumber d tag)
      show ?thesis unfolding TypedNumber using scan_printed_typed_decimal[OF nonname, of n d tag rest a st]
        by (simp del: literal_text.simps)
    next
      case (StringValue bs)
      then show ?thesis by (simp add: scan_printed_string_before_punctuation[OF nonstart] del: literal_text.simps lx_scan.simps)
    next
      case (ByteStringValue bs)
      then show ?thesis by (simp add: scan_printed_byte_string_before_punctuation[OF nonstart] del: literal_text.simps lx_scan.simps)
    next
      case (ByteValue b)
      then show ?thesis by (simp add: scan_printed_byte_before_punctuation[OF nonstart] del: literal_text.simps lx_scan.simps)
    next
      case (CharValue v)
      have scalar: "unicode_scalar v" using valid unfolding CharValue by simp
      then show ?thesis unfolding CharValue by (simp add: scan_printed_character_before_punctuation[OF scalar nonstart] del: literal_text.simps lx_scan.simps)
    next
      case UnitValue
      have scan: "scans_closed_piece 2 (''('' @ [] @ '')'') [Group Round []]"
        using scan_round_closed_piece[OF scans_as_empty] by (simp add: numeral_2_eq_2)
      show ?thesis unfolding UnitValue using scans_closed_piece_at[OF scan, of n c rest a st] by simp
    next
      case (BooleanValue b)
      have words: "printed_identifier ''true''" "printed_identifier ''false''"
        by (simp_all add: printed_identifier_def simple_identifier_def lx_name_start_def lx_name_char_def)
      have edge: "type_prefix_separator c" using sep by (auto simp: type_prefix_separator_def)
      show ?thesis unfolding BooleanValue
        using scan_identifier_at_type_separator[OF words(1) edge, of n rest a st]
          scan_identifier_at_type_separator[OF words(2) edge, of n rest a st]
        by (cases b; simp)
    next
      case (InfixValue op lhs rhs)
      show ?thesis
    proof (cases op)
      case (OrdinaryInfix b)
      show ?thesis using expr unfolding InfixValue OrdinaryInfix by (simp add: expr_node_def)
    next
      case (AssignmentInfix maybe)
      show ?thesis using expr unfolding InfixValue AssignmentInfix by (cases maybe; simp add: expr_node_def)
    qed
    qed (use expr in \<open>simp_all only: binary_ast.simps expr_node_def expr.inject ekind.distinct simp_thms\<close>)
  qed
  show ?thesis using colon head scan by (simp add: binder_pattern_form_def literal_pattern_form_def)
qed

lemma literal_pattern_valid:
  assumes expr: "binary_ast t = expr_node (ELit l)" and valid: "binary_tree_valid tab t"
  shows "match_rendered_pattern_valid tab (literal_pattern_form l t)"
proof -
  have display_eq: "pattern_text tab (PLit l) = binary_text 0 t"
    using print_binary[OF valid, of 0] unfolding expr expr_node_def pattern_text_def
    by (simp only: expression_text.simps expression_kind_text.simps pattern_text_in.simps)
  have safe: "\<not> ty_starts (ty_sym ''|'') (binary_tokens 0 t)"
    "token_name ''if'' \<notin> set (binary_tokens 0 t)" "ty_sym ''=>'' \<notin> set (binary_tokens 0 t)"
    using binary_literal_token_form[OF expr] by (auto simp: ty_sym_def token_name_def)+
  have read: "read_pattern n tab (binary_tokens 0 t) = Some (PLit l)"
    if "2 * weight (binary_tokens 0 t) + 1 \<le> n" for n
  proof -
    have "0 < n" using that by arith
    then obtain k where n: "n = Suc k" by (cases n; auto)
    show ?thesis unfolding n by (rule read_literal_binary_pattern[OF expr valid])
  qed
  show ?thesis unfolding match_rendered_pattern_valid_def literal_pattern_form_def
    using display_eq binary_lexes[OF valid, of 0] binary_start[OF valid, of 0]
      binary_fuel[OF valid, of 0] safe read
    by (simp only: match_rendered_pattern.select_convs; blast)
qed

private lemma other_pattern_reader_cannot_make_literal:
  "other_pattern_reader tab k parse tokens \<noteq> Some (PLit l)"
proof -
  let ?p = "PLit l"
  have tail: "(generic_args k tab suffix \<bind> (\<lambda>(ts, tail).
             if ts = [] \<or> \<not> ty_starts (ty_sym ''::'') tail then None
             else map_option (PAssocUnit (source_path path) ts) (whole (take_name tab) (tl tail)))) \<noteq> Some ?p"
    for path suffix
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: if_splits prod.splits)
  show ?thesis unfolding other_pattern_reader_def
    by (auto simp: tail map_option_eq_Some Option.bind_eq_Some_conv comp_def Let_def
        split: prod.splits list.splits lexeme.splits delim.splits option.splits pat.splits)
qed

lemma read_literal_pattern_origin:
  assumes "read_pattern (Suc n) tab tokens = Some (PLit l)"
  shows "(\<exists>t. tokens = [t] \<and> read_lit t = Some l) \<or>
    (\<exists>ts. tokens = [Group Round ts] \<and> read_pattern n tab ts = Some (PLit l)) \<or>
    read_pattern_integer tokens = Some l"
proof -
  have no_range: "read_integer_range_pattern ts \<noteq> Some (PLit l)" for ts
    unfolding read_integer_range_pattern_def Let_def
    by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits list.splits if_splits)
  show ?thesis using assms
    apply (subst (asm) read_pattern.simps(2))
    apply (fold other_pattern_reader_def)
    by (auto simp: other_pattern_reader_cannot_make_literal no_range Let_def map_option_eq_Some comp_def
         ty_sym_def read_lit_def split: list.splits option.splits lexeme.splits lex_kind.splits delim.splits
         if_splits prod.splits del: read_pattern.simps)
qed

lemma source_literal_token_pattern:
  assumes read: "read_lit tok = Some l" and valid: "source_token_valid tab tok"
  obtains f where "match_rendered_pattern_valid tab f" "match_pattern_ast f = PLit l"
    "printed_token_names_known tab (match_pattern_tokens f)" "comma_pattern_piece f" "binder_pattern_form f"
proof -
  have prefix: "read_prefix (Suc 0) tab True [tok] = Some (expr_node (ELit l),[])"
    by (subst read_prefix.simps(2); simp add: read del: read_prefix.simps)
  have expr: "read_expr 2 tab True 0 [tok] = Some (expr_node (ELit l),[])"
    by (simp only: numeral_eq_Suc; simp add: prefix del: read_prefix.simps)
  have tokens: "list_all (source_token_valid tab) [tok]" using valid by simp
  obtain t where t: "binary_tree_valid tab t" "binary_ast t = expr_node (ELit l)"
      "printed_token_names_known tab (binary_tokens 0 t)"
    using read_expression_literal_form[OF expr tokens] by blast
  show thesis
    by (rule that[OF literal_pattern_valid[OF t(2,1)] _ _ literal_pattern_comma_piece[OF t(2)] literal_binder_edge[OF t(2,1)]];
         simp only: literal_pattern_form_def match_rendered_pattern.select_convs t(3))
qed

definition integer_pattern_magnitude where
  "integer_pattern_magnitude v tag =
    (case tag of None \<Rightarrow> Number (nat v) | Some t \<Rightarrow> TypedNumber (nat v) t)"

definition integer_pattern_tree where
  "integer_pattern_tree v tag =
    (if v < 0 then UnaryValue OpNeg (integer_pattern_magnitude (-v) tag) else integer_pattern_magnitude v tag)"

lemma integer_pattern_tree_tokens:
  "binary_tokens 0 (integer_pattern_tree v tag) = integer_endpoint_tokens (LInt v tag)"
  by (cases "v < 0"; cases tag; simp add: integer_pattern_tree_def integer_pattern_magnitude_def
    integer_endpoint_tokens_def integer_text_def optional_text_def unary_precedence_def Let_def del: decimal_text.simps)

lemma integer_pattern_tree_text:
  "binary_text 0 (integer_pattern_tree v tag) = literal_text (LInt v tag)"
  by (cases "v < 0"; cases tag; simp add: integer_pattern_tree_def integer_pattern_magnitude_def
    integer_text_def optional_text_def unary_precedence_def Let_def parenthesize_def del: decimal_text.simps)

private lemma integer_pattern_tree_valid:
  "binary_tree_valid tab (integer_pattern_tree v tag)"
  by (cases "v < 0"; cases tag; simp add: integer_pattern_tree_def integer_pattern_magnitude_def)

private lemma read_canonical_integral_pattern:
  "read_pattern (Suc n) tab (integer_endpoint_tokens (LInt v tag)) = Some (PLit (LInt v tag))"
proof -
  let ?lit = "LInt v tag"
  let ?ts = "integer_endpoint_tokens ?lit"
  have value_read: "read_pattern_integer ?ts = Some ?lit"
    by (rule read_printed_integer_endpoint; simp)
  show ?thesis
  proof (cases "v < 0")
    case True
    have sign: "?ts = [ty_sym ''-'',Atom LiteralTok (literal_text (LInt (-v) tag))]"
      using True by (simp add: integer_endpoint_tokens_def del: literal_text.simps)
    show ?thesis using value_read
      by (subst read_pattern.simps(2); simp add: sign ty_sym_def Let_def read_integer_range_pattern_def
        del: read_pattern.simps read_pattern_integer.simps literal_text.simps)
  next
    case False
    have nonnegative: "0 \<le> v" using False by simp
    have magnitude: "int (nat v) = v" using nonnegative by simp
    have token: "read_lit (Atom LiteralTok (literal_text ?lit)) = Some ?lit"
    proof (cases tag)
      case None
      have printed: "literal_text (LInt v None) = decimal_text (nat v)"
        using nonnegative by (simp add: integer_text_def optional_text_def del: decimal_text.simps)
      show ?thesis unfolding None printed using read_decimal[of "nat v"] magnitude by simp
    next
      case (Some ty)
      show ?thesis unfolding Some using read_printed_typed_decimal[of "nat v" ty] unfolding magnitude .
    qed
    have layout: "?ts = [Atom LiteralTok (literal_text ?lit)]"
      using False by (simp add: integer_endpoint_tokens_def del: literal_text.simps)
    show ?thesis unfolding layout using token
      by (subst read_pattern.simps(2); simp add: Let_def read_integer_range_pattern_def ty_sym_def
          del: read_pattern.simps literal_text.simps)
  qed
qed

lemma integer_literal_pattern_valid:
  "match_rendered_pattern_valid tab (literal_pattern_form (LInt v tag) (integer_pattern_tree v tag))"
proof -
  let ?t = "integer_pattern_tree v tag"
  let ?l = "LInt v tag"
  have display_eq: "pattern_text tab (PLit ?l) = binary_text 0 ?t"
    by (simp only: integer_pattern_tree_text pattern_text_def pattern_text_in.simps)
  have safe: "\<not> ty_starts (ty_sym ''|'') (binary_tokens 0 ?t)"
    "token_name ''if'' \<notin> set (binary_tokens 0 ?t)" "ty_sym ''=>'' \<notin> set (binary_tokens 0 ?t)"
    unfolding integer_pattern_tree_tokens integer_endpoint_tokens_def
    by (cases "v < 0"; simp add: ty_sym_def token_name_def del: literal_text.simps)+
  have read: "read_pattern n tab (binary_tokens 0 ?t) = Some (PLit ?l)"
    if "2 * weight (binary_tokens 0 ?t) + 1 \<le> n" for n
  proof -
    have "0 < n" using that by arith
    then obtain k where n: "n = Suc k" by (cases n; auto)
    show ?thesis unfolding n integer_pattern_tree_tokens by (rule read_canonical_integral_pattern)
  qed
  have valid: "binary_tree_valid tab ?t" by (rule integer_pattern_tree_valid)
  show ?thesis unfolding match_rendered_pattern_valid_def literal_pattern_form_def
    using display_eq binary_lexes[OF valid, of 0] binary_start[OF valid, of 0]
      binary_fuel[OF valid, of 0] safe read
    by (simp only: match_rendered_pattern.select_convs; blast)
qed

lemma integer_literal_pattern_names:
  "printed_token_names_known tab (match_pattern_tokens (literal_pattern_form (LInt v tag) (integer_pattern_tree v tag)))"
  unfolding literal_pattern_form_def match_rendered_pattern.select_convs integer_pattern_tree_tokens integer_endpoint_tokens_def
  by (cases "v < 0"; simp add: printed_token_names_known_def ty_sym_def del: literal_text.simps)

private lemma integer_pattern_comma_piece:
  "comma_pattern_piece (literal_pattern_form (LInt v tag) (integer_pattern_tree v tag))"
  unfolding comma_pattern_piece_def binder_separators_clear_def literal_pattern_form_def match_rendered_pattern.select_convs
    integer_pattern_tree_tokens integer_endpoint_tokens_def
  by (cases "v < 0"; auto intro!: flat_chunk_angle_opaque simp: flat_chunk_def ty_sym_def del: literal_text.simps)


private lemma integral_binder_edge:
  "binder_pattern_form (literal_pattern_form (LInt v tag) (integer_pattern_tree v tag))"
proof -
  let ?lit = "LInt v tag"
  have valid: "integer_endpoint ?lit" by simp
  obtain c cs where first: "literal_text ?lit = c # cs" "c \<noteq> CHR ''|''" "c \<noteq> CHR ''=''"
    by (rule first_range_endpoint[OF valid]; simp)
  have head: "binder_front (literal_text ?lit)" unfolding first(1)
    by (simp add: binder_front_def first(2,3))
  have colon: "opaque_angle_chunk (ty_sym '':'') 0 (integer_endpoint_tokens ?lit)"
    by (rule flat_chunk_angle_opaque; simp add: flat_chunk_def integer_endpoint_tokens_def ty_sym_def)
  have scan: "scans_at_binder_separator (range_endpoint_steps ?lit) (literal_text ?lit) (integer_endpoint_tokens ?lit)"
    unfolding scans_at_binder_separator_def
    by (intro allI impI; rule scan_pattern_range_endpoint[OF valid]; auto simp: range_boundary_def)
  have steps: "binary_steps 0 (integer_pattern_tree v tag) = range_endpoint_steps ?lit"
    by (cases "v < 0"; cases tag; simp add: integer_pattern_tree_def integer_pattern_magnitude_def unary_precedence_def Let_def)
  show ?thesis unfolding binder_pattern_form_def literal_pattern_form_def match_rendered_pattern.select_convs
    by (simp only: integer_pattern_tree_text integer_pattern_tree_tokens steps head colon scan simp_thms)
qed

private lemma integer_source_literal_form:
  assumes "read_pattern_integer tokens = Some l"
  shows "\<exists>f. match_rendered_pattern_valid tab f \<and> match_pattern_ast f = PLit l \<and>
       printed_token_names_known tab (match_pattern_tokens f) \<and> comma_pattern_piece f \<and> binder_pattern_form f"
proof -
  have "integer_endpoint l" using assms
    by (induction tokens rule: read_pattern_integer.induct;
        auto simp: map_option_eq_Some split: option.splits lit.splits prod.splits if_splits)
  then show ?thesis
  proof (cases l)
    case (LInt v tag)
    let ?f = "literal_pattern_form (LInt v tag) (integer_pattern_tree v tag)"
    show ?thesis unfolding LInt
      using integer_literal_pattern_valid[of tab v tag] integer_literal_pattern_names[of tab v tag] integer_pattern_comma_piece[of v tag] integral_binder_edge[of v tag]
      by (intro exI[of _ ?f]; simp add: literal_pattern_form_def)
  next
    case (LByte b)
    have ast: "binary_ast (ByteValue b) = expr_node (ELit (LByte b))" by simp
    have valid: "binary_tree_valid tab (ByteValue b)" by simp
    let ?f = "literal_pattern_form (LByte b) (ByteValue b)"
    show ?thesis unfolding LByte using literal_pattern_valid[OF ast valid] literal_pattern_comma_piece[OF ast] literal_binder_edge[OF ast valid]
      by (intro exI[of _ ?f]; simp add: literal_pattern_form_def printed_token_names_known_def)
  qed simp_all
qed

lemma read_source_literal_pattern:
  assumes "read_pattern n tab tokens = Some (PLit l)" and "list_all (source_token_valid tab) tokens"
  shows "\<exists>f. match_rendered_pattern_valid tab f \<and> match_pattern_ast f = PLit l \<and>
      printed_token_names_known tab (match_pattern_tokens f) \<and> comma_pattern_piece f \<and> binder_pattern_form f"
  using assms
proof (induction n arbitrary: tokens)
  case 0
  then show ?case by simp
next
  case (Suc n)
  from read_literal_pattern_origin[OF Suc.prems(1)] consider
    (Single) t where "tokens = [t]" "read_lit t = Some l"
  | (Grouped) ts where "tokens = [Group Round ts]" "read_pattern n tab ts = Some (PLit l)"
  | (Numeric) "read_pattern_integer tokens = Some l" by blast
  then show ?case
  proof cases
    case (Single t)
    have well_formed: "source_token_valid tab t" using Suc.prems(2) unfolding Single(1) by simp
    show ?thesis using source_literal_token_pattern[OF Single(2) well_formed] by blast
  next
    case (Grouped ts)
    have source: "list_all (source_token_valid tab) ts"
      using Suc.prems(2) unfolding Grouped(1) by (simp add: source_token_valid_def list_all_iff)
    show ?thesis by (rule Suc.IH[OF Grouped(2) source])
  next
    case Numeric
    show ?thesis by (rule integer_source_literal_form[OF Numeric])
  qed
qed
end

end
