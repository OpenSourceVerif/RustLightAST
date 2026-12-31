theory Roundtrip_Postfix_Tails
  imports Roundtrip_Cast_Tails
begin

context begin

lemma call_suffix_step:
  assumes prec: "p \<le> postfix_precedence"
    and args: "whole (delimited_list (Suc (length body)) (read_expr n tab True 0)) body = Some values"
  shows "read_suffix (Suc n) tab records p lhs (Group Round body # rest) =
    read_suffix n tab records p (expr_node (call_node tab lhs values)) rest"
  using prec args
  by (subst read_suffix.simps(2); simp add: Let_def del: read_suffix.simps read_expr.simps)

lemma index_suffix_step:
  assumes prec: "p \<le> postfix_precedence"
    and arg: "whole (read_expr n tab True 0) body = Some value"
  shows "read_suffix (Suc n) tab records p lhs (Group Square body # rest) =
    read_suffix n tab records p (expr_node (EIndex lhs value)) rest"
  using prec arg
  by (subst read_suffix.simps(2); simp add: Let_def del: read_suffix.simps read_expr.simps)

lemma tuple_projection_suffix_step:
  assumes prec: "p \<le> postfix_precedence"
    and member: "member_of tab tok = Some (TupleIdx i)" and recv: "tuple_index_receiver lhs"
  shows "read_suffix (Suc n) tab records p lhs (ty_sym ''.'' # tok # rest) =
    read_suffix n tab records p (expr_node (EField lhs (TupleIdx i))) rest"
  using prec member recv
  by (subst read_suffix.simps(2); simp add: Let_def ty_sym_def del: read_suffix.simps read_expr.simps)

lemma named_dot_suffix_step:
  assumes prec: "p \<le> postfix_precedence" and member: "member_of tab tok = Some (NamedField name)"
  shows "read_suffix (Suc n) tab records p lhs (ty_sym ''.'' # tok # rest) =
    (generic_args (ty_fuel (ty_sym ''.'' # tok # rest)) tab rest \<bind> (\<lambda>(tys,after).
      case after of Group Round body # more \<Rightarrow>
        whole (delimited_list (Suc (length body)) (read_expr n tab True 0)) body \<bind> (\<lambda>values.
          read_suffix n tab records p (expr_node (EMethod lhs name tys values None)) more)
      | _ \<Rightarrow> if tys = [] then
         read_suffix n tab records p (expr_node (EField lhs (NamedField name))) after else None))"
  using prec member
  by (subst read_suffix.simps(2); simp add: Let_def ty_sym_def del: read_suffix.simps read_expr.simps)

lemma method_suffix_step:
  assumes prec: "p \<le> postfix_precedence" and member: "member_of tab tok = Some (NamedField name)"
    and types: "generic_args (ty_fuel (ty_sym ''.'' # tok # rest)) tab rest = Some (tys,Group Round body # more)"
    and args: "whole (delimited_list (Suc (length body)) (read_expr n tab True 0)) body = Some values"
  shows "read_suffix (Suc n) tab records p lhs (ty_sym ''.'' # tok # rest) =
    read_suffix n tab records p (expr_node (EMethod lhs name tys values None)) more"
  unfolding named_dot_suffix_step[OF prec member] types
  by (simp only: args Option.bind.simps prod.case list.case lexeme.case delim.case)

lemma named_field_suffix_step:
  assumes prec: "p \<le> postfix_precedence" and member: "member_of tab tok = Some (NamedField name)"
    and args: "generic_args (ty_fuel (ty_sym ''.'' # tok # after)) tab after = Some ([],after)"
    and field: "\<And>body more. after \<noteq> Group Round body # more"
  shows "read_suffix (Suc n) tab records p lhs (ty_sym ''.'' # tok # after) =
    read_suffix n tab records p (expr_node (EField lhs (NamedField name))) after"
  unfolding named_dot_suffix_step[OF prec member] args
  using field by (cases after; auto split: lexeme.splits delim.splits)

lemma read_binary_receiver:
  assumes valid: "binary_tree_valid tab e"
    and budget: "4 * weight (binary_tokens postfix_precedence e) \<le> n"
    and after: "postfix_prefix_boundary rest"
  shows "read_prefix n tab True (binary_tokens postfix_precedence e @ rest) = Some (binary_ast e,rest)"
proof -
  have prec: "unary_precedence < postfix_precedence" by (simp add: unary_precedence_def postfix_precedence_def)
  have "infix_strength op < postfix_precedence" for op
  proof (cases op)
    case (OrdinaryInfix b)
    then show ?thesis by (cases b; simp add: postfix_precedence_def)
  next
    case (AssignmentInfix b)
    then show ?thesis by (simp add: postfix_precedence_def)
  qed
  then have spine: "binary_spine postfix_precedence e = []" by (cases e; simp)
  have shape: "binary_tokens postfix_precedence e = prefix_tokens postfix_precedence e"
    "first_ast postfix_precedence e = binary_ast e"
    using tokens_split[of postfix_precedence e] ast_split[of e postfix_precedence] spine by simp_all
  have head: "prefix_ready tab postfix_precedence e" using binary_parses[OF valid] by blast
  have edge: "expression_prefix_boundary postfix_precedence rest"
    using prec after by (simp add: expression_prefix_boundary_def)
  show ?thesis using head budget edge unfolding prefix_ready_def shape by blast
qed

lemma binary_receiver_is_nonblock:
  assumes valid: "binary_tree_valid tab e"
  shows "\<not> starts_block_expression (binary_tokens postfix_precedence e @ after)"
proof (cases e)
  case (PathValue path)
  have path: "expression_path_valid tab path" using valid by (simp add: PathValue)
  show ?thesis
  proof (cases path)
    case (RelativeExpressionPath head more)
    have name: "ty_ident (fst head)"
      using path by (cases head; simp add: RelativeExpressionPath expression_path_valid_def written_path_names_def)
    then show ?thesis by (simp add: RelativeExpressionPath PathValue ty_ident_def)
  next
    case (AbsoluteExpressionPath root head more)
    then show ?thesis by (simp add: PathValue ty_sym_def)
  qed
next
  case (InfixValue op l r)
  have "infix_strength op < postfix_precedence"
  proof (cases op)
    case (OrdinaryInfix b)
    then show ?thesis by (cases b; simp add: postfix_precedence_def)
  next
    case (AssignmentInfix b)
    then show ?thesis by (simp add: postfix_precedence_def)
  qed
  then show ?thesis by (simp add: InfixValue)
qed (use valid in \<open>auto simp: unary_precedence_def postfix_precedence_def ty_ident_def token_name_def
      ty_sym_def Let_def borrow_mode_tokens_def panic_value_tokens_def split: if_splits\<close>)

private lemma printed_binary_piece:
  assumes valid: "binary_tree_valid tab e"
    and boundary: "\<And>c. c = CHR '','' \<or> c = ending \<Longrightarrow>
      c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  shows "piece_valid_before ending (binary_steps 0) (binary_text 0) (binary_tokens 0) e"
proof -
  have "lexes_piece_before ending (binary_steps 0 e) (binary_text 0 e) (binary_tokens 0 e)"
    unfolding lexes_piece_before_def
    by (intro allI impI; rule scans[OF binary_lexes[OF valid] boundary])
  then show ?thesis using binary_start[OF valid, of 0] unfolding piece_valid_before_def by blast
qed

private lemma scan_path_receiver:
  assumes path: "expression_path_valid tab p" and sep: "c = CHR ''.'' \<or> c = CHR ''['' \<or> c = CHR ''(''"
  shows "lx_scan (expression_path_steps p + n) (expression_path_text p @ c # rest) a st =
     lx_scan n (c # rest) (rev (expression_path_tokens p) @ a) st"
proof -
  have edge: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or>
    c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''['' \<or> c = CHR ''.''"
    using sep by blast
  show ?thesis
  proof (cases p)
    case (RelativeExpressionPath h ts)
    have valid: "list_all (\<lambda>x. printed_identifier (fst x)) (h # ts)"
      using path unfolding RelativeExpressionPath expression_path_valid_def by simp
    show ?thesis unfolding RelativeExpressionPath named_expression_path.simps
      plain_type_steps.simps plain_type_text.simps plain_type_tokens.simps
      by (rule scan_relative_path_before_postfix[OF valid edge])
  next
    case (AbsoluteExpressionPath r h ts)
    have valid: "list_all (\<lambda>x. printed_identifier (fst x)) (h # ts)"
      using path unfolding AbsoluteExpressionPath expression_path_valid_def by simp
    show ?thesis unfolding AbsoluteExpressionPath named_expression_path.simps
      plain_type_steps.simps plain_type_text.simps plain_type_tokens.simps
      using scan_absolute_path_before_postfix[OF valid edge, of n rest a st] by simp
  qed
qed

lemma scan_binary_receiver:
  assumes valid: "binary_tree_valid tab e" and boundary: "c = CHR ''.'' \<or> c = CHR ''['' \<or> c = CHR ''(''"
  shows "lx_scan (binary_steps postfix_precedence e + n) (binary_text postfix_precedence e @ c # rest) a st =
    lx_scan n (c # rest) (rev (binary_tokens postfix_precedence e) @ a) st"
proof -
  have edge: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or>
    c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''['' \<or> c = CHR ''.''"
    using boundary by blast
  have nonname: "\<not> lx_name_char c"
    using boundary by (auto simp: lx_name_char_def lx_name_start_def lx_digit_def)
  have nonstart: "\<not> lx_name_start c" using nonname by (auto simp: lx_name_char_def)
  show ?thesis
  proof (cases e)
    case (Number d)
    show ?thesis unfolding Number using scan_decimal_before_postfix[OF edge, of n d rest a st]
      by (simp del: decimal_text.simps)
  next
    case (TypedNumber d t)
    show ?thesis unfolding TypedNumber using scan_printed_typed_decimal[OF nonname, of n d t rest a st]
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
    show ?thesis unfolding BooleanValue
      using scan_identifier_before_postfix[OF words(1) edge, of n rest a st]
        scan_identifier_before_postfix[OF words(2) edge, of n rest a st]
      by (cases b; simp)
  next
    case (Variable name i)
    have name: "printed_identifier name" using valid unfolding Variable by simp
    show ?thesis unfolding Variable using scan_identifier_before_postfix[OF name edge, of n rest a st] by simp
  next
    case (PathValue p)
    have path: "expression_path_valid tab p" using valid unfolding PathValue by simp
    show ?thesis unfolding PathValue using scan_path_receiver[OF path boundary, of n rest a st] by simp
  next
    case (PanicValue m)
    have m: "panic_literal_valid m" using valid unfolding PanicValue by simp
    show ?thesis unfolding PanicValue using scan_printed_panic[OF m, of n "c # rest" a st] by simp
  next
    case (TupleValues es)
    have pieces: "list_all (piece_valid (binary_steps 0) (binary_text 0) (binary_tokens 0)) es"
      using valid[unfolded TupleValues] by (auto simp: list_all_iff intro: printed_binary_piece)
    show ?thesis unfolding TupleValues
      using scans_closed_piece_at[OF scan_tuple_closed_piece[OF pieces], of n c rest a st]
      by simp
  next
    case (ArrayValues es)
    have pieces: "list_all (piece_valid_before (CHR '']'') (binary_steps 0) (binary_text 0) (binary_tokens 0)) es"
      using valid[unfolded ArrayValues] by (auto simp: list_all_iff intro: printed_binary_piece)
    show ?thesis unfolding ArrayValues
      using scans_closed_piece_at[OF scan_array_closed_piece[OF pieces], of n c rest a st]
      by (simp only: binary_steps.simps binary_text.simps binary_tokens.simps tuple_count_map)
  next
    case (UnaryValue op entry)
    show ?thesis unfolding UnaryValue
      using scans_closed_piece_at[OF scan_round_closed_piece[OF binary_lexes[OF valid, of 0]], of n c rest a st]
      by (simp add: UnaryValue unary_precedence_def postfix_precedence_def parenthesize_def parens_def enclosure_def)
  next
    case (BorrowValue mode entry)
    show ?thesis unfolding BorrowValue
      using scans_closed_piece_at[OF scan_round_closed_piece[OF binary_lexes[OF valid, of 0]], of n c rest a st]
      by (simp add: BorrowValue unary_precedence_def postfix_precedence_def parenthesize_def parens_def enclosure_def Let_def)
  next
    case (InfixValue op l r)
    have high: "infix_strength op < postfix_precedence"
    proof (cases op)
      case (OrdinaryInfix b)
      then show ?thesis by (cases b; simp add: postfix_precedence_def)
    next
      case (AssignmentInfix b)
      then show ?thesis by (simp add: postfix_precedence_def)
    qed
    show ?thesis unfolding InfixValue
      using scans_closed_piece_at[OF scan_round_closed_piece[OF binary_lexes[OF valid, of 0]], of n c rest a st] high
        infix_binding[of op]
      by (simp add: InfixValue parenthesize_def parens_def enclosure_def Let_def)
  qed
qed

lemma binary_receiver_tail_tokens:
  assumes valid: "binary_tree_valid tab e"
  shows "expression_tail_tokens (binary_tokens postfix_precedence e @ tail)"
proof -
  have shape: "binary_tokens postfix_precedence e \<noteq> []" by simp
  have "hd (binary_tokens postfix_precedence e) \<notin>
      {ty_sym '';'', Atom NameTok ''let'', Atom NameTok ''return'', Atom NameTok ''break'',
        Atom NameTok ''continue'', Atom NameTok ''fn''}"
    using valid
  proof (cases e)
    case (InfixValue op l r)
    have "infix_strength op < postfix_precedence"
      using infix_below_cast[of op] by (simp add: cast_precedence_def postfix_precedence_def)
    then show ?thesis by (simp add: InfixValue ty_sym_def)
  next
    case (PathValue p)
    have path: "expression_path_valid tab p" using valid unfolding PathValue by simp
    show ?thesis
    proof (cases p)
      case (RelativeExpressionPath name more)
      have name: "ty_ident (fst name)"
        using path by (cases name; simp add: RelativeExpressionPath expression_path_valid_def written_path_names_def)
      then show ?thesis using PathValue RelativeExpressionPath by (simp add: ty_ident_def ty_sym_def)
    next
      case (AbsoluteExpressionPath r name more)
      then show ?thesis by (simp add: PathValue ty_sym_def)
    qed
  qed (auto simp: ty_ident_def token_name_def ty_sym_def Let_def borrow_mode_tokens_def panic_value_tokens_def split: if_splits)
  then show ?thesis using shape unfolding expression_tail_tokens_def by (cases "binary_tokens postfix_precedence e"; simp)
qed


end

end
