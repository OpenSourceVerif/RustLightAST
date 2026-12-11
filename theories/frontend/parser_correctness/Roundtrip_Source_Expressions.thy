theory Roundtrip_Source_Expressions
  imports Roundtrip_Binary_Expressions Roundtrip_Source_Tokens
begin

context begin

fun prefix_expression_kind where
  "prefix_expression_kind (EBinOp _ _ _) = False"
| "prefix_expression_kind (ECast _ _) = False"
| "prefix_expression_kind (EField _ _) = False"
| "prefix_expression_kind (EIndex _ _) = False"
| "prefix_expression_kind (ECall _ _ _) = False"
| "prefix_expression_kind (EMethod _ _ _ _ _) = False"
| "prefix_expression_kind (EIdentity _ _ _) = False"
| "prefix_expression_kind (EBoxNew _ _) = False"
| "prefix_expression_kind (ERcNew _ _) = False"
| "prefix_expression_kind (EAssign _ _) = False"
| "prefix_expression_kind (EAssignOp _ _ _) = False"
| "prefix_expression_kind _ = True"

fun prefix_expression where
  "prefix_expression (Expr node _) = prefix_expression_kind node"

private lemma call_kind_is_suffix:
  "\<not> prefix_expression (expr_node (call_node tab lhs args))"
  unfolding call_node_def expr_node_def
  by (cases lhs; auto simp: Let_def split: ekind.splits list.splits if_splits)

lemma read_suffix_prefix_expression:
  assumes "read_suffix n tab records p lhs tokens = Some (e,rest)" "prefix_expression e"
  shows "lhs = e \<and> tokens = rest"
  using assms
proof (induction n arbitrary: lhs tokens)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have stop: "read_suffix n tab records p step ts \<noteq> Some (e,rest)" if "\<not> prefix_expression step" for step ts
  proof
    assume "read_suffix n tab records p step ts = Some (e,rest)"
    then have "step = e" using Suc.IH Suc.prems(2) by blast
    with that Suc.prems(2) show False by simp
  qed
  show ?case
  proof (cases tokens)
    case Nil
    then show ?thesis using Suc.prems(1) by (subst (asm) read_suffix.simps(2); simp_all)
  next
    case (Cons x tail)
    show ?thesis
    proof (cases x)
      case (Group d body)
      have calls: "read_suffix n tab records p (expr_node (call_node tab lhs xs)) tail \<noteq> Some (e,rest)" for xs
        by (rule stop[OF call_kind_is_suffix])
      have index: "read_suffix n tab records p (expr_node (EIndex lhs y)) tail \<noteq> Some (e,rest)" for y
        by (rule stop; simp add: expr_node_def)
      show ?thesis using Suc.prems(1) unfolding Cons Group
        apply (subst (asm) read_suffix.simps(2))
        by (cases d; auto simp: Let_def Option.bind_eq_Some_conv calls index split: if_splits)
    next
      case (Atom kind word)
      have cast: "read_suffix n tab records p (expr_node (ECast lhs t)) remaining \<noteq> Some (e,rest)" for t remaining
        by (rule stop; simp add: expr_node_def)
      have field: "read_suffix n tab records p (expr_node (EField lhs f)) remaining \<noteq> Some (e,rest)" for f remaining
        by (rule stop; simp add: expr_node_def)
      have method: "read_suffix n tab records p (expr_node (EMethod lhs m tys actual_args None)) remaining \<noteq> Some (e,rest)"
        for m tys actual_args remaining by (rule stop; simp add: expr_node_def)
      have assign: "read_suffix n tab records p (expr_node (EAssign lhs y)) remaining \<noteq> Some (e,rest)" for y remaining
        by (rule stop; simp add: expr_node_def)
      have assign_op: "read_suffix n tab records p (expr_node (EAssignOp op lhs y)) remaining \<noteq> Some (e,rest)" for op y remaining
        by (rule stop; simp add: expr_node_def)
      have infix_op: "read_suffix n tab records p (expr_node (EBinOp op lhs y)) remaining \<noteq> Some (e,rest)" for op y remaining
        by (rule stop; simp add: expr_node_def)
      show ?thesis using Suc.prems(1) unfolding Cons Atom
        apply (subst (asm) read_suffix.simps(2))
        by (cases kind; auto simp: Let_def Option.bind_eq_Some_conv cast field method assign assign_op infix_op split:
            if_splits option.splits list.splits member.splits prod.splits lexeme.splits delim.splits)
    qed
  qed
qed

lemma decode_integer_nonnegative:
  "decode_integer s = Some (v,suffix) \<Longrightarrow> 0 \<le> v"
  by (auto simp: decode_integer_def Let_def map_option_eq_Some split: prod.splits if_splits)

private lemma read_literal_text_int:
  assumes "read_literal_text s = Some (LInt v suffix)"
  shows "decode_integer s = Some (v,suffix)"
proof -
  have other: "string_lit bytes chars \<noteq> LInt v suffix" for bytes chars
    by (cases bytes; simp add: string_lit_def)
  let ?bytes = "take 1 s = ''b''"
  let ?quoted = "if ?bytes then tl s else s"
  obtain q body where q: "?quoted = q # body" using assms
    by (cases ?quoted; simp add: read_literal_text_def Let_def del: take_Suc)
  have quoted: "q \<noteq> CHR 0x22 \<and> q \<noteq> CHR 0x27"
  proof (rule ccontr)
    assume "\<not> (q \<noteq> CHR 0x22 \<and> q \<noteq> CHR 0x27)"
    then have given: "q = CHR 0x22 \<or> q = CHR 0x27" by simp
    from given assms show False unfolding read_literal_text_def Let_def q list.case
      apply (simp only: if_True Option.bind_eq_Some_conv)
      apply (elim exE conjE)
      subgoal for chars
        by (cases ?bytes; cases chars; cases "tl chars";
            auto simp: other map_option_eq_Some split: if_splits)
      done
  qed
  show ?thesis using assms unfolding read_literal_text_def Let_def q list.case
    using quoted by (auto simp: other map_option_eq_Some split: if_splits prod.splits)
qed

lemma read_literal_int_nonnegative:
  assumes "read_lit tok = Some (LInt v suffix)"
  shows "0 \<le> v"
proof -
  obtain word where "tok = Atom LiteralTok word" using assms
    by (cases tok; auto simp: read_lit_def split: delim.splits list.splits lex_kind.splits if_splits)
  with assms have "read_literal_text word = Some (LInt v suffix)" by (simp add: read_lit_def)
  then have "decode_integer word = Some (v,suffix)" by (rule read_literal_text_int)
  then show ?thesis by (rule decode_integer_nonnegative)
qed


private lemma make_path_not_literal [simp]:
  "make_path_expr tab path tys \<noteq> expr_node (ELit l)"
  by (cases path; auto simp: make_path_expr_def expr_node_def split: list.splits)

private lemma panic_not_literal:
  "parse_panic args \<noteq> Some (ELit l)"
  by (cases args; auto simp: parse_panic_def split: list.splits lexeme.splits lex_kind.splits option.splits lit.splits)

private lemma closure_not_literal:
  "read_closure n tab parser moved ts \<noteq> Some (expr_node (ELit l), rest)"
  unfolding read_closure_def
  by (auto simp: Option.bind_eq_Some_conv expr_node_def split: prod.splits)

private lemma trait_call_not_literal:
  "read_trait_call n tab parser ts \<noteq> Some (expr_node (ELit l), rest)"
  unfolding read_trait_call_def
  by (auto simp: Option.bind_eq_Some_conv expr_node_def map_option_eq_Some split:
       prod.splits list.splits lexeme.splits delim.splits)

private lemma round_args_literal:
  assumes "whole (delimited_list (Suc (length body)) reader) body = Some [e]"
  obtains remaining where "reader body = Some (e,remaining)"
proof (cases body)
  case Nil
  with assms show ?thesis by (simp add: whole_def)
next
  case (Cons tok tail)
  from assms have parsed: "delimited_list (Suc (length body)) reader body = Some ([e],[])"
    by (auto simp: whole_def split: option.splits prod.splits if_splits list.splits)
  obtain actual remaining where got: "reader body = Some (actual,remaining)"
    using parsed unfolding Cons by (auto simp: Option.bind_eq_Some_conv)
  have "actual = e"
    using parsed unfolding Cons
    by (auto simp: got[unfolded Cons] map_option_eq_Some split: prod.splits if_splits)
  with got show ?thesis by (intro that[of remaining]; simp)
qed

private lemma if_condition_not_literal:
  assumes "read_if_condition n tab c strong ts = Some (branch,tail)"
  shows "branch yes alt \<noteq> ELit l"
  using assms unfolding read_if_condition_def Let_def
  by (auto simp: map_option_eq_Some apfst_def split: if_splits option.splits prod.splits)

lemma read_prefix_literal_origin:
  assumes read: "read_prefix (Suc k) tab records tokens = Some (expr_node (ELit l),rest)"
  obtains tok where "tokens = tok # rest" "read_lit tok = Some l"
        | body tail where "tokens = Group Round body # rest"
            "read_expr k tab True 0 body = Some (expr_node (ELit l),tail)"
proof -
  obtain tok following where shape: "tokens = tok # following"
    using read by (cases tokens; simp)
  show ?thesis
  proof (cases "read_lit tok")
    case (Some u)
    have same: "u = l \<and> following = rest" using read unfolding shape
      by (subst (asm) read_prefix.simps(2); simp add: Some expr_node_def del: read_prefix.simps)
    show ?thesis by (rule that(1)[of tok]; use shape Some same in simp_all)
  next
    case None
    let ?p = "read_expr k tab True 0"
    let ?pv = "\<lambda>xs. do {
           (p, more) \<leftarrow> read_path tab xs;
           (tys, rem) \<leftarrow> generic_args (ty_fuel tokens) tab more;
           if tys \<noteq> [] \<and> ty_starts (ty_sym ''::'') rem then
             map_option (\<lambda>(n, tail). (expr_node (EAssocPath (source_path p) tys n), tail)) (take_name tab (tl rem))
           else case rem of Group Curly fields # tail \<Rightarrow>
             (if records then map_option (\<lambda>fs. (expr_node (EStruct (source_path p) tys fs), tail))
                 (whole (delimited_list (Suc (length fields)) (field_expr tab ?p)) fields)
              else Some (make_path_expr tab p tys, rem))
           | _ \<Rightarrow> Some (make_path_expr tab p tys, rem)
         }"
    have path: "?pv xs \<noteq> Some (expr_node (ELit l),rest)" for xs
      by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some expr_node_def
           make_path_expr_def split: prod.splits list.splits if_splits lexeme.splits delim.splits)
    show ?thesis
    proof (cases tok)
      case (Group d body)
      have "d = Round"
        using read unfolding shape Group
        apply (subst (asm) read_prefix.simps(2))
        using None[unfolded Group]
        by (cases d; auto simp: Let_def expr_node_def map_option_eq_Some del: read_prefix.simps)
      with Group have round: "tok = Group Round body" by simp
      let ?all = "whole (delimited_list (Suc (length body)) ?p) body"
      obtain es where es: "?all = Some es" and result:
         "(case es of [x] \<Rightarrow> Some ((if body \<noteq> [] \<and> last body = ty_sym '',''
                                  then expr_node (ETuple [x]) else x), following)
                  | _ \<Rightarrow> Some (expr_node (ETuple es), following)) = Some (expr_node (ELit l),rest)"
        using read unfolding shape round
        apply (subst (asm) read_prefix.simps(2))
        using None[unfolded round]
        by (auto simp only: Let_def list.case lexeme.case delim.case option.case Option.bind_eq_Some_conv)
      obtain x where x: "es = [x]" "x = expr_node (ELit l)" "following = rest"
        using result by (cases es; auto simp: expr_node_def split: list.splits if_splits)
      obtain tail where same: "?p body = Some (expr_node (ELit l),tail)"
        by (rule round_args_literal[OF es[unfolded x(1) x(2)]])
      show ?thesis by (rule that(2)[OF _ same]; simp only: shape round x)
    next
      case (Atom kind word)
      have no_macro: "map_option (\<lambda>e. (expr_node e, tail)) (parse_panic args) \<noteq> Some (expr_node (ELit l),rest)"
        for args tail
        using panic_not_literal[of args l] by (auto simp: map_option_eq_Some expr_node_def)
      have node_eq: "expr_node u = expr_node v \<longleftrightarrow> u = v" for u v
        by (simp add: expr_node_def)
      note path_stop = path[of "Atom kind word # following", unfolded shape Atom]
      have nothing: "False"
        using read unfolding shape Atom
        apply (subst (asm) read_prefix.simps(2))
        apply (simp only: Let_def list.case lexeme.case option.case None[unfolded Atom])
        apply (cases kind; simp only: lex_kind.case)
        by (auto simp: closure_not_literal trait_call_not_literal no_macro path_stop
            Option.bind_eq_Some_conv map_option_eq_Some node_eq comp_def panic_not_literal
            dest: if_condition_not_literal
            split: if_splits list.splits prod.splits option.splits lexeme.splits delim.splits)
      then show ?thesis by simp
    qed
  qed
qed


private lemma read_bool_head:
  assumes "read_lit tok = Some (LBool b)"
  shows "tok = Atom NameTok (if b then ''true'' else ''false'')"
proof -
  have not_bool: "read_literal_text s \<noteq> Some (LBool b)" for s
  proof -
    have wrong: "string_lit bytes chars \<noteq> LBool b" for bytes chars
      by (cases bytes; simp add: string_lit_def)
    have bytes: "(case chars of [c] \<Rightarrow> Some (LByte (byte_of_char c)) | _ \<Rightarrow> None)
        \<noteq> Some (LBool b)" for chars
      by (cases chars; simp split: list.splits)
    show ?thesis unfolding read_literal_text_def Let_def
      by (auto simp: wrong bytes Option.bind_eq_Some_conv map_option_eq_Some split:
           if_splits list.splits prod.splits; metis bytes)
  qed
  show ?thesis using assms by (cases tok; auto simp: read_lit_def not_bool split:
        delim.splits lex_kind.splits list.splits if_splits)
qed

private lemma literal_reader_form:
  assumes read: "read_lit tok = Some l" and source: "source_token_valid tab tok"
  shows "\<exists>t. binary_tree_valid tab t \<and> binary_ast t = expr_node (ELit l) \<and>
    printed_token_names_known tab (binary_tokens 0 t)"
proof (cases l)
  case LUnit
  then show ?thesis
    by (intro exI[of _ UnitValue]; simp add: printed_token_names_known_def)
next
  case (LBool b)
  have token: "tok = Atom NameTok (if b then ''true'' else ''false'')" by (rule read_bool_head[OF read[unfolded LBool]])
  show ?thesis using source unfolding LBool token
    by (intro exI[of _ "BooleanValue b"]; cases b; simp add:
         source_token_valid_def printed_token_names_known_def)
next
  case (LInt n suffix)
  have natural: "0 \<le> n" using read_literal_int_nonnegative[OF read[unfolded LInt]] .
  show ?thesis
  proof (cases suffix)
    case None
    show ?thesis
      by (intro exI[of _ "Number (nat n)"]; simp add: LInt None
          printed_token_names_known_def natural)
  next
    case (Some ty)
    show ?thesis
      by (intro exI[of _ "TypedNumber (nat n) ty"]; simp add: LInt Some
          printed_token_names_known_def natural)
  qed
next
  case (LStr bs)
  then show ?thesis
    by (intro exI[of _ "StringValue bs"]; simp add:
        printed_token_names_known_def)
next
  case (LChar n)
  have scalar: "unicode_scalar n" by (rule read_character_literal_is_scalar[OF read[unfolded LChar]])
  show ?thesis unfolding LChar
    by (intro exI[of _ "CharValue n"]; simp add: scalar printed_token_names_known_def)
next
  case (LByte b)
  then show ?thesis
    by (intro exI[of _ "ByteValue b"]; simp add: printed_token_names_known_def)
next
  case (LByteStr bs)
  then show ?thesis
    by (intro exI[of _ "ByteStringValue bs"]; simp add:
        printed_token_names_known_def)
qed

lemma read_expression_literal_form:
  assumes read: "read_expr n tab records p tokens = Some (expr_node (ELit l),rest)"
    and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>t. binary_tree_valid tab t \<and> binary_ast t = expr_node (ELit l) \<and>
    printed_token_names_known tab (binary_tokens 0 t) \<and> list_all (source_token_valid tab) rest"
  using read source
proof (induction n arbitrary: records p tokens rest rule: less_induct)
  case (less n)
  obtain fuel where n: "n = Suc fuel" using less.prems(1) by (cases n; auto)
  obtain head tail where prefix: "read_prefix fuel tab records tokens = Some (head,tail)"
    and suffix: "read_suffix fuel tab records p head tail = Some (expr_node (ELit l),rest)"
    using less.prems(1) unfolding n by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have "prefix_expression (expr_node (ELit l))" by (simp add: expr_node_def)
  from read_suffix_prefix_expression[OF suffix this] have prefix:
    "read_prefix fuel tab records tokens = Some (expr_node (ELit l),rest)"
    using prefix by simp
  obtain k where fuel: "fuel = Suc k" using prefix by (cases fuel; auto)
  from prefix[unfolded fuel] show ?case
  proof (rule read_prefix_literal_origin)
    fix tok
    assume tokens: "tokens = tok # rest" and read: "read_lit tok = Some l"
    have tok: "source_token_valid tab tok" and rest: "list_all (source_token_valid tab) rest"
      using less.prems(2) unfolding tokens by simp_all
    show ?thesis using literal_reader_form[OF read tok] rest by blast
  next
    fix body tail
    assume tokens: "tokens = Group Round body # rest"
      and read: "read_expr k tab True 0 body = Some (expr_node (ELit l),tail)"
    have body: "list_all (source_token_valid tab) body" and rest: "list_all (source_token_valid tab) rest"
      using less.prems(2) unfolding tokens by (simp_all add: source_token_valid_def list_all_iff)
    have size: "k < n" by (simp add: n fuel)
    obtain a where "binary_tree_valid tab a" "binary_ast a = expr_node (ELit l)"
      "printed_token_names_known tab (binary_tokens 0 a)"
      using less.IH[OF size read body] by blast
    then show ?thesis using rest by blast
  qed
qed

end

end
