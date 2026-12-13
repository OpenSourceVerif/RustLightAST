theory Roundtrip_Expression_Suffixes
  imports Roundtrip_Expression_Atoms
begin

context begin

lemma read_argument_images:
  assumes read: "whole (delimited_list count (read_expr n tab True 0)) ts = Some args"
    and source: "list_all (source_token_valid tab) ts"
    and child: "\<And>tokens e rest. read_expr n tab True 0 tokens = Some (e,rest) \<Longrightarrow>
         list_all (source_token_valid tab) tokens \<Longrightarrow>
         expression_image tab e \<and> list_all (source_token_valid tab) rest"
  shows "\<exists>fs. list_all (argument_image tab) fs \<and> map argument_ast fs = args"
proof (rule read_complete_delimited_source_images[where supported="\<lambda>_. True", OF read source])
  show "list_all (\<lambda>_. True) args" by (simp add: list_all_iff)
next
  fix tokens e rest
  assume parsed: "read_expr n tab True 0 tokens = Some (e,rest)" and "True"
    and valid: "list_all (source_token_valid tab) tokens"
  have image: "expression_image tab e" and tail: "list_all (source_token_valid tab) rest"
    using child[OF parsed valid] by simp_all
  obtain f where form: "source_argument_form tab f e" by (rule expression_image_argument[OF image])
  show "\<exists>f. argument_image tab f \<and> argument_ast f = e \<and> list_all (source_token_valid tab) rest"
    using tail form unfolding argument_image_def source_argument_form_def by blast
qed

private lemma direct_call_layout:
  assumes valid: "list_all (argument_image tab) fs" and direct: "direct_call_receiver x"
    and prec: "p \<le> postfix_precedence"
  shows "expression_text tab p (expr_node (call_node tab x (map argument_ast fs))) =
      expression_text tab postfix_precedence x @ operation_text (CallArguments fs)"
proof (cases "call_node tab x (map argument_ast fs) = ECall x [] (map argument_ast fs)")
  case True
  have op: "operation_valid tab (CallArguments fs)" using argument_images_valid[OF valid] by simp
  have receiver: "operation_receiver tab x (CallArguments fs)" using direct True by simp
  show ?thesis using operation_printer[OF op receiver prec] by (simp add: call_segment_def)
next
  case False
  obtain ref ts a v where x: "x = Expr (EPath ref ts) a" and single: "map argument_ast fs = [v]"
    using False unfolding call_node_def by (cases x; auto split: ekind.splits list.splits if_splits simp: Let_def)
  obtain f where fs: "fs = [f]" and v: "argument_ast f = v" using single by (cases fs; auto)
  have f: "expression_text tab 0 (argument_ast f) = argument_text f"
    using valid unfolding fs by (simp add: argument_image_def printed_argument_valid_def)
  show ?thesis using False prec
    by (simp add: call_node_def x fs Let_def expr_node_def parenthesize_def
      printed_arguments_text_def comma_join_def f turbofish_def split: if_splits)
qed

private lemma grouped_call_reader:
  assumes arg: "list_all (printed_argument_valid tab) fs" and prec: "p \<le> postfix_precedence"
    and input: "parses_operand tab 0 ts x" "ts \<noteq> []" "last ts \<noteq> ty_sym '',''"
  shows "reads_to_suffix tab p ([Group Round ts] @ [Group Round (printed_arguments_tokens fs)])
      (expr_node (call_node tab x (map argument_ast fs)))"
proof -
  let ?args = "printed_arguments_tokens fs"
  let ?ts = "[Group Round ts] @ [Group Round ?args]"
  let ?e = "expr_node (call_node tab x (map argument_ast fs))"
  have weight: "weight ?ts = Suc (weight ts) + Suc (weight ?args)" by (simp add: weight_def)
  show ?thesis unfolding reads_to_suffix_def
  proof (intro exI[of _ 2] conjI allI impI)
    show "2 \<le> Suc (weight ?ts)" by (simp add: weight)
  next
    fix n q rest
    assume n: "4 * weight ?ts + 2 \<le> n" and q: "q \<le> p"
    obtain k where n: "n = Suc (Suc k)" using n by (cases n; cases "n - 1"; auto)
    have fuel: "4 * weight ts + 2 \<le> k" and args: "4 * weight ?args + 2 \<le> k"
      using \<open>4 * weight ?ts + 2 \<le> n\<close> unfolding weight n by arith+
    have body: "read_expr k tab True 0 ts = Some (x,[])"
      using input(1)[unfolded parses_operand_def, rule_format, OF fuel, of "[]"] by simp
    have prefix: "read_prefix (Suc k) tab True (Group Round ts # Group Round ?args # rest) =
       Some (x,Group Round ?args # rest)" by (rule grouped_prefix[OF body input(2,3)])
    have stop: "q \<le> postfix_precedence" by (rule order_trans[OF q prec])
    show "read_expr n tab True q (?ts @ rest) = read_suffix (n - 2) tab True q ?e rest"
      unfolding n by (simp only: append_Cons append_Nil read_expr.simps(2) prefix Option.bind.simps prod.case
          call_suffix_step[OF stop read_printed_arguments[OF arg args]] numeral_2_eq_2 diff_Suc_Suc diff_zero)
  qed
qed

lemma expression_image_call:
  assumes left: "expression_image tab x" and args: "list_all (argument_image tab) fs"
  shows "expression_image tab (expr_node (call_node tab x (map argument_ast fs)))"
  unfolding expression_image_def
proof (intro allI impI)
  fix p
  assume p: "p \<le> postfix_precedence"
  let ?e = "expr_node (call_node tab x (map argument_ast fs))"
  let ?op = "CallArguments fs"
  let ?us = "postfix_segment_tokens (operation_segment tab ?op)"
  have valid: "operation_valid tab ?op" using argument_images_valid[OF args] by simp
  have names: "printed_token_names_known tab ?us" using argument_images_known[OF args]
    by (simp add: call_segment_def printed_token_names_known_def)
  show "\<exists>ts. expression_piece tab p ?e (expression_text tab p ?e) ts"
  proof (cases "direct_call_receiver x")
    case True
    obtain ts where piece: "expression_piece tab postfix_precedence x (expression_text tab postfix_precedence x) ts"
      by (rule expression_image_at[OF left order_refl])
    have read: "reads_to_suffix tab postfix_precedence ts x" using piece unfolding expression_piece_def by blast
    have step: "reads_to_suffix tab p (ts @ ?us) (postfix_segment_ast (operation_segment tab ?op) x)"
      by (rule reads_to_suffix_postfix[OF read p valid]; simp add: True)
    have parse: "reads_to_suffix tab p (ts @ ?us) ?e" using step by (simp add: call_segment_def)
    show ?thesis unfolding direct_call_layout[OF args True p]
      by (rule exI; rule expression_piece_postfix[OF piece valid p names parse])
  next
    case False
    obtain r m a where x: "x = Expr (EField r (NamedField m)) a"
      using False by (cases x rule: direct_call_receiver.cases; auto)
    have noc: "\<not> postfix_precedence < p" using p by arith
    have print: "expression_text tab p ?e = parens (expression_text tab 0 x) @ operation_text ?op"
      unfolding x call_node_def by (simp only: prod.case expr.case ekind.case expr_node_def expression_text.simps
         expression_kind_text.simps argument_images_print[OF args] operation_text.simps printed_arguments_text_def;
         simp add: noc parenthesize_def turbofish_def argument_images_print[OF args] del: map_map)
    have zero: "0 \<le> postfix_precedence" by simp
    obtain ts where piece: "expression_piece tab 0 x (expression_text tab 0 x) ts"
      by (rule expression_image_at[OF left zero])
    have read: "reads_to_suffix tab 0 ts x" and ne: "ts \<noteq> []" and last: "last ts \<noteq> ty_sym '',''"
      using piece unfolding expression_piece_def expression_front_def expression_tail_tokens_def by blast+
    have parse: "reads_to_suffix tab p ([Group Round ts] @ ?us) ?e"
      using grouped_call_reader[OF argument_images_valid[OF args] p reads_to_suffix_operand[OF read] ne last]
      by (simp add: call_segment_def)
    show ?thesis unfolding print
      by (rule exI; rule expression_piece_postfix[OF parenthesized_piece[OF piece] valid p names parse])
  qed
qed

lemma read_expression_image_step:
  assumes step: "source_suffix_transition n tab records p lhs tokens node after"
    and source: "list_all (source_token_valid tab) tokens"
    and left: "expression_image tab lhs"
    and child: "\<And>rec q ts x tail. read_expr n tab rec q ts = Some (x,tail) \<Longrightarrow>
       list_all (source_token_valid tab) ts \<Longrightarrow>
       expression_image tab x \<and> list_all (source_token_valid tab) tail"
  shows "expression_image tab node \<and> list_all (source_token_valid tab) after"
proof -
  have arguments: "\<exists>fs. list_all (argument_image tab) fs \<and> map argument_ast fs = args"
    if parse: "whole (delimited_list count (read_expr n tab True 0)) ts = Some args"
      and valid: "list_all (source_token_valid tab) ts" for count ts args
    by (rule read_argument_images[OF parse valid]; rule child; assumption)
  from step consider
    (Infix) op written before rhs where "tokens = Atom PunctTok written # before" "infix_supported op"
      "read_expr n tab records (right_binding op) before = Some (rhs,after)" "node = infix_ast op lhs rhs"
  | (Cast) before t where "tokens = Atom NameTok ''as'' # before"
      "read_type (ty_fuel tokens) tab before = Some (t,after)" "node = expr_node (ECast lhs t)"
  | (Index) inside i where "tokens = Group Square inside # after"
      "whole (read_expr n tab True 0) inside = Some i" "node = expr_node (EIndex lhs i)"
  | (Tuple) tok i where "tokens = Atom PunctTok ''.'' # tok # after" "tuple_index_receiver lhs"
      "node = expr_node (EField lhs (TupleIdx i))"
  | (Field) tok before l where "tokens = Atom PunctTok ''.'' # tok # before"
      "member_of tab tok = Some (NamedField l)" "generic_args (ty_fuel tokens) tab before = Some ([],after)"
      "node = expr_node (EField lhs (NamedField l))"
  | (Call) inside args where "tokens = Group Round inside # after"
      "whole (delimited_list (Suc (length inside)) (read_expr n tab True 0)) inside = Some args"
      "node = expr_node (call_node tab lhs args)"
  | (Method) tok before inside l tys args where "tokens = Atom PunctTok ''.'' # tok # before"
      "member_of tab tok = Some (NamedField l)" "generic_args (ty_fuel tokens) tab before = Some (tys,Group Round inside # after)"
      "whole (delimited_list (Suc (length inside)) (read_expr n tab True 0)) inside = Some args"
      "node = expr_node (EMethod lhs l tys args None)"
    by (cases rule: source_suffix_transition.cases; auto simp: expr_node_def)
  then show ?thesis
  proof cases
    case (Infix op word before rhs)
    have before: "list_all (source_token_valid tab) before" using source unfolding Infix(1) by simp
    have r: "expression_image tab rhs" and tail: "list_all (source_token_valid tab) after"
      using child[OF Infix(3) before] by simp_all
    show ?thesis unfolding Infix(4) by (rule conjI[OF expression_image_infix[OF Infix(2) left r] tail])
  next
    case (Cast before t)
    have key: "printed_token_names_known tab [token_name ''as'']" and before: "list_all (source_token_valid tab) before"
      using source unfolding Cast(1) by (simp_all add: source_token_valid_def printed_token_names_known_def token_name_def)
    obtain f where f: "type_path_tree_valid tab f" "type_path_tree_ast tab f = t" and after: "list_all (source_token_valid tab) after"
      using read_source_generic_path_tree[OF Cast(2) before] by blast
    show ?thesis using expression_image_cast[OF left f(1) key] after unfolding Cast(3) f(2) by blast
  next
    case (Index inside i)
    have parsed: "read_expr n tab True 0 inside = Some (i,[])"
      using Index(2) unfolding whole_def by (auto split: option.splits prod.splits list.splits)
    have inside: "list_all (source_token_valid tab) inside" and after: "list_all (source_token_valid tab) after"
      using source unfolding Index(1) by (simp_all add: source_token_valid_def list_all_iff)
    have image: "expression_image tab i" using child[OF parsed inside] by simp
    obtain idx where idx: "source_argument_form tab idx i" by (rule expression_image_argument[OF image])
    let ?op = "ProjectIndex idx"
    have valid: "operation_valid tab ?op" and names: "printed_token_names_known tab (postfix_segment_tokens (operation_segment tab ?op))"
      using idx by (simp_all add: source_argument_form_def index_segment_def printed_token_names_known_def)
    have rx: "operation_receiver tab lhs ?op" by simp_all
    have next_form: "expression_image tab node"
      using expression_image_postfix[OF left valid rx names] idx
      unfolding Index(3) by (simp add: index_segment_def source_argument_form_def)
    with after show ?thesis by blast
  next
    case (Tuple tok i)
    let ?op = "ProjectField (NumericMember i)"
    have valid: "operation_valid tab ?op" and names: "printed_token_names_known tab (postfix_segment_tokens (operation_segment tab ?op))"
      by (simp_all add: field_segment_def printed_token_names_known_def ty_sym_def)
    have rx: "operation_receiver tab lhs ?op" using Tuple(2) by simp
    have next_form: "expression_image tab node"
      using expression_image_postfix[OF left valid rx names] unfolding Tuple(3) by (simp add: field_segment_def)
    moreover have "list_all (source_token_valid tab) after" using source unfolding Tuple(1) by simp
    ultimately show ?thesis by blast
  next
    case (Field tok before l)
    have src: "source_token_valid tab tok" and before: "list_all (source_token_valid tab) before"
      using source unfolding Field(1) by simp_all
    obtain name where spelling: "tok = Atom NameTok name" and member: "canonical_member_valid tab lhs (WrittenMember name l)"
      by (rule read_source_named_member[OF Field(2) src])
    let ?op = "ProjectField (WrittenMember name l)"
    have valid: "operation_valid tab ?op" and rx: "operation_receiver tab lhs ?op" using member by simp_all
    have names: "printed_token_names_known tab (postfix_segment_tokens (operation_segment tab ?op))"
      using src unfolding spelling by (simp add: field_segment_def printed_token_names_known_def ty_sym_def source_token_valid_def)
    have next_form: "expression_image tab node"
      using expression_image_postfix[OF left valid rx names] unfolding Field(4) by (simp add: field_segment_def)
    have "list_all (source_token_valid tab) after"
      by (rule read_generic_args_rest_source[OF Field(3) before])
    with next_form show ?thesis by blast
  next
    case (Call inside args)
    have inside: "list_all (source_token_valid tab) inside" and after: "list_all (source_token_valid tab) after"
      using source unfolding Call(1) by (simp_all add: source_token_valid_def list_all_iff)
    obtain fs where fs: "list_all (argument_image tab) fs" and args: "map argument_ast fs = args"
      using arguments[OF Call(2) inside] by blast
    show ?thesis using expression_image_call[OF left fs] after unfolding Call(3) args by blast
  next
    case (Method tok before inside l tys args)
    have src: "source_token_valid tab tok" and before: "list_all (source_token_valid tab) before"
      using source unfolding Method(1) by simp_all
    obtain name where spelling: "tok = Atom NameTok name" and member: "canonical_member_valid tab lhs (WrittenMember name l)"
      by (rule read_source_named_member[OF Method(2) src])
    obtain trees where trees: "list_all (type_path_tree_valid tab) trees" and typed: "map (type_path_tree_ast tab) trees = tys"
      and all: "list_all (source_token_valid tab) (Group Round inside # after)"
      using read_source_generic_path_arguments[OF Method(3) before] by blast
    then have tokens: "list_all (source_token_valid tab) inside" and after: "list_all (source_token_valid tab) after"
      by (simp_all add: source_token_valid_def list_all_iff)
    obtain fs where img: "list_all (argument_image tab) fs" and same: "map argument_ast fs = args"
      using arguments[OF Method(4) tokens] by blast
    let ?op = "CallMethod name l trees fs"
    have valid: "operation_valid tab ?op" using member argument_images_valid[OF img] trees by simp
    have names: "printed_token_names_known tab (postfix_segment_tokens (operation_segment tab ?op))"
      using src argument_images_known[OF img] method_type_names[OF trees] unfolding spelling
      by (simp add: typed_method_segment_def printed_token_names_known_def ty_sym_def source_token_valid_def)
    have rx: "operation_receiver tab lhs ?op" by simp
    have image: "expression_image tab node"
      using expression_image_postfix[OF left valid rx names] unfolding Method(5)
      by (simp add: typed_method_segment_def same typed)
    show ?thesis by (rule conjI[OF image after])
  qed
qed

lemma read_expression_image_suffix:
  assumes read: "read_suffix n tab records p lhs tokens = Some (e,rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and left: "expression_image tab lhs"
    and child: "\<And>m rec q ts x tail. m < n \<Longrightarrow> read_expr m tab rec q ts = Some (x,tail) \<Longrightarrow>
       list_all (source_token_valid tab) ts \<Longrightarrow>
       expression_image tab x \<and> list_all (source_token_valid tab) tail"
  shows "expression_image tab e \<and> list_all (source_token_valid tab) rest"
  using read source left child
proof (induction n arbitrary: lhs tokens)
  case 0
  then show ?case by simp
next
  case (Suc n)
  from read_source_suffix_step[OF Suc.prems(1)] show ?case
  proof (elim disjE exE conjE)
    assume "lhs = e" "tokens = rest"
    with Suc.prems(2,3) show ?thesis by simp
  next
    fix node after
    assume step: "source_suffix_transition n tab records p lhs tokens node after"
      and suffix: "read_suffix n tab records p node after = Some (e,rest)"
    have result: "expression_image tab node \<and> list_all (source_token_valid tab) after"
      by (rule read_expression_image_step[OF step Suc.prems(2,3)];
          rule Suc.prems(4)[OF lessI]; assumption)
    show ?thesis
    proof (rule Suc.IH[OF suffix result[THEN conjunct2] result[THEN conjunct1]])
      fix m rec q ts x tail
      assume size: "m < n" and parse: "read_expr m tab rec q ts = Some (x,tail)"
        and valid: "list_all (source_token_valid tab) ts"
      have small: "m < Suc n" using size by simp
      show "expression_image tab x \<and> list_all (source_token_valid tab) tail"
        by (rule Suc.prems(4)[OF small parse valid])
    qed
  qed
qed



end

end
