theory Roundtrip_Source_Projections
  imports Roundtrip_Postfix_Programs Roundtrip_Source_Calls Roundtrip_Source_Generic_Path_Values
begin

context begin

lemma read_source_named_member:
  assumes read: "member_of tab t = Some (NamedField i)"
    and src: "source_token_valid tab t"
  obtains s where "t = Atom NameTok s" "canonical_member_valid tab x (WrittenMember s i)"
proof -
  obtain s where t: "t = Atom NameTok s" and name: "decl_name s" "symbol tab s = Some i"
  proof (cases t)
    case (Group d inner)
    then show thesis using read by simp
  next
    case (Atom k word)
    have tag: "k = NameTok" using read unfolding Atom
      by (cases k; auto split: option.splits prod.splits if_splits)
    show thesis by (rule that[of word]; use read in \<open>auto simp: Atom tag map_option_eq_Some split: if_splits\<close>)
  qed
  have id: "printed_identifier s" using name(1) src
    unfolding t decl_name_def ty_ident_def source_token_valid_def
    by (simp only: lexer_identifiers.simps; blast dest: printed_lifetime_prefix)
  show thesis by (rule that[OF t]; use name id in simp)
qed

fun source_projection_expr and source_nested_infix where
  "source_projection_expr (Expr kind annot) =
    (source_binary_expr (Expr kind annot) \<or>
     (annot = None \<and> (case kind of
        EIndex x i \<Rightarrow> source_projection_expr x \<and> ((source_projection_expr i \<or> source_nested_infix i) \<or> source_generic_path_value i)
      | EField x m \<Rightarrow> source_projection_expr x
      | ECall x [] args \<Rightarrow> direct_call_receiver x \<and> source_projection_expr x
          \<and> list_all (\<lambda>arg. (source_projection_expr arg \<or> source_nested_infix arg) \<or> source_generic_path_value arg) args
      | EMethod x m tys args target \<Rightarrow> target = None \<and>
          source_projection_expr x \<and> list_all (\<lambda>arg. (source_projection_expr arg \<or> source_nested_infix arg) \<or> source_generic_path_value arg) args
      | _ \<Rightarrow> False)))"
| "source_nested_infix (Expr (EBinOp op l r) None) =
    ((source_projection_expr l \<or> source_nested_infix l) \<and> (source_projection_expr r \<or> source_nested_infix r))"
| "source_nested_infix (Expr (EAssign l r) None) =
    ((source_projection_expr l \<or> source_nested_infix l) \<and> (source_projection_expr r \<or> source_nested_infix r))"
| "source_nested_infix (Expr (EAssignOp op l r) None) =
    ((source_projection_expr l \<or> source_nested_infix l) \<and> (source_projection_expr r \<or> source_nested_infix r))"
| "source_nested_infix _ = False"

abbreviation in_infix_scope where
  "in_infix_scope e \<equiv> source_projection_expr e \<or> source_nested_infix e"

definition source_value_argument where
  "source_value_argument e = (in_infix_scope e \<or> source_generic_path_value e)"

definition source_projection_form where
  "source_projection_form tab base ops e =
      (binary_tree_valid tab base \<and> printed_token_names_known tab (binary_tokens 0 base) \<and>
       list_all (operation_valid tab) ops \<and>
       list_all (printed_token_names_known tab \<circ> postfix_segment_tokens \<circ> operation_segment tab) ops \<and>
       projection_receivers tab (binary_ast base) ops \<and> program_ast tab base ops = e)"

lemma projection_program_ready_at_boundary:
  assumes rx: "projection_receivers tab recv ops"
    and boundary: "\<not> ty_starts (ty_sym ''::'') rest" "\<And>b suffix. rest \<noteq> Group Round b # suffix"
  shows "postfix_chain_ready recv (map (operation_segment tab) ops) rest"
  using rx
proof (induction ops arbitrary: recv)
  case Nil
  then show ?case by simp
next
  case (Cons op ops)
  let ?x = "postfix_segment_ast (operation_segment tab op) recv"
  let ?more = "postfix_chain_tokens (map (operation_segment tab) ops) @ rest"
  have tail: "postfix_chain_ready ?x (map (operation_segment tab) ops) rest"
    by (rule Cons.IH; use Cons.prems in simp)
  have no_generic: "\<not> ty_starts (ty_sym ''::'') ?more"
  proof (cases ops)
    case Nil
    then show ?thesis using boundary by (simp add: postfix_chain_tokens_def)
  next
    case (Cons first more)
    then show ?thesis unfolding postfix_chain_tokens_def
      by (cases first; simp add: field_segment_def index_segment_def call_segment_def typed_method_segment_def ty_sym_def)
  qed
  have call_stop: "\<forall>b after. ?more \<noteq> Group Round b # after"
    if named: "op = ProjectField (WrittenMember s i)" for s i
  proof (cases ops)
    case Nil
    then show ?thesis using boundary by (simp add: postfix_chain_tokens_def)
  next
    case (Cons first more)
    have "operation_receiver tab ?x first" using Cons.prems unfolding Cons by simp
    then show ?thesis unfolding Cons
      by (cases first; simp add: named postfix_chain_tokens_def field_segment_def index_segment_def
        call_segment_def typed_method_segment_def expr_node_def ty_sym_def)
  qed
  have here: "postfix_segment_ready (operation_segment tab op) recv ?more"
    using no_generic call_stop Cons.prems
    by (cases op; simp add: field_segment_def index_segment_def call_segment_def typed_method_segment_def
      split: canonical_member.splits)
  show ?case using here tail by simp
qed

lemma projection_program_received:
  assumes rx: "projection_receivers tab recv ops"
  shows "postfix_chain_ready recv (map (operation_segment tab) ops) []"
  by (rule projection_program_ready_at_boundary[OF rx]; simp)

lemma source_projection_base:
  "expression_form tab f e \<Longrightarrow> source_projection_form tab f [] e"
  by (simp add: expression_form_def source_projection_form_def program_ast_def)

private lemma projection_program_append_receivers:
  assumes head: "projection_receivers tab recv ops"
    and last: "operation_receiver tab (fold (postfix_segment_ast \<circ> operation_segment tab) ops recv) op"
  shows "projection_receivers tab recv (ops @ [op])"
  using head last by (induction ops arbitrary: recv; simp)

lemma source_projection_append:
  assumes former: "source_projection_form tab f ops e"
    and valid: "operation_valid tab op"
    and names: "printed_token_names_known tab (postfix_segment_tokens (operation_segment tab op))"
    and receiver: "operation_receiver tab e op"
  shows "source_projection_form tab f (ops @ [op]) (postfix_segment_ast (operation_segment tab op) e)"
proof -
  have head: "projection_receivers tab (binary_ast f) ops" and previously: "program_ast tab f ops = e"
    using former unfolding source_projection_form_def by simp_all
  have new: "projection_receivers tab (binary_ast f) (ops @ [op])"
    by (rule projection_program_append_receivers[OF head]; use receiver[folded previously] in \<open>simp add: program_ast_def\<close>)
  show ?thesis using former valid names new
    unfolding source_projection_form_def program_ast_def by (simp add: list_all_append fold_append)
qed

lemma binary_scope_atom:
  "source_binary_expr e \<Longrightarrow> source_projection_expr e"
  by (cases e; simp)

lemma projection_form_binary:
  assumes form: "source_projection_form tab f ops e" and binary: "source_binary_expr e"
  shows "expression_form tab f e"
proof -
  have empty: "ops = []"
  proof (cases ops rule: rev_cases)
    case Nil
    then show ?thesis .
  next
    case (snoc others op)
    have e: "e = postfix_segment_ast (operation_segment tab op) (program_ast tab f others)"
      using form unfolding snoc source_projection_form_def program_ast_def
      by (simp add: fold_append)
    have no_call: "\<not> source_binary_expr (expr_node (call_node tab x args))" for x args
      unfolding call_node_def by (cases x; auto simp: expr_node_def Let_def split: ekind.splits list.splits if_splits)
    have False using binary unfolding e
      by (cases op; simp only: operation_segment.simps postfix_segment.select_convs call_segment_def no_call;
        simp add: field_segment_def index_segment_def typed_method_segment_def expr_node_def)
    then show ?thesis by blast
  qed
  show ?thesis using form unfolding empty source_projection_form_def expression_form_def program_ast_def by simp
qed

private lemma projection_infix_children:
  assumes "source_projection_expr (infix_ast op lhs rhs)"
  shows "source_binary_expr lhs \<and> source_binary_expr rhs"
proof (cases op)
  case (OrdinaryInfix b)
  then show ?thesis using assms by (simp add: expr_node_def)
next
  case (AssignmentInfix opt)
  then show ?thesis using assms by (cases opt; simp add: expr_node_def)
qed

lemma projection_scope_call:
  assumes "source_projection_expr (expr_node (call_node tab lhs args))"
  shows "source_projection_expr lhs" "list_all source_value_argument args"
    "direct_call_receiver lhs" "call_node tab lhs args = ECall lhs [] args"
proof -
  have call: "call_node tab lhs args = ECall lhs [] args"
    using call_node_cases[of tab lhs args] assms by (auto simp: expr_node_def)
  show "source_projection_expr lhs" "list_all source_value_argument args" "direct_call_receiver lhs"
    using assms unfolding call by (simp_all add: expr_node_def source_value_argument_def[abs_def])
  show "call_node tab lhs args = ECall lhs [] args" by (rule call)
qed

definition source_argument_form :: "symtab \<Rightarrow> printed_argument \<Rightarrow> expr \<Rightarrow> bool" where
  "source_argument_form tab f e = (printed_argument_valid tab f \<and> argument_ast f = e \<and>
    last (argument_tokens f) \<noteq> ty_sym '','' \<and>
    printed_token_names_known tab (argument_tokens f))"

lemma postfix_argument_end:
  "last (program_tokens tab base ops) \<noteq> ty_sym '',''"
proof (cases ops rule: rev_cases)
  case Nil
  have nonempty: "binary_tokens postfix_precedence base \<noteq> []" by simp
  have "last (binary_tokens postfix_precedence base) \<noteq> ty_sym '',''"
  proof
    assume eq: "last (binary_tokens postfix_precedence base) = ty_sym '',''"
    from last_in_set[OF nonempty, unfolded eq] tokens_no_comma[of postfix_precedence base] show False by contradiction
  qed
  then show ?thesis unfolding Nil by (simp add: program_tokens_def postfix_chain_tokens_def)
next
  case (snoc before op)
  let ?front = "binary_tokens postfix_precedence base @
      postfix_chain_tokens (map (operation_segment tab) before)"
  let ?finish = "postfix_segment_tokens (operation_segment tab op)"
  have has_end: "?finish \<noteq> []"
    by (cases op; simp only: operation_segment.simps field_segment_def index_segment_def call_segment_def
        typed_method_segment_def postfix_segment.select_convs list.distinct simp_thms)
  have mark: "last ?finish \<noteq> ty_sym '',''"
  proof (cases op)
    case (ProjectField m)
    then show ?thesis by (cases m; simp add: field_segment_def ty_sym_def del: decimal_text.simps)
  next
    case (ProjectIndex i)
    then show ?thesis by (simp add: index_segment_def ty_sym_def)
  next
    case (CallArguments fs)
    then show ?thesis by (simp add: call_segment_def ty_sym_def)
  next
    case (CallMethod name label ts fs)
    then show ?thesis by (simp add: typed_method_segment_def ty_sym_def)
  qed
  have tokens: "program_tokens tab base ops = ?front @ ?finish"
    unfolding snoc program_tokens_def postfix_chain_tokens_def by (simp add: append_assoc)
  show ?thesis unfolding tokens using has_end mark by simp
qed

private lemma read_source_printed_arguments:
  assumes parsed: "whole (delimited_list (Suc (length ts)) (read_expr n tab True 0)) ts = Some args"
    and source: "list_all (source_token_valid tab) ts" and shape: "list_all source_value_argument args"
    and child: "\<And>ts x rest. read_expr n tab True 0 ts = Some (x,rest) \<Longrightarrow>
       source_value_argument x \<Longrightarrow> list_all (source_token_valid tab) ts \<Longrightarrow>
       \<exists>f. source_argument_form tab f x \<and> list_all (source_token_valid tab) rest"
  shows "\<exists>fs. list_all (printed_argument_valid tab) fs \<and> map argument_ast fs = args \<and>
      list_all (\<lambda>f. printed_token_names_known tab (argument_tokens f)) fs"
proof -
  have "\<exists>fs. list_all (\<lambda>f. printed_argument_valid tab f \<and>
        printed_token_names_known tab (argument_tokens f)) fs \<and> map argument_ast fs = args"
  proof (rule read_complete_delimited_source_images[OF parsed source shape])
    fix ts x rest
    assume parse: "read_expr n tab True 0 ts = Some (x,rest)" and x: "source_value_argument x"
      and ts: "list_all (source_token_valid tab) ts"
    show "\<exists>f. (printed_argument_valid tab f \<and> printed_token_names_known tab (argument_tokens f)) \<and>
        argument_ast f = x \<and> list_all (source_token_valid tab) rest"
      using child[OF parse x ts] unfolding source_argument_form_def by blast
  qed
  then show ?thesis unfolding list_all_iff by blast
qed

lemma projection_source_step:
  assumes step: "source_suffix_transition n tab records p lhs tokens node after"
    and supported: "source_projection_expr node"
    and source: "list_all (source_token_valid tab) tokens"
    and form: "source_projection_form tab f ops lhs"
    and child: "\<And>ts x rest. read_expr n tab True 0 ts = Some (x,rest) \<Longrightarrow>
       source_value_argument x \<Longrightarrow> list_all (source_token_valid tab) ts \<Longrightarrow>
       \<exists>f. source_argument_form tab f x \<and> list_all (source_token_valid tab) rest"
  shows "\<exists>g gs. source_projection_form tab g gs node \<and> list_all (source_token_valid tab) after"
proof -
  from step supported consider
    (Infix) op written before rhs where "tokens = Atom PunctTok written # before" "infix_supported op"
      "read_expr n tab records (right_binding op) before = Some (rhs,after)" "node = infix_ast op lhs rhs"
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
    have children: "source_binary_expr lhs" "source_binary_expr rhs"
      using projection_infix_children[OF supported[unfolded Infix(4)]] by simp_all
    have lhs: "expression_form tab f lhs" by (rule projection_form_binary[OF form children(1)])
    obtain r where rhs: "expression_form tab r rhs" and after: "list_all (source_token_valid tab) after"
      using read_source_binary_expression_form[OF Infix(3) children(2) before] by blast
    have "source_projection_form tab (InfixValue op f r) [] node"
      unfolding Infix(4) by (rule source_projection_base[OF combine_binary_source_forms[OF lhs rhs Infix(2)]])
    with after show ?thesis by blast
  next
    case (Index inside i)
    have index: "source_value_argument i" using supported unfolding Index(3)
      by (auto simp: expr_node_def source_value_argument_def[abs_def])
    have parsed: "read_expr n tab True 0 inside = Some (i,[])"
      using Index(2) unfolding whole_def by (auto split: option.splits prod.splits list.splits)
    have inside: "list_all (source_token_valid tab) inside" and after: "list_all (source_token_valid tab) after"
      using source unfolding Index(1) by (simp_all add: source_token_valid_def list_all_iff)
    obtain idx where idx: "source_argument_form tab idx i"
      using child[OF parsed index inside] by blast
    let ?op = "ProjectIndex idx"
    have valid: "operation_valid tab ?op" and names: "printed_token_names_known tab (postfix_segment_tokens (operation_segment tab ?op))"
      using idx by (simp_all add: source_argument_form_def index_segment_def printed_token_names_known_def)
    have rx: "operation_receiver tab lhs ?op" by simp_all
    have next_form: "source_projection_form tab f (ops @ [?op]) node"
      using source_projection_append[OF form valid names rx] idx
      unfolding Index(3) by (simp add: index_segment_def source_argument_form_def)
    with after show ?thesis by blast
  next
    case (Tuple tok i)
    let ?op = "ProjectField (NumericMember i)"
    have valid: "operation_valid tab ?op" and names: "printed_token_names_known tab (postfix_segment_tokens (operation_segment tab ?op))"
      by (simp_all add: field_segment_def printed_token_names_known_def ty_sym_def)
    have rx: "operation_receiver tab lhs ?op" using Tuple(2) by simp
    have next_form: "source_projection_form tab f (ops @ [?op]) node"
      using source_projection_append[OF form valid names rx] unfolding Tuple(3) by (simp add: field_segment_def)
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
    have next_form: "source_projection_form tab f (ops @ [?op]) node"
      using source_projection_append[OF form valid names rx] unfolding Field(4) by (simp add: field_segment_def)
    have "list_all (source_token_valid tab) after"
      by (rule read_generic_args_rest_source[OF Field(3) before])
    with next_form show ?thesis by blast
  next
    case (Call inside args)
    have scope: "source_projection_expr (expr_node (call_node tab lhs args))"
      using supported unfolding Call(3) .
    have all: "list_all source_value_argument args" and recv: "direct_call_receiver lhs"
      and receiver: "call_node tab lhs args = ECall lhs [] args"
      using projection_scope_call[OF scope] by simp_all
    have inside: "list_all (source_token_valid tab) inside" and after: "list_all (source_token_valid tab) after"
      using source unfolding Call(1) by (simp_all add: source_token_valid_def list_all_iff)
    obtain fs where fs: "list_all (printed_argument_valid tab) fs"
      and args: "map argument_ast fs = args"
      and names: "list_all (\<lambda>f. printed_token_names_known tab (argument_tokens f)) fs"
      using read_source_printed_arguments[OF Call(2) inside all] child by metis
    let ?op = "CallArguments fs"
    have valid: "operation_valid tab ?op" using fs by simp
    have rx: "operation_receiver tab lhs ?op" using recv receiver by (simp add: args)
    have names: "printed_token_names_known tab (postfix_segment_tokens (operation_segment tab ?op))"
      using printed_arguments_names[OF names] by (simp add: call_segment_def printed_token_names_known_def)
    have "source_projection_form tab f (ops @ [?op]) node"
      using source_projection_append[OF form valid names rx] unfolding Call(3)
      by (simp add: call_segment_def args)
    with after show ?thesis by blast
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
    have args_shape: "list_all source_value_argument args" using supported unfolding Method(5)
      by (auto simp: expr_node_def source_value_argument_def[abs_def])
    obtain fs where args: "list_all (printed_argument_valid tab) fs"
      and same: "map argument_ast fs = args"
      and names: "list_all (\<lambda>f. printed_token_names_known tab (argument_tokens f)) fs"
      using read_source_printed_arguments[OF Method(4) tokens args_shape] child by metis
    let ?op = "CallMethod name l trees fs"
    have valid: "operation_valid tab ?op" using member args trees by (auto simp: list_all_iff)
    have arg_names: "printed_token_names_known tab (printed_arguments_tokens fs)"
      by (rule printed_arguments_names[OF names])
    have typed_names: "printed_token_names_known tab (method_type_tokens trees)" by (rule method_type_names[OF trees])
    have names: "printed_token_names_known tab (postfix_segment_tokens (operation_segment tab ?op))"
      using src arg_names typed_names unfolding spelling
      by (simp add: typed_method_segment_def printed_token_names_known_def ty_sym_def source_token_valid_def list_all_append)
    have rx: "operation_receiver tab lhs ?op" by simp_all
    have next_form: "source_projection_form tab f (ops @ [?op]) node"
      using source_projection_append[OF form valid names rx] unfolding Method(5)
      by (simp add: typed_method_segment_def same typed)
    with after show ?thesis by blast
  qed
qed

end

end
