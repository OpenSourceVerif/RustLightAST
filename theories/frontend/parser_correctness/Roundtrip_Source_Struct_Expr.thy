theory Roundtrip_Source_Struct_Expr
  imports Roundtrip_Printed_Struct_Expr Roundtrip_Source_Infix
begin

context begin

definition source_struct_expr where
  "source_struct_expr e =
    (\<exists>p fs. e = expr_node (EStruct p [] fs) \<and> list_all (source_value_argument \<circ> snd) fs)"

definition struct_field_source_form where
  "struct_field_source_form tab f =
    (struct_field_valid tab f \<and> printed_token_names_known tab (struct_field_tokens f))"

private lemma read_source_struct_field:
  assumes read: "field_expr tab (read_expr k tab True 0) ts = Some (f,rest)"
    and valid: "source_value_argument (snd f)" and source: "list_all (source_token_valid tab) ts"
  shows "\<exists>x. struct_field_source_form tab x \<and> struct_field_ast x = f \<and> list_all (source_token_valid tab) rest"
proof -
  obtain i after where key: "take_name tab ts = Some (i,after)"
    using read unfolding field_expr_def by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  obtain s where id: "ts = Atom NameTok s # after" "printed_identifier s" "symbol tab s = Some i" "decl_name s"
    by (rule read_source_declared_name[OF key source_tokens_are_lexed[OF source]])
  have after: "list_all (source_token_valid tab) after" using source unfolding id(1) by simp
  note body = read[simplified field_expr_def key Option.bind.simps prod.case]
  show ?thesis
  proof (cases "ty_starts (ty_sym '':'') after")
    case True
    obtain e where read: "read_expr k tab True 0 (tl after) = Some (e,rest)" and f: "f = (i,e)"
      using body True by (auto simp: apfst_def map_option_eq_Some split: prod.splits)
    have e: "source_value_argument e" using valid unfolding f by simp
    have source: "list_all (source_token_valid tab) (tl after)" using after by (cases after; simp)
    obtain form where form: "source_argument_form tab form e"
      and rest: "list_all (source_token_valid tab) rest"
      using read_source_value_argument[OF read e source] by blast
    have form: "printed_argument_valid tab form" "argument_ast form = e"
      "printed_token_names_known tab (argument_tokens form)"
      using form by (simp_all add: source_argument_form_def)
    let ?field = "StructField s i form"
    have valid: "struct_field_valid tab ?field" using id(2-4) form(1) by simp
    have known: "printed_token_names_known tab (struct_field_tokens ?field)"
      by (rule struct_field_names[OF valid]; use form(3) in simp)
    show ?thesis using valid known form(2) rest unfolding f struct_field_source_form_def
      by (intro exI[of _ ?field]; simp add: binary_argument_def)
  next
    case False
    have f: "f = (i,expr_node (EVar (Raw i)))" and rest: "rest = after" using body False by simp_all
    have word: "ty_ident s" using id(4) by (simp add: decl_name_def)
    have name: "printed_token_names_known tab [Atom NameTok s]"
      using id(3) word by (simp add: printed_token_names_known_def ty_ident_def)
    let ?field = "StructField s i (binary_argument (Variable s i))"
    have var: "binary_tree_valid tab (Variable s i)" using id(2-4) word by simp
    have valid: "struct_field_valid tab ?field" using id(2-4) binary_argument_valid[OF var] by simp
    have known: "printed_token_names_known tab (struct_field_tokens ?field)"
      by (rule struct_field_names[OF valid]; use name in \<open>simp add: binary_argument_def\<close>)
    show ?thesis using valid known after unfolding f rest struct_field_source_form_def binary_argument_def
      by (intro exI[of _ ?field]; simp add: binary_argument_def)
  qed
qed

private lemma read_source_struct_path:
  assumes read: "source_path_expression_reader n tab records (read_expr k tab True 0) ts =
      Some (expr_node (EStruct p [] fields),rest)"
    and scope: "list_all (source_value_argument \<circ> snd) fields"
    and source: "list_all (source_token_valid tab) ts"
  obtains path fs where "plain_path_valid tab path" "list_all (struct_field_source_form tab) fs"
    "struct_expr_ast path fs = expr_node (EStruct p [] fields)" "list_all (source_token_valid tab) rest"
proof -
  have not_struct: "make_path_expr tab ids tys \<noteq> expr_node (EStruct p [] fields)" for ids tys
    by (cases ids; auto simp: make_path_expr_def expr_node_def split: list.splits)
  note reader = read[unfolded source_path_expression_reader_def]
  obtain ids after where name: "read_path tab ts = Some (ids,after)"
    using reader by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  note partial = reader[simplified name Option.bind.simps prod.case]
  obtain tys tail where ty: "generic_args n tab after = Some (tys,tail)"
    using partial by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  let ?field_reader = "field_expr tab (read_expr k tab True 0)"
  obtain body where tail: "tail = Group Curly body # rest" and p: "p = source_path ids"
    and body: "whole (delimited_list (Suc (length body)) ?field_reader) body = Some fields"
    using partial[simplified ty Option.bind.simps prod.case]
    by (cases tail; auto simp: map_option_eq_Some expr_node_def not_struct[unfolded expr_node_def]
        split: if_splits lexeme.splits delim.splits prod.splits)
  obtain path where path: "plain_path_valid tab path" "plain_type_ids path = ids" "ts = plain_type_tokens path @ after"
    using read_path_image[OF name source] by blast
  have after: "list_all (source_token_valid tab) after" using source unfolding path(3) by (simp add: list_all_append)
  have remaining: "list_all (source_token_valid tab) (Group Curly body # rest)"
    by (rule read_generic_args_rest_source[OF ty[unfolded tail] after])
  have inside: "list_all (source_token_valid tab) body" and rest: "list_all (source_token_valid tab) rest"
    using remaining by (simp_all add: source_token_valid_def list_all_iff)
  have forms: "\<exists>fs. list_all (struct_field_source_form tab) fs \<and> map struct_field_ast fs = fields"
  proof (rule read_complete_delimited_source_images[OF body inside scope])
    fix input x suffix assume read: "?field_reader input = Some (x,suffix)" and scope: "(source_value_argument \<circ> snd) x"
      and source: "list_all (source_token_valid tab) input"
    show "\<exists>f. struct_field_source_form tab f \<and> struct_field_ast f = x \<and> list_all (source_token_valid tab) suffix"
      by (rule read_source_struct_field[OF read scope[unfolded comp_def] source])
  qed
  then obtain fs where fs: "list_all (struct_field_source_form tab) fs" "map struct_field_ast fs = fields" by blast
  have ast: "struct_expr_ast path fs = expr_node (EStruct p [] fields)"
    unfolding struct_expr_ast_def path(2) p fs(2) by (rule refl)
  show thesis by (rule that[OF path(1) fs(1) ast rest])
qed

private lemma suffix_does_not_build_struct:
  assumes read: "read_suffix n tab records p lhs ts = Some (expr_node (EStruct path args fields),rest)"
  shows "lhs = expr_node (EStruct path args fields) \<and> ts = rest"
  using read
proof (induction n arbitrary: lhs ts)
  case 0
  then show ?case by simp
next
  case (Suc n)
  from read_source_suffix_step[OF Suc.prems] show ?case
  proof
    assume "lhs = expr_node (EStruct path args fields) \<and> ts = rest"
    then show ?thesis .
  next
    assume "\<exists>step after. source_suffix_transition n tab records p lhs ts step after \<and>
        read_suffix n tab records p step after = Some (expr_node (EStruct path args fields),rest)"
    then obtain step after where op: "source_suffix_transition n tab records p lhs ts step after"
      and more: "read_suffix n tab records p step after = Some (expr_node (EStruct path args fields),rest)" by blast
    have not_call: "call_node tab lhs args \<noteq> EStruct path tys fields" for lhs args tys
      unfolding call_node_def by (cases lhs; auto simp: Let_def split: ekind.splits list.splits if_splits)
    have not_infix: "infix_ast op l r \<noteq> expr_node (EStruct path tys fields)" for op l r tys
    proof (cases op)
      case (OrdinaryInfix b)
      then show ?thesis by (simp add: expr_node_def)
    next
      case (AssignmentInfix opt)
      then show ?thesis by (cases opt; simp add: expr_node_def)
    qed
    have "step = expr_node (EStruct path args fields)" using Suc.IH[OF more] by simp
    with op show ?thesis
      by (cases rule: source_suffix_transition.cases;
          simp add: expr_node_def not_call not_infix[unfolded expr_node_def])
  qed
qed

private lemma read_atom_struct_origin:
  assumes read: "read_prefix (Suc n) tab records (Atom k s # ts) =
      Some (expr_node (EStruct p args fields),rest)"
    and literal: "read_lit (Atom k s) = None"
  shows "source_path_expression_reader (ty_fuel (Atom k s # ts)) tab records (read_expr n tab True 0)
      (Atom k s # ts) = Some (expr_node (EStruct p args fields),rest)"
proof -
  have not_if: "read_if_condition n tab c strong tokens = Some (branch,tail) \<Longrightarrow>
    branch yes alt \<noteq> EStruct p args fields" for n tab c strong tokens branch tail yes alt
    unfolding read_if_condition_def Let_def
    by (auto simp: map_option_eq_Some apfst_def split: if_splits option.splits prod.splits)
  have not_closure: "read_closure f tab parse moved input \<noteq> Some (expr_node (EStruct p args fields),rest)"
    for f tab parse moved input
    unfolding read_closure_def
    by (auto simp: Option.bind_eq_Some_conv expr_node_def split: prod.splits)
  have not_trait_call: "read_trait_call n tab parse input \<noteq> Some (expr_node (EStruct p args fields),rest)"
    for n tab parse input
    unfolding read_trait_call_def
    by (auto simp: expr_node_def Option.bind_eq_Some_conv map_option_eq_Some
        split: prod.splits lexeme.splits delim.splits list.splits)
  have not_macro: "parse_panic input \<noteq> Some (EStruct p args fields)" for input
    unfolding parse_panic_def
    by (auto split: list.splits lexeme.splits lex_kind.splits option.splits lit.splits)
  show ?thesis
  proof (cases "k = NameTok \<and> s = ''panic'' \<and> ty_starts (ty_sym ''!'') ts")
    case True
    have same: "ty_same_atom (ty_sym ''!'') t \<Longrightarrow> t = ty_sym ''!''" for t
      by (cases t; simp add: ty_sym_def)
    with True obtain after where ts: "ts = ty_sym ''!'' # after"
      by (cases ts; auto)
    have "read_prefix (Suc n) tab records (Atom NameTok ''panic'' # ty_sym ''!'' # after) =
       Some (expr_node (EStruct p args fields),rest)"
      using read True unfolding ts by simp
    then have False
      by (subst (asm) read_prefix.simps(2); cases after;
          auto simp: Let_def read_lit_def ty_sym_def map_option_eq_Some expr_node_def not_macro
            split: lexeme.splits delim.splits del: read_prefix.simps)
    then show ?thesis by (rule FalseE)
  next
    case False
    show ?thesis using read False
      apply (subst (asm) read_prefix.simps(2))
      apply (simp only: Let_def list.case lexeme.case option.case literal)
      apply (fold source_path_expression_reader_def)
      by (cases k; auto simp: Option.bind_eq_Some_conv map_option_eq_Some expr_node_def apfst_def comp_def
        not_closure[unfolded expr_node_def] not_trait_call[unfolded expr_node_def] dest: not_if
        split: if_splits option.splits list.splits prod.splits lexeme.splits delim.splits)
  qed
qed

private lemma read_prefix_struct_parts:
  assumes read: "read_prefix (Suc n) tab records ts = Some (expr_node (EStruct p [] fs),rest)"
    and source: "list_all (source_token_valid tab) ts"
  shows "(\<exists>inside after. ts = Group Round inside # rest \<and>
     read_expr n tab True 0 inside = Some (expr_node (EStruct p [] fs),after) \<and>
     list_all (source_token_valid tab) inside) \<or>
    source_path_expression_reader (ty_fuel ts) tab records (read_expr n tab True 0) ts =
      Some (expr_node (EStruct p [] fs),rest)"
proof -
  let ?e = "expr_node (EStruct p [] fs)"
  obtain first tail where ts: "ts = first # tail" using read by (cases ts; auto)
  have no_lit: "read_lit first = None"
    using read[unfolded ts]
    by (subst (asm) read_prefix.simps(2); cases "read_lit first"; auto simp: expr_node_def del: read_prefix.simps)
  show ?thesis
  proof (cases first)
    case (Group d inside)
    have d: "d = Round"
      using read[unfolded ts Group] no_lit[unfolded Group]
      by (subst (asm) read_prefix.simps(2); cases d; auto simp: Let_def map_option_eq_Some expr_node_def
          del: read_prefix.simps read_rust_block.simps)
    let ?args = "whole (delimited_list (Suc (length inside)) (read_expr n tab True 0)) inside"
    have choices: "(?args \<bind> (\<lambda>es. case es of [x] \<Rightarrow>
        Some ((if inside \<noteq> [] \<and> last inside = ty_sym '','' then expr_node (ETuple [x]) else x), tail)
        | _ \<Rightarrow> Some (expr_node (ETuple es), tail))) = Some (?e,rest)"
      using read[unfolded ts Group d]
      by (subst (asm) read_prefix.simps(2); simp only: Let_def list.case lexeme.case delim.case
          option.case no_lit[unfolded Group d])
    obtain es where es: "?args = Some es" using choices by (cases ?args; simp)
    have singleton: "es = [?e]" and tail: "tail = rest" using choices es
      by (cases es; auto simp: expr_node_def split: list.splits if_splits)+
    obtain after where inner: "read_expr n tab True 0 inside = Some (?e,after)"
      by (rule first_of_single_delimited[OF es[unfolded singleton]])
    have valid: "list_all (source_token_valid tab) inside"
      using source unfolding ts Group d by (simp add: source_token_valid_def list_all_iff)
    show ?thesis by (rule disjI1; use inner valid in \<open>auto simp: ts Group d tail\<close>)
  next
    case (Atom k word)
    show ?thesis unfolding ts Atom using read_atom_struct_origin[OF read[unfolded ts Atom] no_lit[unfolded Atom]] by blast
  qed
qed

lemma read_source_struct_expr:
  assumes read: "read_expr fuel tab records prec ts = Some (e,rest)"
    and source: "list_all (source_token_valid tab) ts" and shape: "source_struct_expr e"
  shows "(\<exists>p fs. plain_path_valid tab p \<and> list_all (struct_field_source_form tab) fs \<and>
    struct_expr_ast p fs = e) \<and> list_all (source_token_valid tab) rest"
proof -
  obtain path fields where e: "e = expr_node (EStruct path [] fields)"
    and fields: "list_all (source_value_argument \<circ> snd) fields" using shape unfolding source_struct_expr_def by blast
  show ?thesis using read source
  proof (induction fuel arbitrary: records prec ts rest rule: less_induct)
    case (less fuel)
    obtain k where fuel: "fuel = Suc k" using less.prems(1) by (cases fuel; auto)
    obtain lhs tail where prefix: "read_prefix k tab records ts = Some (lhs,tail)"
      and suffix: "read_suffix k tab records prec lhs tail = Some (e,rest)"
      using less.prems(1) unfolding fuel by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
    from suffix_does_not_build_struct[OF suffix[unfolded e]]
    have head: "lhs = e" and tail: "tail = rest" unfolding e by simp_all
    have prefix: "read_prefix k tab records ts = Some (e,rest)" using prefix unfolding head tail .
    obtain n where k: "k = Suc n" using prefix by (cases k; auto)
    have n: "n < fuel" by (simp add: fuel k)
    from read_prefix_struct_parts[OF prefix[unfolded k e] less.prems(2)] show ?case
    proof
      assume inner: "\<exists>inside after. ts = Group Round inside # rest \<and>
          read_expr n tab True 0 inside = Some (expr_node (EStruct path [] fields),after) \<and>
          list_all (source_token_valid tab) inside"
      then obtain inside after where ts: "ts = Group Round inside # rest"
        and input: "read_expr n tab True 0 inside = Some (e,after)" "list_all (source_token_valid tab) inside"
        unfolding e by blast
      have rest: "list_all (source_token_valid tab) rest" using less.prems(2) unfolding ts by simp
      show ?thesis using less.IH[OF n input] rest by simp
    next
      assume "source_path_expression_reader (ty_fuel ts) tab records (read_expr n tab True 0) ts =
        Some (expr_node (EStruct path [] fields),rest)"
      from read_source_struct_path[OF this fields less.prems(2)] show ?thesis unfolding e by blast
    qed
  qed
qed

end
end
