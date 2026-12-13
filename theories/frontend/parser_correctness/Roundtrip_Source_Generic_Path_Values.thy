theory Roundtrip_Source_Generic_Path_Values
  imports Roundtrip_Printed_Generic_Path_Values Roundtrip_Source_Suffixes
begin

context begin

definition source_generic_path_value where
  "source_generic_path_value e =
    (\<exists>p ts. ts \<noteq> [] \<and>
      (e = expr_node (EPath p ts) \<or> (\<exists>i. e = expr_node (EAssocPath p ts i))))"

private lemma generic_path_suffix_stops:
  assumes read: "read_suffix n tab records q lhs ts = Some (e,rest)" and scope: "source_generic_path_value e"
  shows "lhs = e \<and> ts = rest"
  using read
proof (induction n arbitrary: lhs ts)
  case 0
  then show ?case by simp
next
  case (Suc n)
  from read_source_suffix_step[OF Suc.prems] show ?case
  proof (elim disjE exE conjE)
    assume "lhs = e" "ts = rest"
    then show ?thesis by simp
  next
    fix step after
    assume transition: "source_suffix_transition n tab records q lhs ts step after"
      and followed: "read_suffix n tab records q step after = Some (e,rest)"
    have equal: "step = e" using Suc.IH[OF followed] by simp
    have calls: "\<not> source_generic_path_value (expr_node (call_node tab a args))" for a args
      unfolding source_generic_path_value_def call_node_def
      by (cases a; auto simp: expr_node_def Let_def split: ekind.splits list.splits if_splits)
    have operations: "\<not> source_generic_path_value (infix_ast op a b)" for op a b
    proof (cases op)
      case (OrdinaryInfix d)
      then show ?thesis by (simp add: source_generic_path_value_def expr_node_def)
    next
      case (AssignmentInfix d)
      then show ?thesis by (cases d; simp add: source_generic_path_value_def expr_node_def)
    qed
    from transition have impossible: "\<not> source_generic_path_value step"
      by (cases rule: source_suffix_transition.cases; simp only: calls operations;
        simp add: source_generic_path_value_def expr_node_def)
    from impossible scope equal show ?thesis by blast
  qed
qed

private lemma generic_path_direct_parts:
  assumes shape: "source_generic_path_value e"
    and read: "source_path_expression_reader n tab records parse ts = Some (e,rest)"
  obtains ids tail args suffix where "read_path tab ts = Some (ids,tail)"
    "generic_args n tab tail = Some (args,suffix)" "args \<noteq> []"
    "(e = expr_node (EPath (source_path ids) args) \<and> rest = suffix) \<or>
      (\<exists>i. e = expr_node (EAssocPath (source_path ids) args i) \<and> ty_starts (ty_sym ''::'') suffix \<and>
        take_name tab (tl suffix) = Some (i,rest))"
proof -
  obtain ids tail args suffix where path: "read_path tab ts = Some (ids,tail)"
    and gen: "generic_args n tab tail = Some (args,suffix)"
    using read unfolding source_path_expression_reader_def
    by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have base: "make_path_expr tab ids args = e \<Longrightarrow>
      args \<noteq> [] \<and> e = expr_node (EPath (source_path ids) args)"
    using shape unfolding make_path_expr_def source_generic_path_value_def
    by (cases ids; cases args; auto simp: expr_node_def split: list.splits)
  have parsed: "(if args \<noteq> [] \<and> ty_starts (ty_sym ''::'') suffix then
      map_option (\<lambda>(name,tail). (expr_node (EAssocPath (source_path ids) args name),tail)) (take_name tab (tl suffix))
    else case suffix of Group Curly fields # tail \<Rightarrow>
      (if records then map_option (\<lambda>fs. (expr_node (EStruct (source_path ids) args fs),tail))
        (whole (delimited_list (Suc (length fields)) (field_expr tab parse)) fields)
      else Some (make_path_expr tab ids args,suffix))
    | _ \<Rightarrow> Some (make_path_expr tab ids args,suffix)) = Some (e,rest)"
    using read unfolding source_path_expression_reader_def path by (simp add: gen)
  show thesis
  proof (cases "args \<noteq> [] \<and> ty_starts (ty_sym ''::'') suffix")
    case True
    obtain i where assoc: "e = expr_node (EAssocPath (source_path ids) args i)"
      and name: "take_name tab (tl suffix) = Some (i,rest)"
      using parsed True by (auto simp: map_option_eq_Some split: prod.splits)
    show thesis by (rule that[OF path gen _]; use True assoc name in blast)
  next
    case False
    have nonstruct: "\<not> source_generic_path_value (expr_node (EStruct p ts fs))" for p ts fs
      by (simp add: source_generic_path_value_def expr_node_def)
    have path_e: "make_path_expr tab ids args = e" and rest: "rest = suffix"
      using parsed False shape by (cases suffix;
        auto simp: nonstruct map_option_eq_Some split: lexeme.splits delim.splits if_splits)+
    have ready: "args \<noteq> []" "e = expr_node (EPath (source_path ids) args)"
      using base[OF path_e] by simp_all
    show thesis by (rule that[OF path gen ready(1)]; use ready(2) rest in blast)
  qed
qed

lemma source_direct_generic_path_form:
  assumes shape: "source_generic_path_value e"
    and read: "source_path_expression_reader n tab records parse tokens = Some (e,rest)"
    and input: "list_all (source_token_valid tab) tokens"
  obtains p fs m where "plain_path_valid tab p" "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
    "generic_path_member_valid tab m" "generic_path_value_ast tab p fs m = e"
    "list_all (source_token_valid tab) rest"
proof -
  obtain ids tail args suffix where read: "read_path tab tokens = Some (ids,tail)"
    "generic_args n tab tail = Some (args,suffix)" "args \<noteq> []"
    and e: "(e = expr_node (EPath (source_path ids) args) \<and> rest = suffix) \<or>
      (\<exists>i. e = expr_node (EAssocPath (source_path ids) args i) \<and> ty_starts (ty_sym ''::'') suffix \<and>
        take_name tab (tl suffix) = Some (i,rest))"
    by (rule generic_path_direct_parts[OF shape read])
  obtain p where p: "plain_path_valid tab p" "plain_type_ids p = ids"
    and split: "tokens = plain_type_tokens p @ tail"
    using read_path_image[OF read(1) input] by blast
  have tail: "list_all (source_token_valid tab) tail" using input unfolding split by simp
  obtain fs where fs: "list_all (type_path_tree_valid tab) fs" "map (type_path_tree_ast tab) fs = args"
    and suffix: "list_all (source_token_valid tab) suffix"
    using read_source_generic_path_arguments[OF read(2) tail] by blast
  have nonempty: "fs \<noteq> []" using fs(2) read(3) by auto
  from e show thesis
  proof
    assume ordinary: "e = expr_node (EPath (source_path ids) args) \<and> rest = suffix"
    have member: "generic_path_member_valid tab None" by (simp add: generic_path_member_valid_def)
    have ast: "generic_path_value_ast tab p fs None = e" using ordinary
      by (simp add: generic_path_value_ast_def p(2) fs(2))
    have rest: "list_all (source_token_valid tab) rest" using ordinary suffix by simp
    show thesis by (rule that[OF p(1) fs(1) nonempty member ast rest])
  next
    assume "\<exists>i. e = expr_node (EAssocPath (source_path ids) args i) \<and> ty_starts (ty_sym ''::'') suffix \<and>
        take_name tab (tl suffix) = Some (i,rest)"
    then obtain i where e: "e = expr_node (EAssocPath (source_path ids) args i)"
      and name: "take_name tab (tl suffix) = Some (i,rest)" by blast
    have tail: "list_all (source_token_valid tab) (tl suffix)" using suffix by (cases suffix; simp)
    obtain s where s: "tl suffix = Atom NameTok s # rest" "printed_identifier s"
       "symbol tab s = Some i" "decl_name s"
      using read_source_declared_name[OF name source_tokens_are_lexed[OF tail]] by blast
    have member: "generic_path_member_valid tab (Some (s,i))"
      using s by (simp add: generic_path_member_valid_def item_name_valid_def)
    have ast: "generic_path_value_ast tab p fs (Some (s,i)) = e"
      by (simp add: generic_path_value_ast_def p(2) fs(2) e)
    have remaining: "list_all (source_token_valid tab) rest" using tail unfolding s(1) by simp
    show thesis by (rule that[OF p(1) fs(1) nonempty member ast remaining])
  qed
qed


private lemma generic_path_prefix_parts:
  assumes read: "read_prefix (Suc n) tab records tokens = Some (e,rest)"
    and valid: "source_generic_path_value e"
  obtains (group) inside after where "tokens = Group Round inside # rest"
      "read_expr n tab True 0 inside = Some (e,after)"
    | (path) "source_path_expression_reader (ty_fuel tokens) tab records (read_expr n tab True 0) tokens = Some (e,rest)"
proof -
  obtain first tail where tokens: "tokens = first # tail" using read by (cases tokens; auto)
  have not_literal: "\<not> source_generic_path_value (expr_node (ELit l))" for l
    by (simp add: source_generic_path_value_def expr_node_def)
  have no_lit: "read_lit first = None"
    using read[unfolded tokens] valid
    by (subst (asm) read_prefix.simps(2); cases "read_lit first"; auto simp: not_literal del: read_prefix.simps)
  show thesis
  proof (cases first)
    case (Group d inner)
    have d: "d = Round" using read[unfolded tokens Group] valid no_lit[unfolded Group]
      by (subst (asm) read_prefix.simps(2); cases d;
        auto simp: Let_def map_option_eq_Some source_generic_path_value_def expr_node_def
          del: read_prefix.simps read_rust_block.simps)
    let ?args = "whole (delimited_list (Suc (length inner)) (read_expr n tab True 0)) inner"
    have branch: "(?args \<bind> (\<lambda>es. case es of [x] \<Rightarrow>
        Some ((if inner \<noteq> [] \<and> last inner = ty_sym '','' then expr_node (ETuple [x]) else x),tail)
        | _ \<Rightarrow> Some (expr_node (ETuple es),tail))) = Some (e,rest)"
      using read[unfolded tokens Group d]
      by (subst (asm) read_prefix.simps(2);
          simp only: Let_def list.case lexeme.case delim.case option.case no_lit[unfolded Group d])
    obtain es where es: "?args = Some es" using branch by (cases ?args; simp)
    have contents: "es = [e]" and rest: "tail = rest" using branch es valid
      by (cases es; auto simp: source_generic_path_value_def expr_node_def split: list.splits if_splits)+
    obtain after where step: "read_expr n tab True 0 inner = Some (e,after)"
      by (rule first_of_single_delimited[OF es[unfolded contents]])
    show thesis by (rule group[OF tokens[unfolded Group d rest] step])
  next
    case (Atom k word)
    have no_closure: "read_closure m tab parse moved ts \<noteq> Some (e,rest)" for m parse moved ts
      using valid unfolding read_closure_def source_generic_path_value_def
      by (auto simp: expr_node_def Option.bind_eq_Some_conv split: prod.splits)
    have no_trait: "read_trait_call m tab parse ts \<noteq> Some (e,rest)" for m parse ts
      using valid unfolding read_trait_call_def source_generic_path_value_def
      by (auto simp: expr_node_def Option.bind_eq_Some_conv map_option_eq_Some
          split: list.splits prod.splits lexeme.splits delim.splits)
    have no_if: "read_if_condition m tab c strong ts = Some (head,remaining) \<Longrightarrow>
      head b alt \<noteq> EPath p args \<and> head b alt \<noteq> EAssocPath p args i"
      for m c strong ts head remaining b alt p args i
      unfolding read_if_condition_def Let_def
      by (auto simp: map_option_eq_Some apfst_def split: if_splits option.splits prod.splits)
    have no_panic: "parse_panic ts \<noteq> Some (EPath p args)" "parse_panic ts \<noteq> Some (EAssocPath p args i)"
      for ts p args i
      unfolding parse_panic_def
      by (auto split: list.splits lexeme.splits lex_kind.splits option.splits lit.splits)+
    have "source_path_expression_reader (ty_fuel (Atom k word # tail)) tab records
          (read_expr n tab True 0) (Atom k word # tail) = Some (e,rest)"
      using read[unfolded tokens Atom] no_lit[unfolded Atom] valid
      apply (subst (asm) read_prefix.simps(2))
      apply (simp only: Let_def list.case lexeme.case option.case)
      apply (fold source_path_expression_reader_def)
      by (cases k; auto simp: no_closure no_trait Option.bind_eq_Some_conv map_option_eq_Some apfst_def
        source_generic_path_value_def expr_node_def no_panic dest: no_if
        split: if_splits option.splits list.splits prod.splits lexeme.splits delim.splits)
    then show thesis by (rule path[unfolded tokens Atom])
  qed
qed

lemma read_source_generic_path_value:
  assumes read: "read_expr n tab records q tokens = Some (e,rest)"
    and scope: "source_generic_path_value e"
    and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>p fs m. plain_path_valid tab p \<and> list_all (type_path_tree_valid tab) fs \<and> fs \<noteq> [] \<and>
      generic_path_member_valid tab m \<and> generic_path_value_ast tab p fs m = e \<and>
      list_all (source_token_valid tab) rest"
  using read source
proof (induction n arbitrary: records q tokens rest rule: less_induct)
  case (less n)
  obtain k where n: "n = Suc k" using less.prems(1) by (cases n; auto)
  obtain lhs tail where pre: "read_prefix k tab records tokens = Some (lhs,tail)"
    and post: "read_suffix k tab records q lhs tail = Some (e,rest)"
    using less.prems(1) unfolding n
    by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have equal: "lhs = e" "tail = rest" using generic_path_suffix_stops[OF post scope] by simp_all
  obtain f where k: "k = Suc f" using pre by (cases k; auto)
  show ?case
  proof (rule generic_path_prefix_parts[OF pre[unfolded equal k] scope])
    fix inner after
    assume tokens: "tokens = Group Round inner # rest"
      and read: "read_expr f tab True 0 inner = Some (e,after)"
    have source: "list_all (source_token_valid tab) inner" "list_all (source_token_valid tab) rest"
      using less.prems(2) unfolding tokens by (simp_all add: source_token_valid_def list_all_iff)
    have smaller: "f < n" unfolding n k by simp
    show ?case using less.IH[OF smaller read source(1)] source(2) by blast
  next
    assume read: "source_path_expression_reader (ty_fuel tokens) tab records (read_expr f tab True 0)
        tokens = Some (e,rest)"
    show ?case using source_direct_generic_path_form[OF scope read less.prems(2)] by blast
  qed
qed


lemma generic_path_argument_end:
  "last (generic_path_value_tokens p fs m) \<noteq> ty_sym '',''"
proof (cases m)
  case None
  have closes: "0 < n \<Longrightarrow> closing_angle_tokens n \<noteq> []"
    "ty_sym '','' \<notin> set (closing_angle_tokens n)" for n
    by (induction n rule: closing_angle_tokens.induct; simp add: ty_sym_def)+
  have n: "0 < type_closing_count (path_type_arguments fs)"
    by (simp add: turbofish_prefix_def Let_def)
  have nz: "closing_angle_tokens (type_closing_count (path_type_arguments fs)) \<noteq> []"
    by (rule closes(1)[OF n])
  have final_marker: "last (closing_angle_tokens (type_closing_count (path_type_arguments fs))) \<noteq> ty_sym '',''"
    using last_in_set[OF nz] closes(2)[of "type_closing_count (path_type_arguments fs)"] by auto
  show ?thesis using nz final_marker
    by (simp add: generic_path_value_tokens_def generic_path_member_tokens_def None complete_type_prefix_tokens_def)
next
  case (Some m)
  then show ?thesis by (cases m; simp add: generic_path_value_tokens_def generic_path_member_tokens_def ty_sym_def)
qed

lemma read_source_generic_path_argument:
  assumes read: "read_expr n tab records q tokens = Some (e,rest)"
    and scope: "source_generic_path_value e"
    and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>f. printed_argument_valid tab f \<and> argument_ast f = e \<and>
     last (argument_tokens f) \<noteq> ty_sym '','' \<and>
     printed_token_names_known tab (argument_tokens f) \<and> ty_sym '';'' \<notin> set (argument_tokens f) \<and>
     list_all (source_token_valid tab) rest"
proof -
  obtain p fs m where p: "plain_path_valid tab p" and fs: "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
    and m: "generic_path_member_valid tab m" and ast: "generic_path_value_ast tab p fs m = e"
    and rest: "list_all (source_token_valid tab) rest"
    using read_source_generic_path_value[OF read scope source] by blast
  let ?f = "generic_path_argument tab p fs m"
  have valid: "printed_argument_valid tab ?f" by (rule valid_generic_path_argument[OF p fs m])
  have ast: "argument_ast ?f = e" using ast by (simp add: generic_path_argument_def)
  have names: "printed_token_names_known tab (argument_tokens ?f)"
    using generic_path_value_names[OF p fs(1) m] by (simp add: generic_path_argument_def)
  have final_marker: "last (argument_tokens ?f) \<noteq> ty_sym '',''"
    by (simp add: generic_path_argument_def generic_path_argument_end)
  have clean: "ty_sym '';'' \<notin> set (argument_tokens ?f)"
    using generic_path_value_no_semicolon[OF fs(2), of p m] by (simp add: generic_path_argument_def)
  show ?thesis using valid ast final_marker names clean rest by blast
qed

end

end
