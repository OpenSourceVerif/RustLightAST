theory Roundtrip_Source_Binary_Expressions
  imports Roundtrip_Source_Expressions Roundtrip_Parameters
begin

context begin

private lemma read_source_single_path:
  assumes read: "read_path tab ts = Some ([i],rest)"
    and source: "list_all (source_token_valid tab) ts"
  obtains s where "ts = Atom NameTok s # rest" "printed_identifier s" "ty_ident s" "symbol tab s = Some i"
proof -
  obtain path where path: "plain_path_valid tab path" "plain_type_ids path = [i]"
    "ts = plain_type_tokens path @ rest" using read_path_image[OF read source] by blast
  show ?thesis
  proof (cases path)
    case (PlainRelative ns)
    have "length ns = 1"
      using arg_cong[OF path(2), where f=length] unfolding PlainRelative by simp
    then obtain s j where ns: "ns = [(s,j)]" by (cases ns; auto split: prod.splits list.splits)
    have j: "j = i" using path(2) unfolding PlainRelative ns by simp
    show ?thesis
    proof (rule that[of s])
      show "ts = Atom NameTok s # rest" using path(3) unfolding PlainRelative ns by simp
      show "printed_identifier s" "ty_ident s" "symbol tab s = Some i"
        using path(1) unfolding PlainRelative ns j by (simp_all add: written_path_names_def)
    qed
  next
    case (PlainAbsolute root ns)
    then show ?thesis using path(1,2) by simp
  qed
qed

lemma read_generic_args_rest_source:
  assumes read: "generic_args n tab ts = Some (args,rest)"
    and source: "list_all (source_token_valid tab) ts"
  shows "list_all (source_token_valid tab) rest"
proof (cases "ty_starts (ty_sym ''::'') ts")
  case False
  then show ?thesis using source read by (simp add: generic_args_def)
next
  case True
  have source: "list_all (source_token_valid tab) (tl ts)" using source by (cases ts; auto)
  obtain inside where opened: "ty_open_angles (tl ts) = Some (inside,rest)"
    using read True by (auto simp: generic_args_def Option.bind_eq_Some_conv split: prod.splits)
  show ?thesis using ty_angle_result_has_source_tokens[OF source opened] by simp
qed

definition source_path_expression_reader ::
  "nat \<Rightarrow> symtab \<Rightarrow> bool \<Rightarrow> expr reader \<Rightarrow> expr reader" where
  "source_path_expression_reader n tab records expression tokens = do {
           (p, more) \<leftarrow> read_path tab tokens;
           (tys, rest) \<leftarrow> generic_args n tab more;
           if tys \<noteq> [] \<and> ty_starts (ty_sym ''::'') rest then
             map_option (\<lambda>(name, tail). (expr_node (EAssocPath (source_path p) tys name), tail)) (take_name tab (tl rest))
           else case rest of Group Curly fields # tail \<Rightarrow>
             (if records then map_option (\<lambda>fs. (expr_node (EStruct (source_path p) tys fs), tail))
                 (whole (delimited_list (Suc (length fields)) (field_expr tab expression)) fields)
              else Some (make_path_expr tab p tys, rest))
           | _ \<Rightarrow> Some (make_path_expr tab p tys, rest)
         }"

private lemma source_path_variable_form:
  assumes read: "source_path_expression_reader n tab records expression ts = Some (expr_node (EVar (Raw i)),rest)"
    and source: "list_all (source_token_valid tab) ts"
  shows "\<exists>v. binary_tree_valid tab v \<and> binary_ast v = expr_node (EVar (Raw i)) \<and>
    printed_token_names_known tab (binary_tokens 0 v) \<and> list_all (source_token_valid tab) rest"
proof -
  note expanded = read[unfolded source_path_expression_reader_def]
  obtain path after where path: "read_path tab ts = Some (path,after)"
    using expanded by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  note after_path = expanded[simplified path Option.bind.simps prod.case]
  obtain tys tail where args: "generic_args n tab after = Some (tys,tail)"
    using after_path by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have equal: "make_path_expr tab path tys = expr_node (EVar (Raw i)) \<and> tail = rest"
    using after_path unfolding args
    by (cases tail; auto simp: expr_node_def map_option_eq_Some split: if_splits lexeme.splits delim.splits prod.splits)
  have same: "make_path_expr tab path tys = expr_node (EVar (Raw i))" "tail = rest" using equal by simp_all
  have id_eq: "path = [i] \<and> tys = []"
    using same(1) unfolding make_path_expr_def expr_node_def
    by (cases path; auto split: list.splits)
  have id: "path = [i]" "tys = []" using id_eq by simp_all
  obtain s where name: "ts = Atom NameTok s # after" "printed_identifier s" "ty_ident s" "symbol tab s = Some i"
    by (rule read_source_single_path[OF path[unfolded id(1)] source])
  have tail: "list_all (source_token_valid tab) after" using source unfolding name(1) by simp
  have rest: "list_all (source_token_valid tab) rest"
    by (rule read_generic_args_rest_source[OF args[unfolded same(2)] tail])
  have written: "ts = [Atom NameTok s] @ after" using name(1) by simp
  have known: "printed_token_names_known tab [Atom NameTok s]" by (rule source_prefix_names_known[OF source written])
  show ?thesis using name rest known
    by (intro exI[of _ "Variable s i"]; simp)
qed

lemma source_path_value_image:
  assumes read: "source_path_expression_reader n tab records expression ts = Some (expr_node (EPath p []),rest)"
    and source: "list_all (source_token_valid tab) ts"
  obtains form where "expression_path_valid tab form"
    "expression_path_ast form = expr_node (EPath p [])"
    "printed_token_names_known tab (expression_path_tokens form)"
    "list_all (source_token_valid tab) rest"
proof -
  note expanded = read[unfolded source_path_expression_reader_def]
  obtain ids after where path: "read_path tab ts = Some (ids,after)"
    using expanded by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  note after_path = expanded[simplified path Option.bind.simps prod.case]
  obtain types tail where args: "generic_args n tab after = Some (types,tail)"
    using after_path by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have formed: "make_path_expr tab ids types = expr_node (EPath p []) \<and> tail = rest"
    using after_path unfolding args
    by (cases tail; auto simp: expr_node_def map_option_eq_Some split: if_splits lexeme.splits delim.splits prod.splits)
  have shape: "types = [] \<and> p = source_path ids \<and> length ids \<noteq> 1"
    using formed unfolding make_path_expr_def expr_node_def by (cases ids; auto split: list.splits if_splits)
  obtain path_form where form: "plain_path_valid tab path_form" "plain_type_ids path_form = ids"
    "ts = plain_type_tokens path_form @ after"
    using read_path_image[OF path source] by blast
  have positive: "0 < length (plain_type_ids path_form)" using form(1) by (cases path_form; simp)
  have multiple: "1 < length (plain_type_ids path_form)" using positive shape unfolding form(2) by arith
  obtain f where f: "path_form = named_expression_path f" "expression_path_valid tab f"
    by (rule expression_path_pieces[OF form(1) multiple])
  have eq: "expression_path_ast f = expr_node (EPath p [])" using shape form(2) unfolding f(1) by simp
  have known: "printed_token_names_known tab (expression_path_tokens f)"
    using plain_path_tokens_known[OF form(1)] unfolding f(1) .
  have forward: "list_all (source_token_valid tab) after"
    using source unfolding form(3) by (simp add: list_all_append)
  have tail: "list_all (source_token_valid tab) tail" by (rule read_generic_args_rest_source[OF args forward])
  show thesis using formed tail by (intro that[OF f(2) eq known]; simp)
qed

section \<open>Expressions constructed by the binary expression printer\<close>

primrec source_binary_expr :: "expr \<Rightarrow> bool" and source_binary_node :: "ekind \<Rightarrow> bool" where
  "source_binary_expr (Expr node ann) = (ann = None \<and> source_binary_node node)"
| "source_binary_node (ELit _) = True"
| "source_binary_node (EVar x) = (case x of Raw _ \<Rightarrow> True | _ \<Rightarrow> False)"
| "source_binary_node (EPath _ tys) = (tys = [])"
| "source_binary_node (EAssocPath _ _ _) = False"
| "source_binary_node (ETuple es) = (es \<noteq> [] \<and> list_all source_binary_expr es)"
| "source_binary_node (EArray es) = list_all source_binary_expr es"
| "source_binary_node (ECtor _ _ _) = False"
| "source_binary_node (EStruct _ _ _) = False"
| "source_binary_node (EField _ _) = False"
| "source_binary_node (EIndex _ _) = False"
| "source_binary_node (EUnOp _ e) = source_binary_expr e"
| "source_binary_node (EBinOp _ l r) = (source_binary_expr l \<and> source_binary_expr r)"
| "source_binary_node (ECast _ _) = False"
| "source_binary_node (EBorrow _ e) = source_binary_expr e"
| "source_binary_node (ECall _ _ _) = False"
| "source_binary_node (EMethod _ _ _ _ _) = False"
| "source_binary_node (ETraitCall _ _ _ _ _) = False"
| "source_binary_node (EIdentity _ _ _) = False"
| "source_binary_node (EBoxNew _ _) = False"
| "source_binary_node (ERcNew _ _) = False"
| "source_binary_node (EPanic _) = True"
| "source_binary_node (EClosure _ _ _ _) = False"
| "source_binary_node (EBlock _) = False"
| "source_binary_node (EIf _ _ _) = False"
| "source_binary_node (EIfLet _ _ _ _) = False"
| "source_binary_node (EIfLetChain _ _ _) = False"
| "source_binary_node (EMatch _ _) = False"
| "source_binary_node (ELoop _) = False"
| "source_binary_node (EWhile _ _) = False"
| "source_binary_node (EAssign l r) = (source_binary_expr l \<and> source_binary_expr r)"
| "source_binary_node (EAssignOp b l r) =
     (infix_supported (AssignmentInfix (Some b)) \<and> source_binary_expr l \<and> source_binary_expr r)"

private lemma source_calls_not_binary:
  "\<not> source_binary_expr (expr_node (call_node tab lhs args))"
  unfolding call_node_def expr_node_def
  by (cases lhs; auto simp: Let_def split: ekind.splits list.splits if_splits)

private lemma read_suffix_binary_left:
  assumes "read_suffix n tab records p lhs tokens = Some (e,rest)" "source_binary_expr e"
  shows "source_binary_expr lhs"
  using assms
proof (induction n arbitrary: lhs tokens)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have extend: "read_suffix n tab records p step ts = Some (e,rest) \<Longrightarrow>
      (source_binary_expr step \<Longrightarrow> source_binary_expr lhs) \<Longrightarrow> source_binary_expr lhs" for step ts
    using Suc.IH Suc.prems(2) by blast
  have not_possible: "read_suffix n tab records p step ts \<noteq> Some (e,rest)" if "\<not> source_binary_expr step"
    for step ts
    using Suc.IH Suc.prems(2) that by blast
  show ?case
  proof (cases tokens)
    case Nil
    then show ?thesis using Suc.prems by (subst (asm) read_suffix.simps(2); simp_all)
  next
    case (Cons tok tail)
    show ?thesis
    proof (cases tok)
      case (Group d body)
      have call: "read_suffix n tab records p (expr_node (call_node tab lhs args)) tail \<noteq> Some (e,rest)"
        for args by (rule not_possible[OF source_calls_not_binary])
      have index: "read_suffix n tab records p (expr_node (EIndex lhs arg)) tail \<noteq> Some (e,rest)"
        for arg by (rule not_possible; simp add: expr_node_def)
      show ?thesis using Suc.prems unfolding Cons Group
        apply (subst (asm) read_suffix.simps(2))
        by (cases d; auto simp: Let_def Option.bind_eq_Some_conv call index split: if_splits)
    next
      case (Atom kind word)
      have cast: "read_suffix n tab records p (expr_node (ECast lhs t)) us \<noteq> Some (e,rest)" for t us
        by (rule not_possible; simp add: expr_node_def)
      have field: "read_suffix n tab records p (expr_node (EField lhs f)) us \<noteq> Some (e,rest)" for f us
        by (rule not_possible; simp add: expr_node_def)
      have method: "read_suffix n tab records p (expr_node (EMethod lhs name tys args None)) us \<noteq> Some (e,rest)"
        for name tys args us by (rule not_possible; simp add: expr_node_def)
      have assignment: "read_suffix n tab records p (expr_node (EAssign lhs rhs)) us = Some (e,rest)
                     \<Longrightarrow> source_binary_expr lhs" for rhs us
        by (rule extend[of "expr_node (EAssign lhs rhs)" us]; simp add: expr_node_def)
      have compound: "read_suffix n tab records p (expr_node (EAssignOp op lhs rhs)) us = Some (e,rest)
                     \<Longrightarrow> source_binary_expr lhs" for op rhs us
        by (rule extend[of "expr_node (EAssignOp op lhs rhs)" us]; simp add: expr_node_def)
      have binary: "read_suffix n tab records p (expr_node (EBinOp op lhs rhs)) us = Some (e,rest)
                     \<Longrightarrow> source_binary_expr lhs" for op rhs us
        by (rule extend[of "expr_node (EBinOp op lhs rhs)" us]; simp add: expr_node_def)
      show ?thesis using Suc.prems unfolding Cons Atom
        apply (subst (asm) read_suffix.simps(2))
        by (cases kind; auto simp: Let_def Option.bind_eq_Some_conv cast field method
            dest: binary assignment compound split: if_splits option.splits list.splits member.splits prod.splits lexeme.splits delim.splits)
    qed
  qed
qed

lemma binary_tokens_know_context:
  "printed_token_names_known tab (binary_tokens p t) =
   printed_token_names_known tab (binary_tokens 0 t)"
  by (cases t; simp add: Let_def printed_token_names_known_def)

lemma binary_known_operands:
  assumes "printed_token_names_known tab (binary_tokens 0 a)"
    "printed_token_names_known tab (binary_tokens 0 b)"
  shows "printed_token_names_known tab (binary_tokens 0 (InfixValue op a b))"
proof -
  have a: "printed_token_names_known tab (binary_tokens (left_binding op) a)"
    by (subst binary_tokens_know_context; rule assms(1))
  have b: "printed_token_names_known tab (binary_tokens (right_binding op) b)"
    by (subst binary_tokens_know_context; rule assms(2))
  show ?thesis using a b
    by (simp add: printed_token_names_known_def list_all_append ty_sym_def)
qed

private lemma read_operator_found_spelling:
  assumes "read_operator s = Some (b,p)"
  shows "write_operator b = (s,p)"
proof -
  have "(s,(b,p)) \<in> set operators" by (rule map_of_SomeD[OF assms[unfolded read_operator_def]])
  then obtain op where "(s,(b,p)) = (case write_operator op of (a,j) \<Rightarrow> (a,(op,j)))"
    unfolding operators_def set_map image_def Let_def mem_Collect_eq by blast
  then show ?thesis by (cases "write_operator op"; simp)
qed

private lemma source_infix_children:
  assumes "source_binary_expr (infix_ast op left right)"
  shows "source_binary_expr left" "source_binary_expr right"
proof -
  have "source_binary_expr left \<and> source_binary_expr right"
  proof (cases op)
    case (OrdinaryInfix b)
    then show ?thesis using assms by (simp add: expr_node_def)
  next
    case (AssignmentInfix opt)
    show ?thesis using assms unfolding AssignmentInfix by (cases opt; simp add: expr_node_def)
  qed
  then show "source_binary_expr left" "source_binary_expr right" by simp_all
qed

private lemma read_binary_suffix_step:
  assumes read: "read_suffix (Suc n) tab records p lhs tokens = Some (e,rest)"
    and target: "source_binary_expr e"
  shows "(lhs = e \<and> tokens = rest) \<or>
    (\<exists>spelling tail op rhs after. tokens = Atom PunctTok spelling # tail \<and>
       infix_supported op \<and> p \<le> infix_strength op \<and>
       read_expr n tab records (right_binding op) tail = Some (rhs,after) \<and>
       read_suffix n tab records p (infix_ast op lhs rhs) after = Some (e,rest))"
proof -
  have not_possible: "read_suffix n tab records p step ts \<noteq> Some (e,rest)"
    if "\<not> source_binary_expr step" for step ts
  proof
    assume result: "read_suffix n tab records p step ts = Some (e,rest)"
    from read_suffix_binary_left[OF result target] that show False by simp
  qed
  show ?thesis
  proof (cases tokens)
    case Nil
    then show ?thesis using read by (subst (asm) read_suffix.simps(2); simp_all)
  next
    case (Cons tok tail)
    show ?thesis
    proof (cases tok)
      case (Group d body)
      have call: "read_suffix n tab records p (expr_node (call_node tab lhs args)) tail \<noteq> Some (e,rest)"
        for args by (rule not_possible[OF source_calls_not_binary])
      have index: "read_suffix n tab records p (expr_node (EIndex lhs arg)) tail \<noteq> Some (e,rest)"
        for arg by (rule not_possible; simp add: expr_node_def)
      show ?thesis using read unfolding Cons Group
        apply (subst (asm) read_suffix.simps(2))
        by (cases d; auto simp: Let_def Option.bind_eq_Some_conv call index split: if_splits)
    next
      case (Atom kind word)
      have cast: "read_suffix n tab records p (expr_node (ECast lhs t)) us \<noteq> Some (e,rest)" for t us
        by (rule not_possible; simp add: expr_node_def)
      have field: "read_suffix n tab records p (expr_node (EField lhs f)) us \<noteq> Some (e,rest)" for f us
        by (rule not_possible; simp add: expr_node_def)
      have method: "read_suffix n tab records p (expr_node (EMethod lhs name tys args None)) us \<noteq> Some (e,rest)"
        for name tys args us by (rule not_possible; simp add: expr_node_def)
      have source: "tokens = Atom kind word # tail" unfolding Cons Atom ..
      have witness: "?thesis" if form: "infix_supported kind_of_operator"
        and strength: "p \<le> infix_strength kind_of_operator"
        and tag: "kind = PunctTok"
        and operand: "read_expr n tab records (right_binding kind_of_operator) tail = Some (rhs,after)"
        and suffix: "read_suffix n tab records p (infix_ast kind_of_operator lhs rhs) after = Some (e,rest)"
        for kind_of_operator rhs after
        using source form strength tag operand suffix by blast
      have assignment: "?thesis"
        if tag: "kind = PunctTok" and prec: "p \<le> 1"
          and operand: "read_expr n tab records 1 tail = Some (rhs,after)"
          and suffix: "read_suffix n tab records p (expr_node (EAssign lhs rhs)) after = Some (e,rest)"
        for rhs after
        by (rule witness[of "AssignmentInfix None" rhs after]; use that in simp_all)
      have compound: "?thesis"
        if tag: "kind = PunctTok" and prec: "p \<le> 1" and known: "word \<in> assignment_tokens"
          and decoded: "read_operator (butlast word) = Some (b,q)"
          and operand: "read_expr n tab records 1 tail = Some (rhs,after)"
          and suffix: "read_suffix n tab records p (expr_node (EAssignOp b lhs rhs)) after = Some (e,rest)"
        for b q rhs after
      proof -
        have spelling: "word = butlast word @ ''=''" using known by (auto simp: assignment_tokens_def)
        have supported: "infix_supported (AssignmentInfix (Some b))"
          using known read_operator_found_spelling[OF decoded] spelling
          by (simp only: infix_supported.simps infix_spelling.simps fst_conv)
        show ?thesis by (rule witness[of "AssignmentInfix (Some b)" rhs after]; use supported that in simp_all)
      qed
      have binary: "?thesis"
        if tag: "kind = PunctTok" and prec: "p \<le> q" and decoded: "read_operator word = Some (b,q)"
          and operand: "read_expr n tab records (Suc q) tail = Some (rhs,after)"
          and suffix: "read_suffix n tab records p (expr_node (EBinOp b lhs rhs)) after = Some (e,rest)"
        for b q rhs after
        by (rule witness[of "OrdinaryInfix b" rhs after];
            use that read_operator_found_spelling[OF decoded] in simp_all)
      show ?thesis
      proof (cases kind)
        case PunctTok
        show ?thesis
        proof (cases "word = ''.'' \<and> p \<le> postfix_precedence")
          case True
          from read show ?thesis unfolding Cons Atom PunctTok
            apply (subst (asm) read_suffix.simps(2))
            using True
            by (auto simp: Let_def Option.bind_eq_Some_conv field method
                split: if_splits option.splits list.splits member.splits prod.splits lexeme.splits delim.splits)
        next
          case False
          note dot = False
          let ?assignment = "do {
            (rhs,after) \<leftarrow> read_expr n tab records 1 tail;
            if word = ''='' then read_suffix n tab records p (expr_node (EAssign lhs rhs)) after
            else case read_operator (butlast word) of
              Some (b,q) \<Rightarrow> read_suffix n tab records p (expr_node (EAssignOp b lhs rhs)) after
              | None \<Rightarrow> None
          }"
          let ?binary = "case read_operator word of
            Some (b,q) \<Rightarrow> if p \<le> q then do {
              (rhs,after) \<leftarrow> read_expr n tab records (Suc q) tail;
              read_suffix n tab records p (expr_node (EBinOp b lhs rhs)) after
            } else Some (lhs,tokens)
            | None \<Rightarrow> Some (lhs,tokens)"
          have selected: "(if p \<le> 1 \<and> word \<in> assignment_tokens then ?assignment else ?binary) = Some (e,rest)"
            using read unfolding Cons Atom PunctTok
            by (subst (asm) read_suffix.simps(2);
                simp only: Let_def list.case lexeme.case lex_kind.case if_not_P[OF dot] assignment_tokens_def)
          show ?thesis
          proof (cases "p \<le> 1 \<and> word \<in> assignment_tokens")
            case True
            have prec: "p \<le> 1" and op: "word \<in> assignment_tokens" using True by simp_all
            obtain rhs after where rhs: "read_expr n tab records 1 tail = Some (rhs,after)"
              and finish: "(if word = ''='' then read_suffix n tab records p (expr_node (EAssign lhs rhs)) after
                else case read_operator (butlast word) of
                  Some (b,q) \<Rightarrow> read_suffix n tab records p (expr_node (EAssignOp b lhs rhs)) after
                  | None \<Rightarrow> None) = Some (e,rest)"
              using selected unfolding if_P[OF True]
              by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
            show ?thesis
            proof (cases "word = ''=''")
              case True
              then have suffix: "read_suffix n tab records p (expr_node (EAssign lhs rhs)) after = Some (e,rest)"
                using finish by simp
              show ?thesis by (rule assignment[OF PunctTok prec rhs suffix])
            next
              case False
              obtain b q where read_op: "read_operator (butlast word) = Some (b,q)"
                and suffix: "read_suffix n tab records p (expr_node (EAssignOp b lhs rhs)) after = Some (e,rest)"
                using finish unfolding if_not_P[OF False]
                by (cases "read_operator (butlast word)"; auto split: prod.splits)
              show ?thesis by (rule compound[OF PunctTok prec op read_op rhs suffix])
            qed
          next
            case False
            have dispatch: "?binary = Some (e,rest)" using selected unfolding if_not_P[OF False] .
            show ?thesis
            proof (cases "read_operator word")
              case None
              then have "lhs = e \<and> tokens = rest" using dispatch by simp
              then show ?thesis by (rule disjI1)
            next
              case (Some pair)
              obtain b q where pair: "pair = (b,q)" by (cases pair)
              have op: "read_operator word = Some (b,q)" unfolding Some pair ..
              show ?thesis
              proof (cases "p \<le> q")
                case False
                then have "lhs = e \<and> tokens = rest" using dispatch by (simp only: op option.case prod.case if_not_P if_False option.inject prod.inject)
                then show ?thesis by (rule disjI1)
              next
                case True
                obtain rhs after where rhs: "read_expr n tab records (Suc q) tail = Some (rhs,after)"
                  and suffix: "read_suffix n tab records p (expr_node (EBinOp b lhs rhs)) after = Some (e,rest)"
                  using dispatch unfolding op option.case prod.case if_P[OF True]
                  by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
                show ?thesis by (rule binary[OF PunctTok True op rhs suffix])
              qed
            qed
          qed
        qed
      next
        case NameTok
        from read show ?thesis unfolding Cons Atom NameTok
          apply (subst (asm) read_suffix.simps(2))
          by (auto simp: Let_def Option.bind_eq_Some_conv cast split: if_splits)
      next
        case LiteralTok
        from read show ?thesis unfolding Cons Atom LiteralTok
          by (subst (asm) read_suffix.simps(2); simp add: Let_def)
      next
        case CommentTok
        from read show ?thesis unfolding Cons Atom CommentTok
          by (subst (asm) read_suffix.simps(2); simp add: Let_def)
      qed
    qed
  qed
qed

definition expression_form where
  "expression_form tab v e = (binary_tree_valid tab v \<and> binary_ast v = e \<and>
     printed_token_names_known tab (binary_tokens 0 v))"

private lemma read_source_binary_suffix:
  assumes read: "read_suffix n tab records p lhs tokens = Some (e,rest)"
    and target: "source_binary_expr e"
    and source: "list_all (source_token_valid tab) tokens"
    and initial: "expression_form tab v lhs"
    and operands: "\<And>fuel ctx ts rhs after. fuel < n \<Longrightarrow>
      read_expr fuel tab records ctx ts = Some (rhs,after) \<Longrightarrow> source_binary_expr rhs \<Longrightarrow>
      list_all (source_token_valid tab) ts \<Longrightarrow>
      \<exists>form. expression_form tab form rhs \<and> list_all (source_token_valid tab) after"
  shows "\<exists>form. expression_form tab form e \<and> list_all (source_token_valid tab) rest"
  using read source initial operands
proof (induction n arbitrary: lhs tokens v)
  case 0
  have same: "lhs = e \<and> tokens = rest" using "0.prems"(1) by simp
  show ?case
  proof (rule exI[of _ v])
    show "expression_form tab v e \<and> list_all (source_token_valid tab) rest"
      using same "0.prems"(2,3) by simp
  qed
next
  case (Suc n)
  from read_binary_suffix_step[OF Suc.prems(1) target] show ?case
  proof
    assume same: "lhs = e \<and> tokens = rest"
    show ?thesis
    proof (rule exI[of _ v])
      show "expression_form tab v e \<and> list_all (source_token_valid tab) rest"
        using same Suc.prems(2,3) by simp
    qed
  next
    assume "\<exists>spelling tail op rhs after. tokens = Atom PunctTok spelling # tail \<and>
       infix_supported op \<and> p \<le> infix_strength op \<and>
       read_expr n tab records (right_binding op) tail = Some (rhs,after) \<and>
       read_suffix n tab records p (infix_ast op lhs rhs) after = Some (e,rest)"
    then obtain spelling tail op rhs after where
      tokens: "tokens = Atom PunctTok spelling # tail" and op: "infix_supported op"
      and rhs: "read_expr n tab records (right_binding op) tail = Some (rhs,after)"
      and suffix: "read_suffix n tab records p (infix_ast op lhs rhs) after = Some (e,rest)"
      by blast
    have tail: "list_all (source_token_valid tab) tail" using Suc.prems(2) unfolding tokens by simp
    have supported: "source_binary_expr rhs"
      by (rule source_infix_children(2)[OF read_suffix_binary_left[OF suffix target]])
    obtain w where w: "expression_form tab w rhs" and after: "list_all (source_token_valid tab) after"
      using Suc.prems(4)[OF _ rhs supported tail] by auto
    have names: "printed_token_names_known tab (binary_tokens 0 (InfixValue op v w))"
      using Suc.prems(3) w unfolding expression_form_def by (blast intro: binary_known_operands)
    have both: "expression_form tab (InfixValue op v w) (infix_ast op lhs rhs)"
      using Suc.prems(3) w names op by (simp add: expression_form_def)
    show ?thesis
    proof (rule Suc.IH[OF suffix after both])
      fix fuel ctx ts y after
      assume "fuel < n" and rest: "read_expr fuel tab records ctx ts = Some (y,after)"
        "source_binary_expr y" "list_all (source_token_valid tab) ts"
      then have "fuel < Suc n" by simp
      show "\<exists>form. expression_form tab form y \<and> list_all (source_token_valid tab) after"
        by (rule Suc.prems(4)[OF \<open>fuel < Suc n\<close> rest])
    qed
  qed
qed

private lemma closure_not_binary:
  "read_closure n tab parser moved ts = Some (e,rest) \<Longrightarrow> \<not> source_binary_expr e"
  unfolding read_closure_def
  by (auto simp: Option.bind_eq_Some_conv expr_node_def split: prod.splits)

private lemma trait_call_not_binary:
  assumes "read_trait_call n tab parser ts = Some (e,rest)"
  shows "\<not> source_binary_expr e"
proof -
  have known: "map_option (\<lambda>xs. (expr_node (ETraitCall tr t name tys xs),r)) (whole parser body) =
         Some (e,rest) \<Longrightarrow> \<not> source_binary_expr e" for tr t name tys r body
    by (cases "whole parser body"; auto simp: expr_node_def)
  obtain pieces after where angles: "ty_open_angles ts = Some (pieces,after)" using assms
    unfolding read_trait_call_def by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  note opened = assms[unfolded read_trait_call_def, simplified angles Option.bind.simps prod.case]
  obtain t tr where parts: "ty_parts (token_name ''as'') pieces = [t,tr]" using opened
    by (cases "ty_parts (token_name ''as'') pieces"; auto split: list.splits)
  note required = opened[simplified parts list.case]
  obtain target trait after_name name tail tys then_alt where
    target: "whole (read_type n tab) t = Some target"
      "whole (read_path tab) tr = Some trait"
      "after_token (ty_sym ''::'') after = Some after_name"
      "take_name tab after_name = Some (name,tail)"
      "generic_args n tab tail = Some (tys,then_alt)"
    using required by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  note ready = required[simplified target Option.bind.simps prod.case]
  obtain payload more where shape: "then_alt = Group Round payload # more"
    using ready by (cases then_alt; auto split: lexeme.splits delim.splits)
  show ?thesis by (rule known[OF ready[unfolded shape list.case lexeme.case delim.case]])
qed


private lemma if_condition_not_binary:
  assumes "read_if_condition n tab c strong ts = Some (branch,tail)"
  shows "\<not> source_binary_node (branch yes alt)"
  using assms unfolding read_if_condition_def Let_def
  by (auto simp: map_option_eq_Some apfst_def split: if_splits option.splits prod.splits)

private lemma panic_macro_delimiter:
  assumes "ty_starts (ty_sym ''!'') ts"
  obtains tail where "ts = ty_sym ''!'' # tail"
proof -
  have same: "ty_same_atom (ty_sym ''!'') t \<Longrightarrow> t = ty_sym ''!''" for t
    by (cases t; simp add: ty_sym_def)
  show thesis using assms by (cases ts; auto dest: same intro: that)
qed

private lemma read_name_or_punctuation_binary_prefix:
  fixes parser :: "expr reader"
  assumes read: "read_prefix (Suc k) tab records (Atom kind word # following) = Some (e,rest)"
    and no_literal: "read_lit (Atom kind word) = None"
    and good: "source_binary_expr e"
  shows "source_path_expression_reader (ty_fuel (Atom kind word # following)) tab records (read_expr k tab True 0)
          (Atom kind word # following) = Some (e,rest) \<or>
    (\<exists>op operand. read_expr k tab records unary_precedence following = Some (operand,rest) \<and>
        e = expr_node (EUnOp op operand)) \<or>
    (\<exists>m operand ts. take_mut following = (m,ts) \<and>
        read_expr k tab records unary_precedence ts = Some (operand,rest) \<and>
        e = expr_node (EBorrow m operand)) \<or>
    (\<exists>args node. kind = NameTok \<and> word = ''panic'' \<and> following = ty_sym ''!'' # Group Round args # rest \<and>
        parse_panic args = Some node \<and> e = expr_node node)"
proof -
  let ?input = "Atom kind word # following"
  have if_bad: "read_if_condition n tab c strong ts = Some (branch,tail) \<Longrightarrow>
        \<not> source_binary_expr (expr_node (branch yes alt))" for n c strong ts branch tail yes alt
    using if_condition_not_binary by (simp add: expr_node_def)
  show ?thesis
  proof (cases "kind = NameTok \<and> word = ''panic'' \<and> ty_starts (ty_sym ''!'') following")
    case True
    have kind: "kind = NameTok" and word: "word = ''panic''" and bang: "ty_starts (ty_sym ''!'') following"
      using True by simp_all
    obtain after where following: "following = ty_sym ''!'' # after" by (rule panic_macro_delimiter[OF bang])
    have parsed: "(case after of Group Round args # tail \<Rightarrow>
        map_option (\<lambda>node. (expr_node node, tail)) (parse_panic args) | _ \<Rightarrow> None) = Some (e,rest)"
      using read unfolding kind word following
      by (subst (asm) read_prefix.simps(2); simp add: Let_def read_lit_def ty_sym_def del: read_prefix.simps)
    show ?thesis
      using parsed unfolding kind word following
      by (cases after; auto simp: map_option_eq_Some split: lexeme.splits delim.splits)
  next
    case False
    show ?thesis using read good False
      apply (subst (asm) read_prefix.simps(2))
      apply (simp only: Let_def list.case lexeme.case option.case no_literal)
      apply (fold source_path_expression_reader_def)
      by (cases kind; auto simp: Option.bind_eq_Some_conv map_option_eq_Some expr_node_def apfst_def comp_def
         dest: closure_not_binary trait_call_not_binary if_bad
         split: if_splits option.splits list.splits prod.splits lexeme.splits delim.splits)
  qed
qed

private lemma read_binary_prefix_origin:
  assumes read: "read_prefix (Suc k) tab records tokens = Some (e,rest)"
    and good: "source_binary_expr e"
  obtains tok l where "tokens = tok # rest" "read_lit tok = Some l" "e = expr_node (ELit l)"
     | "source_path_expression_reader (ty_fuel tokens) tab records (read_expr k tab True 0) tokens = Some (e,rest)"
     | tag word following op operand where "tokens = Atom tag word # following"
           "read_expr k tab records unary_precedence following = Some (operand,rest)" "e = expr_node (EUnOp op operand)"
     | tag word following m operand ts where "tokens = Atom tag word # following"
           "take_mut following = (m,ts)" "read_expr k tab records unary_precedence ts = Some (operand,rest)"
           "e = expr_node (EBorrow m operand)"
     | body es where "tokens = Group Square body # rest"
           "whole (delimited_list (Suc (length body)) (read_expr k tab True 0)) body = Some es"
           "e = expr_node (EArray es)"
     | body es where "tokens = Group Round body # rest"
           "whole (delimited_list (Suc (length body)) (read_expr k tab True 0)) body = Some es"
           "e = expr_node (ETuple es)"
     | body remaining where "tokens = Group Round body # rest"
           "read_expr k tab True 0 body = Some (e,remaining)"
     | args node where "tokens = token_name ''panic'' # ty_sym ''!'' # Group Round args # rest"
           "parse_panic args = Some node" "e = expr_node node"
proof -
  obtain tok following where tokens: "tokens = tok # following" using read by (cases tokens; simp)
  show ?thesis
  proof (cases "read_lit tok")
    case (Some l)
    have result: "e = expr_node (ELit l) \<and> following = rest"
      using read unfolding tokens
      by (subst (asm) read_prefix.simps(2); simp add: Some del: read_prefix.simps)
    show ?thesis by (rule that(1)[of tok l]; use tokens result Some in simp_all)
  next
    case None
    show ?thesis
    proof (cases tok)
      case (Atom tag word)
      have result:
        "source_path_expression_reader (ty_fuel tokens) tab records (read_expr k tab True 0) tokens = Some (e,rest) \<or>
         (\<exists>op operand. read_expr k tab records unary_precedence following = Some (operand,rest) \<and>
           e = expr_node (EUnOp op operand)) \<or>
         (\<exists>m operand ts. take_mut following = (m,ts) \<and>
           read_expr k tab records unary_precedence ts = Some (operand,rest) \<and>
           e = expr_node (EBorrow m operand)) \<or>
         (\<exists>args node. tag = NameTok \<and> word = ''panic'' \<and> following = ty_sym ''!'' # Group Round args # rest \<and>
          parse_panic args = Some node \<and> e = expr_node node)"
        unfolding tokens Atom
        by (rule read_name_or_punctuation_binary_prefix[OF read[unfolded tokens Atom] None[unfolded Atom] good])
      from result show ?thesis
      proof (elim disjE)
        assume "source_path_expression_reader (ty_fuel tokens) tab records (read_expr k tab True 0) tokens = Some (e,rest)"
        then show ?thesis by (rule that(2))
      next
        assume "\<exists>op operand. read_expr k tab records unary_precedence following = Some (operand,rest) \<and>
          e = expr_node (EUnOp op operand)"
        then obtain op operand where inner: "read_expr k tab records unary_precedence following = Some (operand,rest)"
          and equal: "e = expr_node (EUnOp op operand)" by blast
        have shape: "tokens = Atom tag word # following" by (simp only: tokens Atom)
        show ?thesis by (rule that(3)[OF shape inner equal])
      next
        assume "\<exists>m operand ts. take_mut following = (m,ts) \<and>
          read_expr k tab records unary_precedence ts = Some (operand,rest) \<and>
          e = expr_node (EBorrow m operand)"
        then obtain m operand ts where mode: "take_mut following = (m,ts)"
          and inner: "read_expr k tab records unary_precedence ts = Some (operand,rest)"
          and equal: "e = expr_node (EBorrow m operand)" by blast
        have shape: "tokens = Atom tag word # following" by (simp only: tokens Atom)
        show ?thesis by (rule that(4)[OF shape mode inner equal])
      next
        assume "\<exists>args node. tag = NameTok \<and> word = ''panic'' \<and> following = ty_sym ''!'' # Group Round args # rest \<and>
          parse_panic args = Some node \<and> e = expr_node node"
        then obtain args node where tag: "tag = NameTok" "word = ''panic''"
          "following = ty_sym ''!'' # Group Round args # rest"
          and parse: "parse_panic args = Some node" and eq: "e = expr_node node" by blast
        have shape: "tokens = token_name ''panic'' # ty_sym ''!'' # Group Round args # rest"
          unfolding tokens Atom tag token_name_def ..
        show ?thesis by (rule that(8)[OF shape parse eq])
      qed
    next
      case (Group d body)
      show ?thesis
      proof (cases d)
        case Curly
        then show ?thesis using read good unfolding tokens Group Curly
          apply (subst (asm) read_prefix.simps(2))
          using None[unfolded Group Curly]
          by (auto simp: Let_def expr_node_def map_option_eq_Some del: read_prefix.simps)
      next
        case Square
        obtain es where args:
          "whole (delimited_list (Suc (length body)) (read_expr k tab True 0)) body = Some es"
          and equal: "e = expr_node (EArray es)" "following = rest"
          using read unfolding tokens Group Square
          apply (subst (asm) read_prefix.simps(2))
          using None[unfolded Group Square]
          by (auto simp: Let_def map_option_eq_Some del: read_prefix.simps)
        show ?thesis by (rule that(5)[OF _ args equal(1)]; simp only: tokens Group Square equal(2))
      next
        case Round
        obtain es where args:
          "whole (delimited_list (Suc (length body)) (read_expr k tab True 0)) body = Some es"
          and result:
            "(case es of [x] \<Rightarrow> Some ((if body \<noteq> [] \<and> last body = ty_sym '',''
                                      then expr_node (ETuple [x]) else x), following)
               | _ \<Rightarrow> Some (expr_node (ETuple es), following)) = Some (e,rest)"
          using read unfolding tokens Group Round
          apply (subst (asm) read_prefix.simps(2))
          using None[unfolded Group Round]
          by (auto simp only: Let_def list.case lexeme.case delim.case option.case Option.bind_eq_Some_conv)
        have equal: "following = rest" using result by (cases es; auto split: list.splits if_splits)
        have body: "tokens = Group Round body # rest" by (simp only: tokens Group Round equal)
        have cases: "e = expr_node (ETuple es) \<or> es = [e]"
          using result by (cases es; auto split: list.splits if_splits)
        from cases show ?thesis
        proof
          assume "e = expr_node (ETuple es)"
          then show ?thesis by (rule that(6)[OF body args])
        next
          assume same: "es = [e]"
          obtain remaining where sub: "read_expr k tab True 0 body = Some (e,remaining)"
          proof -
            have "body \<noteq> []" using args unfolding same by (cases body; simp add: whole_def)
            then obtain first rest where cons: "body = first # rest" by (cases body; auto)
            have parsed: "delimited_list (Suc (length body)) (read_expr k tab True 0) body = Some ([e],[])"
              using args unfolding same whole_def by (auto split: option.splits prod.splits list.splits)
            then obtain got remaining where child: "read_expr k tab True 0 body = Some (got,remaining)"
              unfolding cons by (auto simp: Option.bind_eq_Some_conv)
            have "got = e" using parsed unfolding cons
              by (auto simp: child[unfolded cons] map_option_eq_Some split: prod.splits if_splits)
            then show thesis using child that by blast
          qed
          show ?thesis by (rule that(7)[OF body sub])
        qed
      qed
    qed
  qed
qed

private lemma delimited_list_source_images:
  assumes parsed: "delimited_list n reader tokens = Some (xs,rest)"
    and input: "list_all (source_token_valid tab) tokens" and output_ok: "list_all supported xs"
    and element: "\<And>ts x more. reader ts = Some (x,more) \<Longrightarrow> supported x \<Longrightarrow>
        list_all (source_token_valid tab) ts \<Longrightarrow>
        \<exists>f. good f \<and> item_ast f = x \<and> list_all (source_token_valid tab) more"
  shows "\<exists>fs. list_all good fs \<and> map item_ast fs = xs \<and> list_all (source_token_valid tab) rest"
  using parsed input output_ok
proof (induction n arbitrary: tokens xs rest)
  case 0
  have "tokens = [] \<and> xs = [] \<and> rest = []" using "0.prems"(1) by (cases tokens; auto)
  then show ?case by (intro exI[of _ "[]"]; simp)
next
  case (Suc n)
  show ?case
  proof (cases "tokens = []")
    case True
    then show ?thesis using Suc.prems(1) by (intro exI[of _ "[]"]; simp)
  next
    case False
    obtain x after where item: "reader tokens = Some (x,after)"
      using Suc.prems(1) False by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
    show ?thesis
    proof (cases "ty_starts (ty_sym '','') after")
      case True
      obtain tail where tail: "delimited_list n reader (tl after) = Some (tail,rest)" and xs: "xs = x # tail"
        using Suc.prems(1) False item True by (auto simp: map_option_eq_Some apfst_def split: prod.splits)
      have valid: "supported x" "list_all supported tail" using Suc.prems(3) unfolding xs by simp_all
      obtain f where f: "good f" "item_ast f = x" and after: "list_all (source_token_valid tab) after"
        using element[OF item valid(1) Suc.prems(2)] by blast
      have tail_valid: "list_all (source_token_valid tab) (tl after)" using after by (cases after; simp)
      obtain fs where fs: "list_all good fs" "map item_ast fs = tail" and rest: "list_all (source_token_valid tab) rest"
        using Suc.IH[OF tail tail_valid valid(2)] by blast
      show ?thesis using f fs rest unfolding xs by (intro exI[of _ "f # fs"]; simp)
    next
      case False
      have xs: "xs = [x] \<and> rest = after"
        using Suc.prems(1) \<open>tokens \<noteq> []\<close> item False by simp
      have valid: "supported x" using Suc.prems(3) xs by simp
      obtain f where f: "good f" "item_ast f = x" and after: "list_all (source_token_valid tab) after"
        using element[OF item valid Suc.prems(2)] by blast
      show ?thesis using f xs after by (intro exI[of _ "[f]"]; simp)
    qed
  qed
qed

lemma read_complete_delimited_source_images:
  assumes parsed: "whole (delimited_list k reader) ts = Some xs"
    and input: "list_all (source_token_valid tab) ts" and output_ok: "list_all supported xs"
    and element: "\<And>ts x more. reader ts = Some (x,more) \<Longrightarrow> supported x \<Longrightarrow>
        list_all (source_token_valid tab) ts \<Longrightarrow>
        \<exists>f. good f \<and> item_ast f = x \<and> list_all (source_token_valid tab) more"
  shows "\<exists>fs. list_all good fs \<and> map item_ast fs = xs"
proof -
  have all: "delimited_list k reader ts = Some (xs,[])"
    using parsed unfolding whole_def by (auto split: option.splits prod.splits list.splits)
  show ?thesis using delimited_list_source_images[OF all input output_ok element] by simp
qed

private lemma source_binary_path_kind:
  assumes read: "source_path_expression_reader n tab records parser ts = Some (e,rest)"
    and supported: "source_binary_expr e"
  shows "(\<exists>i. e = expr_node (EVar (Raw i))) \<or> (\<exists>p. e = expr_node (EPath p []))"
proof -
  have plain: "source_binary_expr (make_path_expr tab p tys) \<Longrightarrow>
     (\<exists>i. make_path_expr tab p tys = expr_node (EVar (Raw i))) \<or>
     (\<exists>path. make_path_expr tab p tys = expr_node (EPath path []))" for p tys
    unfolding make_path_expr_def expr_node_def
    by (cases p; auto split: list.splits)
  note expanded = read[unfolded source_path_expression_reader_def]
  obtain p next_tokens where path: "read_path tab ts = Some (p,next_tokens)"
    using expanded by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  note after_path = expanded[simplified path Option.bind.simps prod.case]
  obtain tys r where generic: "generic_args n tab next_tokens = Some (tys,r)"
    using after_path by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  note after_generic = after_path[simplified generic Option.bind.simps prod.case]
  have no_association: "\<not> (tys \<noteq> [] \<and> ty_starts (ty_sym ''::'') r)"
    using after_generic supported
    by (auto simp: expr_node_def map_option_eq_Some split: prod.splits if_splits)
  note after_association = after_generic[simplified no_association if_False]
  have e: "e = make_path_expr tab p tys"
  proof (cases r)
    case Nil
    then show ?thesis using after_association by simp
  next
    case (Cons tok tail)
    show ?thesis
    proof (cases tok)
      case (Atom kind name)
      then show ?thesis using after_association unfolding Cons by simp
    next
      case (Group d fields)
      show ?thesis using after_association supported unfolding Cons Group
        by (cases d; auto simp: expr_node_def map_option_eq_Some split: if_splits)
    qed
  qed
  from plain[of p tys] supported show ?thesis unfolding e by blast
qed

private lemma literal_token_expression_form:
  assumes read: "read_lit tok = Some l" and valid: "source_token_valid tab tok"
  shows "\<exists>f. expression_form tab f (expr_node (ELit l))"
proof -
  have prefix: "read_prefix (Suc 0) tab True [tok] = Some (expr_node (ELit l),[])"
    by (subst read_prefix.simps(2); simp add: read del: read_prefix.simps)
  have expr: "read_expr 2 tab True 0 [tok] = Some (expr_node (ELit l),[])"
    by (simp only: numeral_eq_Suc; simp add: prefix del: read_prefix.simps)
  have tokens: "list_all (source_token_valid tab) [tok]" using valid by simp
  from read_expression_literal_form[OF expr tokens] show ?thesis unfolding expression_form_def by blast
qed

private lemma source_valid_group_children:
  "source_token_valid tab (Group d body) \<Longrightarrow> list_all (source_token_valid tab) body"
  by (simp add: list_all_iff source_token_valid_def)

private definition expression_children_ready where
  "expression_children_ready tab f =
    (binary_tree_valid tab f \<and> printed_token_names_known tab (binary_tokens 0 f))"

private lemma binary_expression_children:
  assumes read: "whole (delimited_list (Suc (length body)) (read_expr n tab True 0)) body = Some es"
    and valid: "list_all (source_token_valid tab) body"
    and supported: "list_all source_binary_expr es"
    and recurse: "\<And>e us after. read_expr n tab True 0 us = Some (e,after) \<Longrightarrow>
      source_binary_expr e \<Longrightarrow> list_all (source_token_valid tab) us \<Longrightarrow>
      \<exists>f. expression_form tab f e \<and> list_all (source_token_valid tab) after"
  shows "\<exists>fs. list_all (expression_children_ready tab) fs \<and> map binary_ast fs = es"
proof (rule read_complete_delimited_source_images[OF read valid supported])
  fix us e after
  assume parse: "read_expr n tab True 0 us = Some (e,after)"
    and ok: "source_binary_expr e" and source: "list_all (source_token_valid tab) us"
  show "\<exists>f. expression_children_ready tab f \<and> binary_ast f = e \<and> list_all (source_token_valid tab) after"
    using recurse[OF parse ok source] unfolding expression_form_def expression_children_ready_def by blast
qed

private lemma binary_array_tree_form:
  assumes all: "list_all (expression_children_ready tab) fs" and same: "map binary_ast fs = es"
  shows "expression_form tab (ArrayValues fs) (expr_node (EArray es))"
proof -
  have images: "list_all (printed_token_names_known tab) (map (binary_tokens 0) fs)"
    using all unfolding expression_children_ready_def by (auto simp: list_all_iff)
  have names: "printed_token_names_known tab (binary_tokens 0 (ArrayValues fs))"
    using parameter_list_tokens_known[OF images]
    by (simp add: printed_token_names_known_def)
  have valid: "list_all (binary_tree_valid tab) fs"
    using all unfolding expression_children_ready_def by (auto simp: list_all_iff)
  show ?thesis using same names valid by (simp add: expression_form_def)
qed

private lemma binary_tuple_tree_form:
  assumes all: "list_all (expression_children_ready tab) fs" and same: "map binary_ast fs = es"
    and nonempty: "es \<noteq> []"
  shows "expression_form tab (TupleValues fs) (expr_node (ETuple es))"
proof -
  have images: "list_all (printed_token_names_known tab) (map (binary_tokens 0) fs)"
    using all unfolding expression_children_ready_def by (auto simp: list_all_iff)
  have names: "printed_token_names_known tab (binary_tokens 0 (TupleValues fs))"
    using parameter_list_tokens_known[OF images]
    by (simp add: tuple_argument_tokens_def printed_token_names_known_def list_all_append ty_sym_def)
  have valid: "list_all (binary_tree_valid tab) fs" and fs: "fs \<noteq> []"
    using all same nonempty unfolding expression_children_ready_def by (auto simp: list_all_iff)
  show ?thesis using same names valid fs by (simp add: expression_form_def)
qed

private lemma binary_unary_tree_form:
  assumes "expression_form tab f e"
  shows "expression_form tab (UnaryValue op f) (expr_node (EUnOp op e))"
proof -
  have lookup: "printed_token_names_known tab (binary_tokens 0 f)" using assms by (simp add: expression_form_def)
  have names: "printed_token_names_known tab (binary_tokens unary_precedence f)"
    by (subst binary_tokens_know_context; rule lookup)
  show ?thesis using assms names
    by (simp add: expression_form_def Let_def printed_token_names_known_def ty_sym_def)
qed

lemma take_mut_source_tokens:
  assumes out: "take_mut following = (m,ts)"
  shows "following = borrow_mode_tokens m @ ts"
proof (cases following)
  case Nil
  then show ?thesis using out by (simp add: borrow_mode_tokens_def)
next
  case (Cons first rest)
  have read: "take_mut (first # rest) = (m,ts)" using out unfolding Cons .
  have "first # rest = borrow_mode_tokens m @ ts"
  proof (cases first)
    case (Atom kind word)
    show ?thesis using read unfolding Atom
      by (cases kind; auto simp: borrow_mode_tokens_def split: if_splits)
  next
    case (Group d args)
    show ?thesis using read unfolding Group by (simp add: borrow_mode_tokens_def)
  qed
  then show ?thesis unfolding Cons .
qed

private lemma binary_borrow_tree_form:
  assumes sub: "expression_form tab f e"
    and mut: "printed_token_names_known tab (borrow_mode_tokens m)"
  shows "expression_form tab (BorrowValue m f) (expr_node (EBorrow m e))"
proof -
  have lookup: "printed_token_names_known tab (binary_tokens 0 f)" using sub by (simp add: expression_form_def)
  have names: "printed_token_names_known tab (binary_tokens (Suc unary_precedence) f)"
    by (subst binary_tokens_know_context; rule lookup)
  show ?thesis using sub names mut
    by (simp add: expression_form_def Let_def printed_token_names_known_def list_all_append ty_sym_def)
qed

private lemma source_macro_tree_form:
  assumes source: "list_all (source_token_valid tab) (token_name ''panic'' # ty_sym ''!'' # Group Round args # rest)"
    and read: "parse_panic args = Some node"
  shows "\<exists>f. expression_form tab f (expr_node node) \<and> list_all (source_token_valid tab) rest"
proof -
  have group: "source_token_valid tab (Group Round args)" and rest: "list_all (source_token_valid tab) rest"
    using source by simp_all
  have known: "list_all (source_token_valid tab) args" by (rule source_valid_group_children[OF group])
  have image: "\<exists>m. node = EPanic m \<and> panic_literal_valid m \<and> panic_literal_tokens m = args"
  proof (cases args)
    case Nil
    with read show ?thesis
      by (intro exI[of _ None]; simp add: parse_panic_def panic_literal_valid_def panic_literal_tokens_def)
  next
    case (Cons tok ts)
    obtain word bytes where args: "args = [Atom LiteralTok word]"
      and decode: "read_literal_text word = Some (LStr bytes)"
      and node: "node = EPanic (Some (MacroStringLiteral (source_bytes word) bytes))"
      using read unfolding Cons
      by (cases ts; cases tok; auto simp: parse_panic_def split: lex_kind.splits option.splits lit.splits)
    have raw: "macro_string_token_valid word" using known decode unfolding args
      by (simp add: source_token_valid_def)
    have bytes: "source_chars (source_bytes word) = word"
      by (induction word; simp add: source_bytes_def source_chars_def char_of_byte_def byte_of_char_def unat_of_nat)
    show ?thesis using raw decode node
      by (intro exI[of _ "Some (MacroStringLiteral (source_bytes word) bytes)"];
          simp add: args panic_literal_valid_def panic_literal_tokens_def bytes)
  qed
  obtain m where m: "node = EPanic m" "panic_literal_valid m" "panic_literal_tokens m = args"
    using image by blast
  have prefix: "token_name ''panic'' # ty_sym ''!'' # Group Round args # rest = panic_value_tokens m @ rest"
    unfolding panic_value_tokens_def m(3) by simp
  have names: "printed_token_names_known tab (panic_value_tokens m)"
    by (rule source_prefix_names_known[OF source prefix])
  show ?thesis
    using m names rest by (intro exI[of _ "PanicValue m"]; simp add: expression_form_def)
qed

lemma read_source_binary_expression_form:
  assumes read: "read_expr n tab records p tokens = Some (e,rest)" and ordinary: "source_binary_expr e"
    and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>f. expression_form tab f e \<and> list_all (source_token_valid tab) rest"
  using read ordinary source
proof (induction n arbitrary: records p tokens e rest rule: less_induct)
  case (less n)
  obtain k where n: "n = Suc k" using less.prems(1) by (cases n; auto)
  obtain base tail where prefix: "read_prefix k tab records tokens = Some (base,tail)"
    and suffix: "read_suffix k tab records p base tail = Some (e,rest)"
    using less.prems(1) unfolding n by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have base: "source_binary_expr base" by (rule read_suffix_binary_left[OF suffix less.prems(2)])
  obtain m where k: "k = Suc m" using prefix by (cases k; auto)
  have small: "m < n" unfolding n k by simp
  have child: "\<And>r q us y after. read_expr m tab r q us = Some (y,after) \<Longrightarrow>
       source_binary_expr y \<Longrightarrow> list_all (source_token_valid tab) us \<Longrightarrow>
       \<exists>f. expression_form tab f y \<and> list_all (source_token_valid tab) after" by (rule less.IH[OF small])
  obtain path where initial: "expression_form tab path base" and tail: "list_all (source_token_valid tab) tail"
  proof -
    from prefix[unfolded k] base show thesis
    proof (rule read_binary_prefix_origin)
      fix tok l
      assume tokens: "tokens = tok # tail" and l: "read_lit tok = Some l" and same: "base = expr_node (ELit l)"
      have src: "source_token_valid tab tok" and tail: "list_all (source_token_valid tab) tail"
        using less.prems(3) unfolding tokens by simp_all
      obtain f where f: "expression_form tab f (expr_node (ELit l))"
        using literal_token_expression_form[OF l src] by blast
      show thesis by (rule that[OF f[folded same] tail])
    next
      assume input: "source_path_expression_reader (ty_fuel tokens) tab records (read_expr m tab True 0)
         tokens = Some (base,tail)"
      from source_binary_path_kind[OF input base] show thesis
      proof
        assume "\<exists>i. base = expr_node (EVar (Raw i))"
        then obtain i where raw: "base = expr_node (EVar (Raw i))" by blast
        obtain f where f: "expression_form tab f base" "list_all (source_token_valid tab) tail"
          using source_path_variable_form[OF input[unfolded raw] less.prems(3)]
          unfolding raw expression_form_def by blast
        show thesis by (rule that[OF f])
      next
        assume "\<exists>p. base = expr_node (EPath p [])"
        then obtain p where path: "base = expr_node (EPath p [])" by blast
        obtain f where f: "expression_path_valid tab f" "expression_path_ast f = base"
          "printed_token_names_known tab (expression_path_tokens f)" "list_all (source_token_valid tab) tail"
          unfolding path by (rule source_path_value_image[OF input[unfolded path] less.prems(3)])
        have "expression_form tab (PathValue f) base" using f(1,2,3) unfolding expression_form_def by simp
        then show thesis by (rule that[OF _ f(4)])
      qed
    next
      fix tag word following op operand
      assume shape: "tokens = Atom tag word # following"
        and read: "read_expr m tab records unary_precedence following = Some (operand,tail)"
        and base_shape: "base = expr_node (EUnOp op operand)"
      have supported: "source_binary_expr operand" using base by (simp add: base_shape expr_node_def)
      have source: "list_all (source_token_valid tab) following" using less.prems(3) unfolding shape by simp
      obtain f where sub: "expression_form tab f operand" and tail: "list_all (source_token_valid tab) tail"
        using child[OF read supported source] by blast
      have f: "expression_form tab (UnaryValue op f) base"
        unfolding base_shape by (rule binary_unary_tree_form[OF sub])
      show thesis by (rule that[OF f tail])
    next
      fix tag word following mode operand ts
      assume shape: "tokens = Atom tag word # following"
        and mode: "take_mut following = (mode,ts)"
        and read: "read_expr m tab records unary_precedence ts = Some (operand,tail)"
        and base_shape: "base = expr_node (EBorrow mode operand)"
      have supported: "source_binary_expr operand" using base by (simp add: base_shape expr_node_def)
      have source: "list_all (source_token_valid tab) following" using less.prems(3) unfolding shape by simp
      have tokens: "following = borrow_mode_tokens mode @ ts" by (rule take_mut_source_tokens[OF mode])
      have mut: "printed_token_names_known tab (borrow_mode_tokens mode)"
        by (rule source_prefix_names_known[OF source tokens])
      have ts: "list_all (source_token_valid tab) ts" using source unfolding tokens by (simp add: list_all_append)
      obtain f where sub: "expression_form tab f operand" and tail: "list_all (source_token_valid tab) tail"
        using child[OF read supported ts] by blast
      have f: "expression_form tab (BorrowValue mode f) base"
        unfolding base_shape by (rule binary_borrow_tree_form[OF sub mut])
      show thesis by (rule that[OF f tail])
    next
      fix body es
      assume shape: "tokens = Group Square body # tail"
        and parsed: "whole (delimited_list (Suc (length body)) (read_expr m tab True 0)) body = Some es"
        and base_shape: "base = expr_node (EArray es)"
      have supported: "list_all source_binary_expr es" using base by (simp add: base_shape expr_node_def)
      have group: "source_token_valid tab (Group Square body)" and tail: "list_all (source_token_valid tab) tail"
        using less.prems(3) unfolding shape by simp_all
      have children: "\<exists>fs. list_all (expression_children_ready tab) fs \<and> map binary_ast fs = es"
      proof (rule binary_expression_children[OF parsed source_valid_group_children[OF group] supported])
        fix y us after
        assume "read_expr m tab True 0 us = Some (y,after)" "source_binary_expr y"
          "list_all (source_token_valid tab) us"
        then show "\<exists>f. expression_form tab f y \<and> list_all (source_token_valid tab) after"
          by (rule child)
      qed
      obtain fs where fs: "list_all (expression_children_ready tab) fs" "map binary_ast fs = es"
        using children by blast
      show thesis by (rule that[OF binary_array_tree_form[OF fs, folded base_shape] tail])
    next
      fix body es
      assume shape: "tokens = Group Round body # tail"
        and parsed: "whole (delimited_list (Suc (length body)) (read_expr m tab True 0)) body = Some es"
        and base_shape: "base = expr_node (ETuple es)"
      have supported: "list_all source_binary_expr es" and nonempty: "es \<noteq> []"
        using base by (simp_all add: base_shape expr_node_def)
      have group: "source_token_valid tab (Group Round body)" and tail: "list_all (source_token_valid tab) tail"
        using less.prems(3) unfolding shape by simp_all
      have children: "\<exists>fs. list_all (expression_children_ready tab) fs \<and> map binary_ast fs = es"
      proof (rule binary_expression_children[OF parsed source_valid_group_children[OF group] supported])
        fix y us after
        assume "read_expr m tab True 0 us = Some (y,after)" "source_binary_expr y"
          "list_all (source_token_valid tab) us"
        then show "\<exists>f. expression_form tab f y \<and> list_all (source_token_valid tab) after"
          by (rule child)
      qed
      obtain fs where fs: "list_all (expression_children_ready tab) fs" "map binary_ast fs = es"
        using children by blast
      show thesis by (rule that[OF binary_tuple_tree_form[OF fs nonempty, folded base_shape] tail])
    next
      fix body remaining
      assume shape: "tokens = Group Round body # tail"
        and inner: "read_expr m tab True 0 body = Some (base,remaining)"
      have group: "source_token_valid tab (Group Round body)" and tail: "list_all (source_token_valid tab) tail"
        using less.prems(3) unfolding shape by simp_all
      obtain f where f: "expression_form tab f base"
        using child[OF inner base source_valid_group_children[OF group]] by blast
      show thesis by (rule that[OF f tail])
    next
      fix args node
      assume shape: "tokens = token_name ''panic'' # ty_sym ''!'' # Group Round args # tail"
        and parse: "parse_panic args = Some node" and base: "base = expr_node node"
      obtain f where form: "expression_form tab f base" and rest: "list_all (source_token_valid tab) tail"
        using source_macro_tree_form[OF less.prems(3)[unfolded shape] parse] unfolding base by blast
      show thesis by (rule that[OF form rest])
    qed
  qed
  show ?case
  proof (rule read_source_binary_suffix[OF suffix less.prems(2) tail initial])
    fix j q us y remain
    assume j: "j < k" and steps: "read_expr j tab records q us = Some (y,remain)"
      "source_binary_expr y" "list_all (source_token_valid tab) us"
    have small: "j < n" using j unfolding n by simp
    show "\<exists>f. expression_form tab f y \<and> list_all (source_token_valid tab) remain"
      by (rule less.IH[OF small steps])
  qed
qed

private lemma condition_makes_block:
  assumes "read_if_condition k tab c strong ts = Some (branch,tail)"
  shows "block_expression (expr_node (branch b alt))"
  using assms unfolding read_if_condition_def Let_def block_expression.simps
  by (auto simp: map_option_eq_Some apfst_def expr_node_def split: if_splits option.splits prod.splits)

private lemma block_prefix_classification:
  assumes started: "starts_block_expression ts" and read: "read_prefix k tab records ts = Some (e,rest)"
  shows "block_expression e"
proof -
  obtain n where k: "k = Suc n" using read by (cases k; auto)
  obtain t tail where ts: "ts = t # tail" using started by (cases ts; auto)
  show ?thesis
  proof (cases t)
    case (Group d body)
    have d: "d = Curly" using started unfolding ts Group by (cases d; simp_all)
    have lit: "read_lit (Group Curly body) = None" by (simp add: read_lit_def)
    show ?thesis using read unfolding k ts Group d
      apply (subst (asm) read_prefix.simps(2))
      by (auto simp: lit Let_def map_option_eq_Some expr_node_def block_expression.simps del: read_prefix.simps)
  next
    case (Atom kind s)
    have type: "kind = NameTok" and word: "s = ''if'' \<or> s = ''match'' \<or> s = ''loop'' \<or> s = ''while''"
      using started unfolding ts Atom by (cases kind; simp_all)+
    from word have lit: "read_lit (Atom NameTok s) = None" by (auto simp: read_lit_def)
    have actual: "read_prefix (Suc n) tab records (Atom NameTok s # tail) = Some (e,rest)"
      using read unfolding ts Atom type k .
    with word show ?thesis
    proof (elim disjE)
      assume head: "s = ''if''"
      obtain branch remainder body alt where
        condition: "read_if_condition (ty_fuel (Atom NameTok ''if'' # tail)) tab (read_expr n tab False 0)
            (read_expr n tab False (Suc (snd (write_operator OpAnd)))) tail = Some (branch,remainder)"
        and shape: "e = expr_node (branch body alt)"
        using actual unfolding head
        apply (subst (asm) read_prefix.simps(2))
        by (auto simp: lit[unfolded head] Let_def Option.bind_eq_Some_conv split: prod.splits
              del: read_prefix.simps)
      show ?thesis unfolding shape by (rule condition_makes_block[OF condition])
    qed (use lit in \<open>(subst (asm) read_prefix.simps(2);
      auto simp: Let_def Option.bind_eq_Some_conv expr_node_def split: prod.splits del: read_prefix.simps)+\<close>)

  qed
qed

private lemma source_binary_not_block:
  "source_binary_expr e \<Longrightarrow> \<not> block_expression e"
  by (cases e; auto simp: block_expression.simps split: ekind.splits)

lemma nonblock_statement_reads_as_expression:
  assumes read: "read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0) ts = Some (e,rest)"
    and admissible: "\<not> block_expression e"
  shows "read_expr (Suc k) tab True 0 ts = Some (e,rest)"
proof -
  obtain head tail where prefix: "read_prefix k tab True ts = Some (head,tail)"
    using read unfolding read_statement_expr_def
    by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have guard: "\<not> (starts_block_expression ts \<and> \<not> ty_starts (ty_sym ''.'') tail)"
  proof
    assume given: "starts_block_expression ts \<and> \<not> ty_starts (ty_sym ''.'') tail"
    have "e = head" using given read unfolding read_statement_expr_def by (simp add: prefix)
    moreover have "block_expression head" using given by (intro block_prefix_classification[OF _ prefix]; simp)
    moreover have "\<not> block_expression e" by (rule admissible)
    ultimately show False by simp
  qed
  show ?thesis using read unfolding read_statement_expr_def by (simp add: prefix guard)
qed

lemma ordinary_statement_reads_as_expression:
  assumes read: "read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0) ts = Some (e,rest)"
    and admissible: "source_binary_expr e"
  shows "read_expr (Suc k) tab True 0 ts = Some (e,rest)"
  by (rule nonblock_statement_reads_as_expression[OF read source_binary_not_block[OF admissible]])

end

end
