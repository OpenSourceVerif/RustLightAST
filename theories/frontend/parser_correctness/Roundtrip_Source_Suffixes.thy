theory Roundtrip_Source_Suffixes
  imports Roundtrip_Source_Binary_Expressions
begin

context begin

private lemma read_operator_found_spelling:
  assumes "read_operator s = Some (b,p)"
  shows "write_operator b = (s,p)"
proof -
  have "(s,(b,p)) \<in> set operators" by (rule map_of_SomeD[OF assms[unfolded read_operator_def]])
  then obtain op where "(s,(b,p)) = (case write_operator op of (a,j) \<Rightarrow> (a,(op,j)))"
    unfolding operators_def set_map image_def Let_def mem_Collect_eq by blast
  then show ?thesis by (cases "write_operator op"; simp)
qed

inductive source_suffix_transition where
  infix_step: "infix_supported op \<Longrightarrow> p \<le> infix_strength op \<Longrightarrow>
    read_expr n tab records (right_binding op) tail = Some (rhs,after) \<Longrightarrow>
    source_suffix_transition n tab records p lhs (Atom PunctTok written # tail) (infix_ast op lhs rhs) after"
| cast: "p \<le> cast_precedence \<Longrightarrow>
    read_type (ty_fuel (Atom NameTok ''as'' # tail)) tab tail = Some (t,after) \<Longrightarrow>
    source_suffix_transition n tab records p lhs (Atom NameTok ''as'' # tail) (expr_node (ECast lhs t)) after"
| call: "p \<le> postfix_precedence \<Longrightarrow>
    whole (delimited_list (Suc (length body)) (read_expr n tab True 0)) body = Some args \<Longrightarrow>
    source_suffix_transition n tab records p lhs (Group Round body # rest) (expr_node (call_node tab lhs args)) rest"
| index: "p \<le> postfix_precedence \<Longrightarrow> whole (read_expr n tab True 0) body = Some entry \<Longrightarrow>
    source_suffix_transition n tab records p lhs (Group Square body # rest) (expr_node (EIndex lhs entry)) rest"
| tuple: "p \<le> postfix_precedence \<Longrightarrow> member_of tab tok = Some (TupleIdx i) \<Longrightarrow>
    tuple_index_receiver lhs \<Longrightarrow>
    source_suffix_transition n tab records p lhs (Atom PunctTok ''.'' # tok # rest) (expr_node (EField lhs (TupleIdx i))) rest"
| field: "p \<le> postfix_precedence \<Longrightarrow> member_of tab tok = Some (NamedField label) \<Longrightarrow>
    generic_args (ty_fuel (Atom PunctTok ''.'' # tok # tail)) tab tail = Some ([],after) \<Longrightarrow>
    source_suffix_transition n tab records p lhs (Atom PunctTok ''.'' # tok # tail) (expr_node (EField lhs (NamedField label))) after"
| method: "p \<le> postfix_precedence \<Longrightarrow> member_of tab tok = Some (NamedField label) \<Longrightarrow>
    generic_args (ty_fuel (Atom PunctTok ''.'' # tok # tail)) tab tail = Some (tys,Group Round body # after) \<Longrightarrow>
    whole (delimited_list (Suc (length body)) (read_expr n tab True 0)) body = Some args \<Longrightarrow>
    source_suffix_transition n tab records p lhs (Atom PunctTok ''.'' # tok # tail) (expr_node (EMethod lhs label tys args None)) after"

lemma read_source_suffix_step:
  assumes read: "read_suffix (Suc n) tab records p lhs tokens = Some (e,rest)"
  shows "(lhs = e \<and> tokens = rest) \<or>
    (\<exists>step after. source_suffix_transition n tab records p lhs tokens step after \<and>
        read_suffix n tab records p step after = Some (e,rest))"
proof -
  have advance: "?thesis" if step: "source_suffix_transition n tab records p lhs tokens inner after"
    and following: "read_suffix n tab records p inner after = Some (e,rest)" for inner after
    using step following by blast
  show ?thesis
  proof (cases tokens)
    case Nil
    then show ?thesis using read by (subst (asm) read_suffix.simps(2); simp_all)
  next
    case (Cons tok tail)
    show ?thesis
    proof (cases tok)
      case (Group d body)
      have call: "?thesis" if "d = Round" "p \<le> postfix_precedence"
        "whole (delimited_list (Suc (length body)) (read_expr n tab True 0)) body = Some args"
        "read_suffix n tab records p (expr_node (call_node tab lhs args)) tail = Some (e,rest)"
        for args
      proof -
        have step: "source_suffix_transition n tab records p lhs tokens (expr_node (call_node tab lhs args)) tail"
          unfolding Cons Group that(1) by (rule source_suffix_transition.call[OF that(2,3)])
        show ?thesis by (rule advance[OF step that(4)])
      qed
      have index: "?thesis" if "d = Square" "p \<le> postfix_precedence"
        "whole (read_expr n tab True 0) body = Some entry"
        "read_suffix n tab records p (expr_node (EIndex lhs entry)) tail = Some (e,rest)"
        for entry
      proof -
        have step: "source_suffix_transition n tab records p lhs tokens (expr_node (EIndex lhs entry)) tail"
          unfolding Cons Group that(1) by (rule source_suffix_transition.index[OF that(2,3)])
        show ?thesis by (rule advance[OF step that(4)])
      qed
      show ?thesis
      proof (cases "p \<le> postfix_precedence")
        case False
        have same: "lhs = e \<and> tokens = rest"
          using read[unfolded Cons Group] unfolding Cons Group
          by (subst (asm) read_suffix.simps(2); cases d; simp add: Let_def False)
        then show ?thesis by (rule disjI1)
      next
        case True
        show ?thesis
        proof (cases d)
          case Round
          obtain args where read_args:
            "whole (delimited_list (Suc (length body)) (read_expr n tab True 0)) body = Some args"
            and more: "read_suffix n tab records p (expr_node (call_node tab lhs args)) tail = Some (e,rest)"
            using read[unfolded Cons Group Round]
            by (subst (asm) read_suffix.simps(2); auto simp: Let_def True Option.bind_eq_Some_conv)
          show ?thesis by (rule call[OF Round True read_args more])
        next
          case Square
          obtain i where read_arg: "whole (read_expr n tab True 0) body = Some i"
            and more: "read_suffix n tab records p (expr_node (EIndex lhs i)) tail = Some (e,rest)"
            using read[unfolded Cons Group Square]
            by (subst (asm) read_suffix.simps(2); auto simp: Let_def True Option.bind_eq_Some_conv)
          show ?thesis by (rule index[OF Square True read_arg more])
        next
          case Curly
          have same: "lhs = e \<and> tokens = rest"
            using read[unfolded Cons Group Curly] unfolding Cons Group Curly
            by (subst (asm) read_suffix.simps(2); simp add: Let_def)
          then show ?thesis by (rule disjI1)
        qed
      qed
    next
      case (Atom kind word)
      have source: "tokens = Atom kind word # tail" unfolding Cons Atom ..
      have witness: "?thesis" if form: "infix_supported kind_of_operator"
        and strength: "p \<le> infix_strength kind_of_operator"
        and tag: "kind = PunctTok"
        and operand: "read_expr n tab records (right_binding kind_of_operator) tail = Some (rhs,after)"
        and suffix: "read_suffix n tab records p (infix_ast kind_of_operator lhs rhs) after = Some (e,rest)"
        for kind_of_operator rhs after
      proof -
        have step: "source_suffix_transition n tab records p lhs tokens (infix_ast kind_of_operator lhs rhs) after"
          unfolding source tag by (rule source_suffix_transition.infix_step[OF form strength operand])
        show ?thesis by (rule advance[OF step suffix])
      qed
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
          have word: "word = ''.''" and prec: "p \<le> postfix_precedence" using True by simp_all
          have dot: "tokens = Atom PunctTok ''.'' # tail" using source PunctTok word by simp
          have tuple: "?thesis"
            if "tail = t # ts" "member_of tab t = Some (TupleIdx i)" "tuple_index_receiver lhs"
               "read_suffix n tab records p (expr_node (EField lhs (TupleIdx i))) ts = Some (e,rest)"
            for t ts i
          proof -
            have step: "source_suffix_transition n tab records p lhs tokens (expr_node (EField lhs (TupleIdx i))) ts"
              unfolding dot that(1) by (rule source_suffix_transition.tuple[OF prec that(2,3)])
            show ?thesis by (rule advance[OF step that(4)])
          qed
          have field: "?thesis"
            if "tail = t # ts" "member_of tab t = Some (NamedField m)"
               "generic_args (ty_fuel (Atom PunctTok ''.'' # t # ts)) tab ts = Some ([],after)"
               "read_suffix n tab records p (expr_node (EField lhs (NamedField m))) after = Some (e,rest)"
            for t ts m after
          proof -
            have step: "source_suffix_transition n tab records p lhs tokens (expr_node (EField lhs (NamedField m))) after"
              unfolding dot that(1) by (rule source_suffix_transition.field[OF prec that(2,3)])
            show ?thesis by (rule advance[OF step that(4)])
          qed
          have method: "?thesis"
            if "tail = t # ts" "member_of tab t = Some (NamedField m)"
               "generic_args (ty_fuel (Atom PunctTok ''.'' # t # ts)) tab ts = Some (tys,Group Round body # after)"
               "whole (delimited_list (Suc (length body)) (read_expr n tab True 0)) body = Some args"
               "read_suffix n tab records p (expr_node (EMethod lhs m tys args None)) after = Some (e,rest)"
            for t ts m tys body after args
          proof -
            have step: "source_suffix_transition n tab records p lhs tokens (expr_node (EMethod lhs m tys args None)) after"
              unfolding dot that(1) by (rule source_suffix_transition.method[OF prec that(2,3,4)])
            show ?thesis by (rule advance[OF step that(5)])
          qed
          obtain t ts where tail: "tail = t # ts"
            using read[unfolded dot] prec
            by (subst (asm) read_suffix.simps(2); cases tail; auto simp: Let_def)
          let ?args = "generic_args (ty_fuel (Atom PunctTok ''.'' # t # ts)) tab ts"
          let ?named = "\<lambda>m. ?args \<bind> (\<lambda>(tys,after). case after of
               Group Round body # more \<Rightarrow>
                 whole (delimited_list (Suc (length body)) (read_expr n tab True 0)) body \<bind>
                 (\<lambda>args. read_suffix n tab records p (expr_node (EMethod lhs m tys args None)) more)
             | _ \<Rightarrow> if tys = [] then read_suffix n tab records p (expr_node (EField lhs (NamedField m))) after else None)"
          let ?tuple = "\<lambda>i. if tuple_index_receiver lhs then
              read_suffix n tab records p (expr_node (EField lhs (TupleIdx i))) ts else None"
          have parsed: "(case member_of tab t of Some (NamedField m) \<Rightarrow> ?named m
            | Some (TupleIdx i) \<Rightarrow> ?tuple i | None \<Rightarrow> None) = Some (e,rest)"
            using read[unfolded dot tail] prec
            by (subst (asm) read_suffix.simps(2); simp add: Let_def del: read_suffix.simps read_expr.simps)
          from parsed obtain m where member: "member_of tab t = Some m"
            by (cases "member_of tab t"; simp)
          show ?thesis
          proof (cases m)
            case (TupleIdx i)
            have receiver: "tuple_index_receiver lhs" and more:
              "read_suffix n tab records p (expr_node (EField lhs (TupleIdx i))) ts = Some (e,rest)"
              using parsed unfolding member TupleIdx by (auto split: if_splits)
            show ?thesis by (rule tuple[OF tail member[unfolded TupleIdx] receiver more])
          next
            case (NamedField label)
            have got: "?named label = Some (e,rest)" using parsed unfolding member NamedField by simp
            then obtain tys ends where generics: "?args = Some (tys,ends)"
              and finish: "(case ends of Group Round body # more \<Rightarrow>
                whole (delimited_list (Suc (length body)) (read_expr n tab True 0)) body \<bind>
                   (\<lambda>args. read_suffix n tab records p (expr_node (EMethod lhs label tys args None)) more)
                | _ \<Rightarrow> if tys = [] then read_suffix n tab records p (expr_node (EField lhs (NamedField label))) ends
                    else None) = Some (e,rest)"
              by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
            show ?thesis
            proof (cases "\<exists>body more. ends = Group Round body # more")
              case True
              then obtain body more where ends: "ends = Group Round body # more" by blast
              obtain args where read_args:
                "whole (delimited_list (Suc (length body)) (read_expr n tab True 0)) body = Some args"
                and later: "read_suffix n tab records p (expr_node (EMethod lhs label tys args None)) more = Some (e,rest)"
                using finish[unfolded ends] by (auto simp: Option.bind_eq_Some_conv)
              show ?thesis by (rule method[OF tail member[unfolded NamedField] generics[unfolded ends] read_args later])
            next
              case False
              have no_types: "tys = []" and later: "read_suffix n tab records p (expr_node (EField lhs (NamedField label)))
                    ends = Some (e,rest)"
                using finish False by (cases ends; auto split: lexeme.splits delim.splits if_splits)+
              show ?thesis by (rule field[OF tail member[unfolded NamedField] generics[unfolded no_types] later])
            qed
          qed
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
        have cast: "?thesis"
          if "word = ''as''" "p \<le> cast_precedence"
             "read_type (ty_fuel (Atom NameTok word # tail)) tab tail = Some (t,after)"
             "read_suffix n tab records p (expr_node (ECast lhs t)) after = Some (e,rest)"
          for t after
        proof -
          have step: "source_suffix_transition n tab records p lhs tokens (expr_node (ECast lhs t)) after"
            unfolding Cons Atom NameTok that(1)
            by (rule source_suffix_transition.cast[OF that(2) that(3)[unfolded that(1)]])
          show ?thesis by (rule advance[OF step that(4)])
        qed
        show ?thesis
        proof (cases "word = ''as'' \<and> p \<le> cast_precedence")
          case True
          have word: "word = ''as''" and prec: "p \<le> cast_precedence" using True by simp_all
          obtain t after where ty: "read_type (ty_fuel (Atom NameTok word # tail)) tab tail = Some (t,after)"
            and later: "read_suffix n tab records p (expr_node (ECast lhs t)) after = Some (e,rest)"
            using read[unfolded Cons Atom NameTok]
            by (subst (asm) read_suffix.simps(2); auto simp: Let_def True Option.bind_eq_Some_conv split: prod.splits)
          show ?thesis by (rule cast[OF word prec ty later])
        next
          case False
          have same: "lhs = e \<and> tokens = rest"
            using read[unfolded Cons Atom NameTok] unfolding Cons Atom NameTok
            by (subst (asm) read_suffix.simps(2); simp only: Let_def list.case lexeme.case lex_kind.case
                if_not_P[OF False] option.inject prod.inject)
          then show ?thesis by (rule disjI1)
        qed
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

lemma read_suffix_preserves_receiver_property:
  fixes P :: "expr \<Rightarrow> bool"
  assumes read: "read_suffix n tab records p lhs tokens = Some (e,rest)"
    and target: "P e"
    and call: "\<And>x args. P (expr_node (call_node tab x args)) \<Longrightarrow> P x"
    and index: "\<And>x i. P (expr_node (EIndex x i)) \<Longrightarrow> P x"
    and field: "\<And>x f. P (expr_node (EField x f)) \<Longrightarrow> P x"
    and method: "\<And>x m ts args. P (expr_node (EMethod x m ts args None)) \<Longrightarrow> P x"
    and cast: "\<And>x t. P (expr_node (ECast x t)) \<Longrightarrow> P x"
    and binary: "\<And>x b y. P (expr_node (EBinOp b x y)) \<Longrightarrow> P x"
    and assign: "\<And>x y. P (expr_node (EAssign x y)) \<Longrightarrow> P x"
    and assign_op: "\<And>x b y. P (expr_node (EAssignOp b x y)) \<Longrightarrow> P x"
  shows "P lhs"
  using read
proof (induction n arbitrary: lhs tokens)
  case 0
  with target show ?case by simp
next
  case (Suc n)
  have smaller: "P x" if "read_suffix n tab records p x ts = Some (e,rest)" for x ts
    by (rule Suc.IH[OF that])
  show ?case
  proof (cases tokens)
    case Nil
    with Suc.prems target show ?thesis by (subst (asm) read_suffix.simps(2); simp add: Let_def)
  next
    case (Cons tok tail)
    show ?thesis
    proof (cases tok)
      case (Group d body)
      have call_head: "read_suffix n tab records p (expr_node (call_node tab lhs args)) ts = Some (e,rest) \<Longrightarrow> P lhs"
        for args ts by (rule call[OF smaller])
      have index_head: "read_suffix n tab records p (expr_node (EIndex lhs i)) ts = Some (e,rest) \<Longrightarrow> P lhs"
        for i ts by (rule index[OF smaller])
      show ?thesis using Suc.prems target unfolding Cons Group
        apply (subst (asm) read_suffix.simps(2))
        by (cases d; auto simp: Let_def Option.bind_eq_Some_conv split: if_splits
            intro: call_head index_head)
    next
      case (Atom kind word)
      have field_head: "read_suffix n tab records p (expr_node (EField lhs f)) ts = Some (e,rest) \<Longrightarrow> P lhs"
        for f ts by (rule field[OF smaller])
      have method_head: "read_suffix n tab records p (expr_node (EMethod lhs m tys args None)) ts = Some (e,rest)
          \<Longrightarrow> P lhs" for m tys args ts by (rule method[OF smaller])
      have cast_head: "read_suffix n tab records p (expr_node (ECast lhs t)) ts = Some (e,rest) \<Longrightarrow> P lhs"
        for t ts by (rule cast[OF smaller])
      have binary_head: "read_suffix n tab records p (expr_node (EBinOp b lhs rhs)) ts = Some (e,rest) \<Longrightarrow> P lhs"
        for b rhs ts by (rule binary[OF smaller])
      have assign_head: "read_suffix n tab records p (expr_node (EAssign lhs rhs)) ts = Some (e,rest) \<Longrightarrow> P lhs"
        for rhs ts by (rule assign[OF smaller])
      have assign_op_head: "read_suffix n tab records p (expr_node (EAssignOp b lhs rhs)) ts = Some (e,rest) \<Longrightarrow> P lhs"
        for b rhs ts by (rule assign_op[OF smaller])
      show ?thesis using Suc.prems target unfolding Cons Atom
        apply (subst (asm) read_suffix.simps(2))
        by (cases kind; auto simp: Let_def Option.bind_eq_Some_conv
            intro: field_head method_head cast_head binary_head assign_head assign_op_head
            split: if_splits option.splits list.splits member.splits prod.splits lexeme.splits delim.splits)
    qed
  qed
qed

fun suffix_created_node where
  "suffix_created_node (ECast _ _) = True"
| "suffix_created_node (EIndex _ _) = True"
| "suffix_created_node (EField _ _) = True"
| "suffix_created_node (EMethod _ _ _ _ _) = True"
| "suffix_created_node (ECall _ _ _) = True"
| "suffix_created_node (EIdentity _ _ _) = True"
| "suffix_created_node (EBoxNew _ _) = True"
| "suffix_created_node (ERcNew _ _) = True"
| "suffix_created_node (EBinOp _ _ _) = True"
| "suffix_created_node (EAssign _ _) = True"
| "suffix_created_node (EAssignOp _ _ _) = True"
| "suffix_created_node _ = False"

private lemma closure_not_suffix_created:
  assumes target: "suffix_created_node node"
  shows "read_closure n tab read moved tokens \<noteq> Some (expr_node node,rest)"
  using target unfolding read_closure_def
  by (auto simp: expr_node_def Option.bind_eq_Some_conv map_option_eq_Some
      split: if_splits option.splits prod.splits list.splits)

private lemma trait_call_not_suffix_created:
  assumes target: "suffix_created_node node"
  shows "read_trait_call n tab parse tokens \<noteq> Some (expr_node node,rest)"
  using target unfolding read_trait_call_def
  by (auto simp: expr_node_def Option.bind_eq_Some_conv map_option_eq_Some
      split: prod.splits lexeme.splits delim.splits list.splits)

private lemma macro_not_suffix_created:
  assumes target: "suffix_created_node node"
  shows "parse_panic tokens \<noteq> Some (node)"
  using target unfolding parse_panic_def
  by (auto split: list.splits lexeme.splits lex_kind.splits option.splits lit.splits)

private lemma if_not_suffix_created:
  assumes "read_if_condition n tab c strong tokens = Some (branch,tail)" "suffix_created_node node"
  shows "branch yes alt \<noteq> node"
  using assms unfolding read_if_condition_def Let_def
  by (auto simp: map_option_eq_Some apfst_def split: if_splits option.splits prod.splits)

private lemma path_not_suffix_created:
  assumes target: "suffix_created_node node"
  shows "source_path_expression_reader n tab records read tokens \<noteq> Some (expr_node node,rest)"
proof -
  have path_value: "make_path_expr tab ids args \<noteq> expr_node node" for ids args
    using target unfolding make_path_expr_def expr_node_def by (cases ids; auto split: list.splits)
  show ?thesis using target unfolding source_path_expression_reader_def
    by (auto simp: path_value[unfolded expr_node_def] expr_node_def Option.bind_eq_Some_conv map_option_eq_Some
         split: if_splits option.splits prod.splits list.splits lexeme.splits delim.splits)
qed

private lemma prefix_atom_not_suffix_created:
  assumes no_literal: "read_lit (Atom kind word) = None" and target: "suffix_created_node node"
  shows "read_prefix (Suc k) tab records (Atom kind word # following) \<noteq>
    Some (expr_node node,rest)"
proof
  let ?e = "expr_node node"
  assume read: "read_prefix (Suc k) tab records (Atom kind word # following) = Some (?e,rest)"
  let ?input = "Atom kind word # following"
  have if_bad: "read_if_condition n tab c strong ts = Some (branch,after) \<Longrightarrow>
        branch yes alt \<noteq> node" for n c strong ts branch after yes alt
    by (rule if_not_suffix_created[OF _ target])
  show False
  proof (cases "kind = NameTok \<and> word = ''panic'' \<and> ty_starts (ty_sym ''!'') following")
    case True
    have kind: "kind = NameTok" and word: "word = ''panic''" and bang: "ty_starts (ty_sym ''!'') following"
      using True by simp_all
    have same: "ty_same_atom (ty_sym ''!'') t \<Longrightarrow> t = ty_sym ''!''" for t
      by (cases t; simp add: ty_sym_def)
    obtain after where following: "following = ty_sym ''!'' # after"
      using bang by (cases following; auto dest: same)
    have parsed: "(case after of Group Round args # tail \<Rightarrow>
        map_option (\<lambda>knd. (expr_node knd, tail)) (parse_panic args) | _ \<Rightarrow> None) = Some (?e,rest)"
      using read unfolding kind word following
      by (subst (asm) read_prefix.simps(2); simp add: Let_def read_lit_def ty_sym_def del: read_prefix.simps)
    show False using parsed
      by (cases after; auto simp: map_option_eq_Some expr_node_def macro_not_suffix_created[OF target]
          split: lexeme.splits delim.splits)
  next
    case False
    show False using read False target
      apply (subst (asm) read_prefix.simps(2))
      apply (simp only: Let_def list.case lexeme.case option.case no_literal)
      apply (fold source_path_expression_reader_def)
      by (cases kind; auto simp: Option.bind_eq_Some_conv map_option_eq_Some expr_node_def apfst_def comp_def
         path_not_suffix_created[OF target, unfolded expr_node_def] closure_not_suffix_created[OF target, unfolded expr_node_def]
         trait_call_not_suffix_created[OF target, unfolded expr_node_def] dest: if_bad
         split: if_splits option.splits list.splits prod.splits lexeme.splits delim.splits)
  qed
qed

lemma first_of_single_delimited:
  assumes one: "whole (delimited_list (Suc (length ts)) read) ts = Some [v]"
  obtains after where "read ts = Some (v,after)"
proof -
  have ts: "ts \<noteq> []" using one by (cases ts; simp add: whole_def)
  have full: "delimited_list (Suc (length ts)) read ts = Some ([v],[])"
    using one by (cases "delimited_list (Suc (length ts)) read ts"; auto simp: whole_def split: prod.splits list.splits)
  obtain u follow where prefix: "read ts = Some (u,follow)"
    using full ts by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have "u = v" using full prefix ts
    by (cases "ty_starts (ty_sym '','') follow"; auto simp: map_option_eq_Some apfst_def split: prod.splits)
  with prefix show thesis using that by simp
qed

lemma read_source_suffix_created_prefix:
  assumes read: "read_prefix n tab records tokens = Some (expr_node node,rest)"
    and target: "suffix_created_node node"
  obtains k inside after where "n = Suc k" "tokens = Group Round inside # rest"
    "read_expr k tab True 0 inside = Some (expr_node node,after)"
proof -
  obtain k where n: "n = Suc k" using read by (cases n; auto)
  obtain first tail where shape: "tokens = first # tail" using read unfolding n by (cases tokens; auto)
  have no_lit: "read_lit first = None"
  proof (cases "read_lit first")
    case (Some l)
    then show ?thesis using read target unfolding n shape
      by (subst (asm) read_prefix.simps(2); auto simp: expr_node_def simp del: read_prefix.simps)
  qed simp
  have group: "\<exists>inside. first = Group Round inside"
  proof (cases first)
    case (Atom kind word)
    have impossible: "read_prefix (Suc k) tab records (Atom kind word # tail) \<noteq>
        Some (expr_node node,rest)"
      by (rule prefix_atom_not_suffix_created[OF no_lit[unfolded Atom] target])
    from impossible read[unfolded n shape Atom] show ?thesis by blast
  next
    case (Group d inside)
    with read no_lit target show ?thesis unfolding n shape
      by (subst (asm) read_prefix.simps(2); cases d; auto simp: Let_def map_option_eq_Some expr_node_def
        simp del: read_prefix.simps read_rust_block.simps)
  qed
  then obtain inside where inside: "first = Group Round inside" by blast
  let ?args = "whole (delimited_list (Suc (length inside)) (read_expr k tab True 0)) inside"
  let ?e = "expr_node node"
  have choices: "(?args \<bind> (\<lambda>es. case es of [x] \<Rightarrow>
          Some ((if inside \<noteq> [] \<and> last inside = ty_sym '','' then expr_node (ETuple [x]) else x), tail)
            | _ \<Rightarrow> Some (expr_node (ETuple es), tail))) = Some (?e,rest)"
    using read[unfolded n shape inside]
    by (subst (asm) read_prefix.simps(2); simp only: Let_def list.case lexeme.case delim.case
         option.case no_lit[unfolded inside])
  obtain es where es: "?args = Some es" using choices by (cases ?args; simp)
  have singleton: "es = [?e]" and tail: "tail = rest" using choices es target
    by (cases es; auto simp: expr_node_def split: list.splits if_splits)+
  obtain after where inner: "read_expr k tab True 0 inside = Some (?e,after)"
    by (rule first_of_single_delimited[OF es[unfolded singleton]])
  show thesis by (rule that[OF n shape[unfolded inside tail] inner])
qed


lemma high_binding_stops_suffix:
  "stopped_suffix (Suc postfix_precedence) ts"
proof -
  have strength: "q \<le> 10" if op: "read_operator s = Some (b,q)" for s b q
  proof -
    from map_of_SomeD[OF op[unfolded read_operator_def]]
    have "(s,(b,q)) \<in> set operators" .
    then obtain bop where "(s,(b,q)) = (case write_operator bop of (s,p) \<Rightarrow> (s,(bop,p)))"
      unfolding operators_def set_map image_def Let_def mem_Collect_eq by blast
    then show ?thesis by (cases bop; simp)
  qed
  show ?thesis
  proof (cases ts)
    case Nil
    then show ?thesis by simp
  next
    case (Cons a more)
    show ?thesis
    proof (cases a)
      case (Atom kind spelling)
      then show ?thesis unfolding Cons
        by (cases kind; auto simp: postfix_precedence_def cast_precedence_def
              split: option.splits prod.splits if_splits dest: strength)
    next
      case (Group d inside)
      then show ?thesis unfolding Cons by (cases d; simp)
    qed
  qed
qed

lemma read_source_binary_prefix_form:
  assumes prefix: "read_prefix k tab records tokens = Some (lhs,tail)"
    and operand: "source_binary_expr lhs" and input: "list_all (source_token_valid tab) tokens"
  shows "\<exists>v. expression_form tab v lhs \<and> list_all (source_token_valid tab) tail"
proof -
  have parsed: "read_expr (Suc k) tab records (Suc postfix_precedence) tokens = Some (lhs,tail)"
    by (subst read_expr.simps(2); simp only: prefix Option.bind.simps prod.case stopped_read_suffix[OF high_binding_stops_suffix])
  show ?thesis by (rule read_source_binary_expression_form[OF parsed operand input])
qed


lemma combine_binary_source_forms:
  assumes l: "expression_form tab v lhs" and r: "expression_form tab w rhs"
    and op: "infix_supported op"
  shows "expression_form tab (InfixValue op v w) (infix_ast op lhs rhs)"
proof -
  have names: "printed_token_names_known tab (binary_tokens 0 v)"
    "printed_token_names_known tab (binary_tokens 0 w)"
    using l r unfolding expression_form_def by simp_all
  with l r op show ?thesis using binary_known_operands[OF names]
    unfolding expression_form_def by simp
qed


text \<open>A suffix expression can also come from inside a parenthesized
prefix. In the latter case the inner expression is read with less fuel.\<close>

private lemma annotated_prefix_is_grouped:
  assumes read: "read_prefix (Suc n) tab records tokens = Some (Expr node (Some annotation),rest)"
  obtains inside after where "tokens = Group Round inside # rest"
    "read_expr n tab True 0 inside = Some (Expr node (Some annotation),after)"
proof -
  let ?e = "Expr node (Some annotation)"
  obtain first tail where tokens: "tokens = first # tail" using read by (cases tokens; auto)
  have literal: "read_lit first = None"
    using read[unfolded tokens]
    by (subst (asm) read_prefix.simps(2); cases "read_lit first"; auto simp: expr_node_def del: read_prefix.simps)
  have closure: "read_closure k tab parse moved ts \<noteq> Some (?e,rest)" for k parse moved ts
    unfolding read_closure_def
    by (auto simp: expr_node_def Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits)
  have trait: "read_trait_call k tab parse ts \<noteq> Some (?e,rest)" for k parse ts
    unfolding read_trait_call_def
    by (auto simp: expr_node_def Option.bind_eq_Some_conv map_option_eq_Some
          split: list.splits prod.splits lexeme.splits delim.splits)
  have path: "source_path_expression_reader k tab records parse ts \<noteq> Some (?e,rest)" for k parse ts
  proof -
    have make: "make_path_expr tab p args \<noteq> ?e" for p args
      unfolding make_path_expr_def expr_node_def by (cases p; auto split: list.splits)
    show ?thesis unfolding source_path_expression_reader_def
      by (auto simp: expr_node_def make Option.bind_eq_Some_conv map_option_eq_Some
          split: if_splits option.splits prod.splits list.splits lexeme.splits delim.splits)
  qed
  have group: "\<exists>inside. first = Group Round inside"
  proof (cases first)
    case (Group d inside)
    with read literal show ?thesis unfolding tokens
      by (subst (asm) read_prefix.simps(2); cases d; auto simp: Let_def map_option_eq_Some expr_node_def
          del: read_prefix.simps read_rust_block.simps)
  next
    case (Atom kind word)
    have False using read[unfolded tokens Atom] literal[unfolded Atom]
      apply (subst (asm) read_prefix.simps(2))
      apply (simp only: Let_def list.case lexeme.case option.case)
      apply (fold source_path_expression_reader_def)
      by (cases kind; auto simp: expr_node_def Option.bind_eq_Some_conv map_option_eq_Some apfst_def
          closure trait path split: if_splits option.splits list.splits prod.splits lexeme.splits delim.splits)
    then show ?thesis by blast
  qed
  then obtain inside where inside: "first = Group Round inside" by blast
  let ?args = "whole (delimited_list (Suc (length inside)) (read_expr n tab True 0)) inside"
  have choices: "(?args \<bind> (\<lambda>es. case es of [x] \<Rightarrow>
        Some ((if inside \<noteq> [] \<and> last inside = ty_sym '','' then expr_node (ETuple [x]) else x),tail)
        | _ \<Rightarrow> Some (expr_node (ETuple es),tail))) = Some (?e,rest)"
    using read[unfolded tokens inside]
    by (subst (asm) read_prefix.simps(2); simp only: Let_def list.case lexeme.case delim.case option.case literal[unfolded inside])
  obtain es where es: "?args = Some es" using choices by (cases ?args; simp)
  have singleton: "es = [?e]" and tail: "tail = rest" using choices es
    by (cases es; auto simp: expr_node_def split: list.splits if_splits)+
  obtain after where selected: "read_expr n tab True 0 inside = Some (?e,after)"
    by (rule first_of_single_delimited[OF es[unfolded singleton]])
  show thesis by (rule that[OF tokens[unfolded inside tail] selected])
qed

private lemma suffix_annotation_origin:
  assumes "read_suffix n tab records p lhs tokens = Some (Expr node (Some annotation),rest)"
  shows "lhs = Expr node (Some annotation)"
  using assms
proof (induction n arbitrary: lhs tokens)
  case 0
  then show ?case by simp
next
  case (Suc n)
  from read_source_suffix_step[OF Suc.prems] show ?case
  proof (elim disjE exE conjE)
    assume "lhs = Expr node (Some annotation)"
    then show ?thesis .
  next
    fix step after
    assume step: "source_suffix_transition n tab records p lhs tokens step after"
      and after: "read_suffix n tab records p step after = Some (Expr node (Some annotation),rest)"
    have annotated: "step = Expr node (Some annotation)" by (rule Suc.IH[OF after])
    have no_infix: "infix_ast op a b \<noteq> Expr node (Some annotation)" for op a b
    proof (cases op)
      case (OrdinaryInfix op)
      then show ?thesis by (simp add: expr_node_def)
    next
      case (AssignmentInfix op)
      then show ?thesis by (cases op; simp add: expr_node_def)
    qed
    from step annotated have False
      by (cases rule: source_suffix_transition.cases; auto simp: expr_node_def no_infix)
    then show ?thesis by blast
  qed
qed

lemma read_expr_without_annotation:
  assumes "read_expr n tab records p ts = Some (Expr k ann,rest)"
  shows "ann = None"
proof (cases ann)
  case None
  then show ?thesis .
next
  case (Some t)
  have False using assms[unfolded Some]
  proof (induction n arbitrary: records p ts rest rule: less_induct)
    case (less n)
    obtain m where n: "n = Suc m" using less.prems by (cases n; auto)
    obtain lhs tail where lhs: "read_prefix m tab records ts = Some (lhs,tail)"
      and suffix: "read_suffix m tab records p lhs tail = Some (Expr k (Some t),rest)"
      using less.prems unfolding n by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
    have lhs_eq: "lhs = Expr k (Some t)" by (rule suffix_annotation_origin[OF suffix])
    obtain fuel where m: "m = Suc fuel" using lhs by (cases m; auto)
    obtain inner after where "read_expr fuel tab True 0 inner = Some (Expr k (Some t),after)"
      using annotated_prefix_is_grouped[OF lhs[unfolded lhs_eq m]] by blast
    with less.IH[of fuel True 0 inner after] n m show False by simp
  qed
  then show ?thesis by blast
qed

lemma read_prefix_without_annotation:
  assumes "read_prefix n tab records ts = Some (Expr k ann,rest)"
  shows "ann = None"
proof (cases ann)
  case None
  then show ?thesis .
next
  case (Some t)
  obtain fuel where n: "n = Suc fuel" using assms by (cases n; auto)
  obtain inner after where "read_expr fuel tab True 0 inner = Some (Expr k (Some t),after)"
    using annotated_prefix_is_grouped[OF assms[unfolded n Some]] by blast
  from read_expr_without_annotation[OF this] show ?thesis by simp
qed

lemma read_source_suffix_expression:
  fixes shape :: "expr \<Rightarrow> bool"
    and certificate :: "expr \<Rightarrow> bool"
  assumes read: "read_expr n tab records p tokens = Some (e,rest)"
    and accepted: "shape e" and source: "list_all (source_token_valid tab) tokens"
    and receiver: "\<And>k c q lhs tail node after.
      read_suffix k tab c q lhs tail = Some (node,after) \<Longrightarrow> shape node \<Longrightarrow>
      (\<exists>k. lhs = expr_node k) \<Longrightarrow> source_binary_expr lhs \<or> shape lhs"
    and kind: "\<And>x. shape x \<Longrightarrow> \<exists>k. x = expr_node k \<and> suffix_created_node k"
    and terminal: "\<And>k c q lhs tail node after.
      read_suffix k tab c q lhs tail = Some (node,after) \<Longrightarrow> shape node \<Longrightarrow> shape lhs \<Longrightarrow>
      node = lhs \<and> after = tail"
    and finish: "\<And>k c q lhs tail f node after.
      read_suffix k tab c q lhs tail = Some (node,after) \<Longrightarrow> shape node \<Longrightarrow>
      expression_form tab f lhs \<Longrightarrow> list_all (source_token_valid tab) tail \<Longrightarrow>
      certificate node \<and> list_all (source_token_valid tab) after"
  shows "certificate e \<and> list_all (source_token_valid tab) rest"
  using read source
proof (induction n arbitrary: records p tokens rest rule: less_induct)
  case (less n)
  obtain k where n: "n = Suc k" using less.prems(1) by (cases n; auto)
  obtain lhs tail where prefix: "read_prefix k tab records tokens = Some (lhs,tail)"
    and suffix: "read_suffix k tab records p lhs tail = Some (e,rest)"
    using less.prems(1) unfolding n by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have unannotated: "\<exists>k. lhs = expr_node k"
  proof (cases lhs)
    case (Expr k ann)
    have "ann = None" by (rule read_prefix_without_annotation[OF prefix[unfolded Expr]])
    then show ?thesis unfolding Expr expr_node_def by simp
  qed
  from receiver[OF suffix accepted unannotated] show ?case
  proof
    assume "source_binary_expr lhs"
    then obtain f where f: "expression_form tab f lhs" "list_all (source_token_valid tab) tail"
      using read_source_binary_prefix_form[OF prefix _ less.prems(2)] by blast
    show ?thesis by (rule finish[OF suffix accepted f])
  next
    assume s: "shape lhs"
    obtain node where lhs: "lhs = expr_node node" and node: "suffix_created_node node"
      using kind[OF s] by blast
    have same: "e = lhs \<and> rest = tail" by (rule terminal[OF suffix accepted s])
    obtain m inside after where k: "k = Suc m" and tokens: "tokens = Group Round inside # tail"
      and parsed: "read_expr m tab True 0 inside = Some (e,after)"
      using read_source_suffix_created_prefix[OF prefix[unfolded lhs] node] same lhs by blast
    have size: "m < n" unfolding n k by simp
    have inside: "list_all (source_token_valid tab) inside" and tail: "list_all (source_token_valid tab) tail"
      using less.prems(2) unfolding tokens by (simp_all add: source_token_valid_def list_all_iff)
    show ?thesis using less.IH[OF size parsed inside] same tail by blast
  qed
qed

end

end
