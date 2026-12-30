theory Roundtrip_Block_Images
  imports Roundtrip_Control_Condition_Images Roundtrip_Assertion_Statements
begin

context begin

private lemma prepended_statement_not_tail:
  "(case b of Body ss tail \<Rightarrow> Body (s # ss) tail) \<noteq> Body [] (Some e)"
  by (cases b; simp)

lemma source_bare_block_tail:
  assumes read: "read_rust_block (Suc n) tab ts = Some (Body [] (Some e))"
    and leading: "\<not> ty_starts (ty_sym '';'') ts"
  shows "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ts = Some (e,[])"
proof -
  obtain t rest where ts: "ts = t # rest" using read
    by (cases ts; simp del: read_rust_block.simps add: read_rust_block.simps(2))
  have first: "t \<noteq> ty_sym '';''" using leading unfolding ts by (cases t; auto simp: ty_sym_def)
    let ?statement = "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)"
    have read: "?statement ts = Some (e,[])"
      using read unfolding ts
      apply (subst (asm) read_rust_block.simps(2))
      using first
      by (auto simp: Let_def Option.bind_eq_Some_conv prepended_statement_not_tail
          split: prod.splits blk.splits if_splits del: read_rust_block.simps; metis surj_pair)

  show ?thesis by (rule read)
qed

lemma prepend_source_let_return:
  assumes read: "read_rust_block (Suc n) tab ts = Some (Body (s # ss) tail)"
    and source: "list_all (source_token_valid tab) ts"
    and leading: "\<not> ty_starts (ty_sym '';'') ts"
    and shape: "(\<exists>e. s = SReturn (Some e)) \<or> (\<exists>p t e. s = SLet p t (Some e))"
    and render: "\<And>e input. 
       read_expr n tab True 0 input = Some (e,[]) \<Longrightarrow> list_all (source_token_valid tab) input \<Longrightarrow>
       \<exists>f. source_printed_body_form tab f (Body [] (Some e)) \<and>
           ty_sym '';'' \<notin> set (printed_block_tokens f)"
    and remaining: "\<And>rest. read_rust_block n tab rest = Some (Body ss tail) \<Longrightarrow>
      list_all (source_token_valid tab) rest \<Longrightarrow>
      \<exists>f. source_printed_body_form tab f (Body ss tail)"
  shows "\<exists>form. source_printed_body_form tab form (Body (s # ss) tail)"
proof -
  consider (Returned) e where "s = SReturn (Some e)"
    | (Binding) p t e where "s = SLet p t (Some e)" using shape by blast
  then show ?thesis
  proof cases
    case (Returned e)
    obtain v rest where expr_form: "source_printed_body_form tab v (Body [] (Some e))"
      and no_sep: "ty_sym '';'' \<notin> set (printed_block_tokens v)"
      and key: "printed_token_names_known tab [token_name ''return'']"
      and rest: "read_rust_block n tab rest = Some (Body ss tail)" "list_all (source_token_valid tab) rest"
      by (rule read_source_value_return[OF read[unfolded Returned] source leading], rule render, assumption+)
    obtain f where remainder: "source_printed_body_form tab f (Body ss tail)"
      using remaining[OF rest] by blast
    have v: "printed_block_valid tab v" "printed_block_ast v = Body [] (Some e)"
      "printed_token_names_known tab (printed_block_tokens v)"
      using expr_form unfolding source_printed_body_form_def by simp_all
    have f: "printed_block_valid tab f" "printed_block_ast f = Body ss tail"
      "printed_token_names_known tab (printed_block_tokens f)"
      using remainder unfolding source_printed_body_form_def by simp_all
    let ?form = "prepend_statement_fragment s (printed_return_text v)
      (printed_return_tokens v) (printed_return_steps v) f"
    have valid: "printed_block_valid tab ?form"
      unfolding Returned by (rule prepend_printed_return[OF v(1,2) no_sep f(1)])
    show ?thesis
      by (intro exI[of _ ?form];
          use valid key v(3) f(2,3) in \<open>simp add: source_printed_body_form_def
            prepend_statement_fragment_def join_block_statement_def printed_return_tokens_def
            printed_token_names_known_def list_all_append ty_sym_def token_name_def\<close>)
  next
    case (Binding p t e)
    obtain h a v rest where head: "let_form_valid tab h a None" "binder_pattern h = p"
      "map_option compound_type_ast a = t" "printed_token_names_known tab (let_form_tokens h a None)"
      and expr_form: "source_printed_body_form tab v (Body [] (Some e))"
      and no_sep: "ty_sym '';'' \<notin> set (printed_block_tokens v)"
      and rest: "read_rust_block n tab rest = Some (Body ss tail)" "list_all (source_token_valid tab) rest"
      by (rule read_source_value_let[OF read[unfolded Binding] source leading], rule render, assumption+)
    obtain f where remainder: "source_printed_body_form tab f (Body ss tail)"
      using remaining[OF rest] by blast
    have v: "printed_block_valid tab v" "printed_block_ast v = Body [] (Some e)"
      "printed_token_names_known tab (printed_block_tokens v)"
      using expr_form unfolding source_printed_body_form_def by simp_all
    have f: "printed_block_valid tab f" "printed_block_ast f = Body ss tail"
      "printed_token_names_known tab (printed_block_tokens f)"
      using remainder unfolding source_printed_body_form_def by simp_all
    let ?form = "prepend_statement_fragment s (printed_let_text h a v)
      (initialized_let_tokens h a (printed_block_tokens v)) (printed_let_steps h a v) f"
    have valid: "printed_block_valid tab ?form"
      using prepend_printed_let[OF head(1) v(1,2) no_sep f(1)] by (simp only: Binding head(2,3))
    have names: "printed_token_names_known tab (printed_block_tokens ?form)"
      using head(4) v(3) f(3) unfolding prepend_statement_fragment_def initialized_let_tokens_def
        printed_token_names_known_def ty_sym_def
      by (simp add: list_all_append)
    have start: "\<not> ty_starts (ty_sym '';'') (printed_block_tokens ?form)"
      by (simp add: prepend_statement_fragment_def initialized_let_tokens_def let_form_tokens_def
          token_name_def ty_sym_def)
    show ?thesis
      by (intro exI[of _ ?form]; use valid names start f(2) in
          \<open>simp add: source_printed_body_form_def prepend_statement_fragment_def join_block_statement_def\<close>)

  qed
qed

lemma append_source_local_function_image:
  assumes read: "read_rust_block fuel tab tokens = Some (Body (SLocalFn decl # ss) tail)"
    and source: "list_all (source_token_valid tab) tokens"
    and body_IH: "\<And>k ts b. k < fuel \<Longrightarrow> read_rust_block k tab ts = Some b \<Longrightarrow>
      list_all (source_token_valid tab) ts \<Longrightarrow> \<exists>form. source_printed_body_form tab form b"
  shows "\<exists>f. source_printed_body_form tab f (Body (SLocalFn decl # ss) tail)"
proof -
  obtain k sig local_body header inside rest where k: "k < fuel"
    and decl: "decl = FnDecl [] Priv sig local_body"
    and header: "read_fn_sig (ty_fuel (token_name ''fn'' # header)) tab header = Some (sig,Group Curly inside # rest)"
    and inside: "read_rust_block k tab inside = Some local_body"
    and after: "read_rust_block k tab rest = Some (Body ss tail)"
    and src: "list_all (source_token_valid tab) header"
    and keyword: "printed_token_names_known tab [token_name ''fn'']"
    using source_first_local_function[OF read source] by blast
  obtain i gs params ret preds where sig: "sig = FnSig i gs params ret preds" by (cases sig)
  obtain spelling g ps r ws where head: "printed_identifier spelling" "decl_name spelling" "symbol tab spelling = Some i"
    "list_all (parameter_valid tab) ps" "map parameter_ast ps = params"
    "return_form_valid tab r" "map_option compound_type_ast r = ret"
    "printed_token_names_known tab [Atom NameTok spelling]"
    "printed_token_names_known tab (function_parameter_tokens ps)"
    "printed_token_names_known tab (return_form_tokens r)"
    "list_all (source_token_valid tab) inside" "list_all (source_token_valid tab) rest"
    "list_all (bare_generic_valid tab) g" "map bare_generic_ast g = gs"
    "list_all (where_predicate_valid tab) ws" "map where_predicate_ast ws = preds"
    "printed_token_names_known tab (bare_generic_header_tokens g)"
    "printed_token_names_known tab (where_clause_tokens ws)"
    by (rule read_source_local_function_header[OF header[unfolded sig] src])
  obtain body_form rest_form where body: "source_printed_body_form tab body_form local_body"
    and rest: "source_printed_body_form tab rest_form (Body ss tail)"
    using body_IH[OF k inside head(11)] body_IH[OF k after head(12)] by blast
  have inner: "printed_block_valid tab body_form" "printed_block_ast body_form = local_body"
    "printed_token_names_known tab (printed_block_tokens body_form)"
    using body unfolding source_printed_body_form_def by simp_all
  have outer: "printed_block_valid tab rest_form" "printed_block_ast rest_form = Body ss tail"
    "printed_token_names_known tab (printed_block_tokens rest_form)"
    using rest unfolding source_printed_body_form_def by simp_all
  let ?form = "prepend_local_function spelling i g ps r ws body_form rest_form"
  have valid: "printed_block_valid tab ?form"
    by (rule prepend_local_function_valid[OF head(1,2,3,4,6,13,15) inner(1) outer(1)])
  have names: "printed_token_names_known tab (printed_block_tokens ?form)"
    using keyword head(8,9,10,17,18) inner(3) outer(3)
    by (simp add: prepend_local_function_def generic_printed_body_function_tokens_def
        printed_token_names_known_def list_all_append token_name_def)
  have ast: "printed_block_ast ?form = Body (SLocalFn decl # ss) tail"
    using head(5,7,14,16) inner(2) outer(2)
    by (simp add: prepend_local_function_def printed_local_function_def
        join_block_statement_def decl sig)
  have start: "\<not> ty_starts (ty_sym '';'') (printed_block_tokens ?form)"
    by (simp add: prepend_local_function_def generic_printed_body_function_tokens_def ty_sym_def)
  show ?thesis using valid names ast start unfolding source_printed_body_form_def by blast
qed

lemma append_parsed_control_image:
  assumes read: "read_rust_block (Suc n) tab tokens = Some (Body (SExpr exp semi # ss) tail)"
    and source: "list_all (source_token_valid tab) tokens"
    and no_semi: "\<not> ty_starts (ty_sym '';'') tokens" and block: "block_expression exp"
    and remaining: "\<And>ts b. read_rust_block n tab ts = Some b \<Longrightarrow>
      list_all (source_token_valid tab) ts \<Longrightarrow> \<exists>f. source_printed_body_form tab f b"
    and control: "\<And>ts e rest. read_prefix n tab True ts = Some (e,rest) \<Longrightarrow>
      list_all (source_token_valid tab) ts \<Longrightarrow> block_expression e \<Longrightarrow>
      \<exists>f. control_image tab f e \<and> list_all (source_token_valid tab) rest"
  shows "\<exists>f. source_printed_body_form tab f (Body (SExpr exp semi # ss) tail)"
proof -
  obtain rest after where pref: "read_prefix n tab True tokens = Some (exp,after)"
    and after: "after = (if semi then ty_sym '';'' # rest else rest)"
    and parsed_rest: "read_rust_block n tab rest = Some (Body ss tail)"
    and nonlast: "\<not> semi \<Longrightarrow> Body ss tail \<noteq> Body [] None"
  proof (rule source_block_statement_parts[OF read no_semi block])
    fix after rest
    assume pref: "read_prefix n tab True tokens = Some (exp,after)"
      and shape: "after = (if semi then ty_sym '';'' # rest else rest)"
      and body: "read_rust_block n tab rest = Some (Body ss tail)"
      and ending: "\<not> semi \<Longrightarrow> Body ss tail \<noteq> Body [] None"
    show thesis by (rule that[OF pref shape body ending])
  qed
  obtain f where form: "printed_control_valid tab f" "printed_control_ast f = exp"
    "printed_token_names_known tab (printed_control_tokens f)" and clean: "ty_sym '';'' \<notin> set (printed_control_tokens f)"
    and after_source: "list_all (source_token_valid tab) after"
    using control[OF pref source block] unfolding control_image_def by blast
  have exact_semi: "ty_same_atom (ty_sym '';'' ) tok \<Longrightarrow> tok = ty_sym '';''" for tok
    by (cases tok; simp add: ty_sym_def)
  have front: "\<not> ty_starts (ty_sym '';'' ) (printed_control_tokens f)" using clean
    by (cases "printed_control_tokens f"; auto dest: exact_semi)
  have rest_source: "list_all (source_token_valid tab) rest"
    using after_source unfolding after by (cases semi; simp)
  obtain rest_form where f: "source_printed_body_form tab rest_form (Body ss tail)"
    using remaining[OF parsed_rest rest_source] by blast
  have rest: "printed_block_valid tab rest_form" "printed_block_ast rest_form = Body ss tail"
    "printed_token_names_known tab (printed_block_tokens rest_form)"
    "\<not> ty_starts (ty_sym '';'' ) (printed_block_tokens rest_form)"
    using f unfolding source_printed_body_form_def by simp_all
  let ?form = "prepend_printed_control semi f rest_form"
  have enough_rest: "\<not> semi \<Longrightarrow> printed_block_ast rest_form \<noteq> Body [] None"
    unfolding rest(2) by (rule nonlast)
  have no_leading: "\<not> semi \<Longrightarrow> \<not> ty_starts (ty_sym '';'') (printed_block_tokens rest_form)"
    by (rule rest(4))
  have valid: "printed_block_valid tab ?form"
    by (rule prepend_printed_control_valid[OF form(1) rest(1) no_leading enough_rest])
  have names: "printed_token_names_known tab (printed_block_tokens ?form)"
    using form(3) rest(3)
    by (cases semi; simp add: prepend_printed_control_def
        printed_token_names_known_def ty_sym_def list_all_append)
  have start: "\<not> ty_starts (ty_sym '';'') (printed_block_tokens ?form)"
  proof -
    have nonempty: "printed_control_tokens f \<noteq> []"
      using form(1) unfolding printed_control_valid_def by simp
    then obtain t ts where tokens: "printed_control_tokens f = t # ts"
      by (cases "printed_control_tokens f"; auto)
    show ?thesis
      using front unfolding prepend_printed_control_def tokens by simp
  qed
  show ?thesis using valid names form(2) rest(2) start
    by (intro exI[of _ ?form];
       simp add: source_printed_body_form_def prepend_printed_control_def join_block_statement_def)
qed


lemma expression_image_tail:
  assumes image: "expression_image tab e"
  obtains f where "source_printed_body_form tab f (Body [] (Some e))"
      "ty_sym '';'' \<notin> set (printed_block_tokens f)"
      "parses_operand tab 0 (printed_block_tokens f) e" "expression_tail_tokens (printed_block_tokens f)"
      "starts_block_expression (printed_block_tokens f) \<Longrightarrow> block_expression e"
proof -
  obtain a where form: "source_argument_form tab a e"
    and semi: "ty_sym '';'' \<notin> set (argument_tokens a)" and head: "expression_tail_tokens (argument_tokens a)"
    and start: "starts_block_expression (argument_tokens a) \<longrightarrow> block_expression e"
    using expression_image_argument[OF image] by blast
  let ?ts = "argument_tokens a"
  let ?xs = "argument_text a"
  let ?n = "argument_steps a"
  have print: "expression_text tab 0 e = ?xs" and lx: "scans_as ?n ?xs ?ts" "?n \<le> length ?xs"
    and chars: "?xs \<noteq> []" "\<not> lx_space (hd ?xs)"
    and operand: "parses_operand tab 0 ?ts e" and names: "printed_token_names_known tab ?ts"
    using form unfolding source_argument_form_def printed_argument_valid_def by auto
  have valid: "printed_block_valid tab (printed_expression_tail e ?xs ?ts ?n)"
  proof (rule printed_expression_tail_valid[OF print lx chars head])
    fix fuel
    assume budget: "4 * weight ?ts + 2 \<le> fuel"
    have bound: "4 * weight ?ts + 2 \<le> Suc fuel" using budget by arith
    have read: "read_expr (Suc fuel) tab True 0 ?ts = Some (e,[])"
      using operand[unfolded parses_operand_def, rule_format, OF bound, of "[]"] by simp
    obtain lhs tail where lhs: "read_prefix fuel tab True ?ts = Some (lhs,tail)"
      and suffix: "read_suffix fuel tab True 0 lhs tail = Some (e,[])"
      using read by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
    show "read_statement_expr (read_prefix fuel tab True) (read_suffix fuel tab True 0) ?ts = Some (e,[])"
    proof (cases "starts_block_expression ?ts")
      case True
      have block: "block_expression e" using True start by simp
      have parsed: "read_prefix fuel tab True ?ts = Some (e,[])"
        using read_suffix_block_origin[OF suffix block] lhs by simp
      then show ?thesis by (simp add: read_statement_expr_def True)
    next
      case False
      then show ?thesis by (simp add: read_statement_expr_def lhs suffix)
    qed
  qed
  have exact_semi: "ty_same_atom (ty_sym '';'' ) tok \<Longrightarrow> tok = ty_sym '';''" for tok
    by (cases tok; simp add: ty_sym_def)
  have semicolon: "\<not> ty_starts (ty_sym '';'' ) ?ts" using semi
    by (cases ?ts; auto dest: exact_semi)
  have tail: "source_printed_body_form tab (printed_expression_tail e ?xs ?ts ?n) (Body [] (Some e))"
    using valid names semicolon by (simp add: source_printed_body_form_def printed_expression_tail_def)
  show thesis by (rule that[OF tail]; simp add: printed_expression_tail_def semi operand head start)
qed

private lemma general_statement_origin:
  assumes read: "read_rust_block (Suc n) tab ts = Some (Body (s # ss) tail)"
    and leading: "\<not> ty_starts (ty_sym '';'') ts"
  obtains t rest where "ts = t # rest"
    "\<And>e. s = SReturn e \<Longrightarrow> t = token_name ''return''"
    "\<And>p a e. s = SLet p a e \<Longrightarrow> t = token_name ''let''"
    "\<And>e semi. s = SExpr e semi \<Longrightarrow> \<not> block_expression e \<Longrightarrow>
      semi \<and> (\<exists>remaining. read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ts = Some (e,remaining) \<and>
        read_rust_block n tab (tl remaining) = Some (Body ss tail))"
proof -
  obtain t rest where ts: "ts = t # rest" using read
    by (cases ts; simp del: read_rust_block.simps add: read_rust_block.simps(2))
  have semi: "t \<noteq> ty_sym '';''"
    using leading unfolding ts by (cases t; auto simp: ty_sym_def)
  let ?result = "Some (Body (s # ss) tail)"
  let ?add = "\<lambda>st. map_option (\<lambda>body. case body of Body xs r \<Rightarrow> Body (st # xs) r)"
  have first: "s = st" if added: "?add st result = ?result" for st result
    using added by (auto simp: map_option_eq_Some dest: inserted_statement)
  consider (Binding) "t = token_name ''let''"
    | (Returned) "t = token_name ''return''"
    | (Other) "t \<noteq> token_name ''let''" "t \<noteq> token_name ''return''"
    by blast
  then show thesis
  proof cases
    case Binding
    have shape: "\<exists>pat anno init. s = SLet pat anno init"
    proof (rule ordinary_let_parts[OF read[unfolded ts Binding]])
      fix binding stop later lhs rhs pats anno pat ty init tail_ss
      assume "s # ss = SLet pat ty init # tail_ss"
      then show ?thesis by simp
    qed
    show thesis by (rule that[OF ts]; use shape Binding in auto)
  next
    case Returned
    have shape: "\<exists>e. s = SReturn e"
    proof (rule ordinary_return_parts[OF read[unfolded ts Returned]])
      fix used stop e tail_ss
      assume "s # ss = SReturn e # tail_ss"
      then show ?thesis by simp
    qed
    show thesis by (rule that[OF ts]; use shape Returned in auto)
  next
    case Other
    consider (Transfer) "t = token_name ''break'' \<or> t = token_name ''continue''"
      | (Local) "t \<noteq> token_name ''break''" "t \<noteq> token_name ''continue''" "t = token_name ''fn''"
      | (Expression) "t \<noteq> token_name ''break''" "t \<noteq> token_name ''continue''" "t \<noteq> token_name ''fn''"
      by blast
    then have just: "(\<forall>e. s \<noteq> SReturn e) \<and> (\<forall>p a e. s \<noteq> SLet p a e)
      \<and> (\<forall>e semi. s = SExpr e semi \<longrightarrow> \<not> block_expression e \<longrightarrow> semi \<and> (\<exists>after. read_statement_expr
         (read_prefix n tab True) (read_suffix n tab True 0) ts = Some (e,after) \<and>
         read_rust_block n tab (tl after) = Some (Body ss tail)))"
    proof cases
      case Transfer
      let ?st = "if t = token_name ''break'' then SBreak else SContinue"
      let ?until = "if rest = [] then Some [] else after_token (ty_sym '';'') rest"
      have expr: "(?until \<bind> (\<lambda>after. ?add ?st (read_rust_block n tab after))) = ?result"
        using read[unfolded ts]
        by (subst (asm) read_rust_block.simps(2); simp only: Let_def list.case if_not_P[OF semi]
              if_not_P[OF Other(1)] if_not_P[OF Other(2)] if_P[OF Transfer])
      obtain after where "?add ?st (read_rust_block n tab after) = ?result"
        using expr by (auto simp: Option.bind_eq_Some_conv)
      from first[OF this] show ?thesis by (auto split: if_splits)
    next
      case Local
      have sep: "\<not> (t = token_name ''break'' \<or> t = token_name ''continue'')" using Local by simp
      have expr: "(read_fn_sig (ty_fuel ts) tab rest \<bind> (\<lambda>(sig, after).
        take_block after \<bind> (\<lambda>(inner, more). read_rust_block n tab inner \<bind>
          (\<lambda>b. ?add (SLocalFn (FnDecl [] Priv sig b)) (read_rust_block n tab more))))) = ?result"
        using read[unfolded ts] unfolding ts
        by (subst (asm) read_rust_block.simps(2); simp only: Let_def list.case if_not_P[OF semi]
              if_not_P[OF Other(1)] if_not_P[OF Other(2)] if_not_P[OF sep] if_P[OF Local(3)])
      obtain sig b more where "?add (SLocalFn (FnDecl [] Priv sig b)) (read_rust_block n tab more) = ?result"
        using expr by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
      from first[OF this] show ?thesis by auto
    next
      case Expression
      have sep: "\<not> (t = token_name ''break'' \<or> t = token_name ''continue'')" using Expression by simp
      let ?read = "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ts"
      let ?result_for = "\<lambda>e after. if after = [] then Some (Body [] (Some e))
         else if ty_starts (ty_sym '';'') after then ?add (SExpr e True) (read_rust_block n tab (tl after))
         else if block_expression e then ?add (SExpr e False) (read_rust_block n tab after) else assertion_block (read_rust_block n tab) ts"
      have expr: "(?read \<bind> (\<lambda>(e,after). ?result_for e after)) = ?result"
        using read[unfolded ts] unfolding ts
        by (subst (asm) read_rust_block.simps(2); simp only: Let_def list.case if_not_P[OF semi]
              if_not_P[OF Other(1)] if_not_P[OF Other(2)] if_not_P[OF sep] if_not_P[OF Expression(3)])
      obtain e after where parsed: "?read = Some (e,after)" and res: "?result_for e after = ?result"
        using expr by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
      show ?thesis
      proof (cases "after = []")
        case True
        then show ?thesis using res by simp
      next
        case False
        note nonempty = False
        show ?thesis
        proof (cases "ty_starts (ty_sym '';'') after")
          case True
          have added: "?add (SExpr e True) (read_rust_block n tab (tl after)) = ?result"
            using res nonempty True by simp
          obtain more where more: "read_rust_block n tab (tl after) = Some more"
            using added by (auto simp: map_option_eq_Some)
          obtain xs result where block: "more = Body xs result" by (cases more; auto)
          have first: "s = SExpr e True" and remainder: "read_rust_block n tab (tl after) = Some (Body ss tail)"
            using added more unfolding block by simp_all
          show ?thesis using first parsed remainder by blast
        next
          case False
          note no_semi = False
          show ?thesis
          proof (cases "block_expression e")
            case False
            then have "assertion_block (read_rust_block n tab) ts = ?result"
              using res nonempty no_semi by simp
            then show ?thesis by auto
          next
            case True
            then have added: "?add (SExpr e False) (read_rust_block n tab after) = ?result"
              using res nonempty no_semi by simp
            show ?thesis using first[OF added] True by simp
          qed
        qed
      qed
    qed
    show thesis by (rule that[OF ts]; use just in blast)
  qed
qed


private lemma nonblock_expression_statement_parts:
  assumes read: "read_rust_block (Suc n) tab ts = Some (Body (SExpr e semi # ss) tail)"
    and leading: "\<not> ty_starts (ty_sym '';'') ts" and nonblock: "\<not> block_expression e"
  obtains rest where "semi"
    "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ts = Some (e,rest)"
    "read_rust_block n tab (tl rest) = Some (Body ss tail)"
proof (rule general_statement_origin[OF read leading])
  fix t rest
  assume part: "\<And>x flag. SExpr e semi = SExpr x flag \<Longrightarrow> \<not> block_expression x \<Longrightarrow>
       flag \<and> (\<exists>remaining. read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ts =
                    Some (x,remaining) \<and> read_rust_block n tab (tl remaining) = Some (Body ss tail))"
  from part[OF refl nonblock] show thesis using that by blast
qed

private lemma prepend_plain_statement_image:
  assumes head: "source_printed_body_form tab f (Body [] (Some e))"
    and read: "parses_operand tab 0 (printed_block_tokens f) e"
    and token_head: "expression_tail_tokens (printed_block_tokens f)"
    and plain: "\<not> starts_block_expression (printed_block_tokens f)"
    and tail: "source_printed_body_form tab tail_form (Body ss tail)"
  shows "\<exists>g. source_printed_body_form tab g (Body (SExpr e True # ss) tail)"
proof -
  let ?g = "prepend_statement_fragment (SExpr e True)
      (printed_block_content f) (printed_block_tokens f) (printed_block_steps f) tail_form"
  have head: "printed_block_valid tab f" "printed_block_ast f = Body [] (Some e)"
      "printed_token_names_known tab (printed_block_tokens f)" "\<not> ty_starts (ty_sym '';'') (printed_block_tokens f)"
    using head unfolding source_printed_body_form_def by simp_all
  have tail: "printed_block_valid tab tail_form" "printed_block_ast tail_form = Body ss tail"
    "printed_token_names_known tab (printed_block_tokens tail_form)"
    using tail unfolding source_printed_body_form_def by simp_all
  have valid: "printed_block_valid tab ?g"
    by (rule prepend_parsed_expression_statement[OF head(1,2) read token_head plain tail(1)])
  have names: "printed_token_names_known tab (printed_block_tokens ?g)"
    using head(3) tail(3) by (simp add: prepend_statement_fragment_def printed_token_names_known_def list_all_append ty_sym_def)
  have front: "\<not> ty_starts (ty_sym '';'') (printed_block_tokens ?g)"
    using head(4) token_head by (cases "printed_block_tokens f"; simp add: prepend_statement_fragment_def expression_tail_tokens_def)
  show ?thesis using valid names front tail(2)
    by (intro exI[of _ ?g]; simp add: source_printed_body_form_def prepend_statement_fragment_def join_block_statement_def)
qed

lemma append_source_assertion_image:
  assumes read: "read_rust_block (Suc n) tab ts = Some (Body (SMacro m # ss) tail)"
    and source: "list_all (source_token_valid tab) ts"
    and leading: "\<not> ty_starts (ty_sym '';'') ts"
    and cont: "\<And>xs. read_rust_block n tab xs = Some (Body ss tail) \<Longrightarrow>
      list_all (source_token_valid tab) xs \<Longrightarrow> \<exists>f. source_printed_body_form tab f (Body ss tail)"
  shows "\<exists>f. source_printed_body_form tab f (Body (SMacro m # ss) tail)"
proof -
  obtain t rest where ts: "ts = t # rest" using read by (cases ts; auto)
  have not_semi: "t \<noteq> ty_sym '';''" using leading unfolding ts by (cases t; auto simp: ty_sym_def)
  have excluded: "(case r of Body xs b \<Rightarrow> Body (st # xs) b) = Body (SMacro m # ss) tail \<longleftrightarrow>
       st = SMacro m \<and> r = Body ss tail" for r st by (cases r; simp)
  have reached: "assertion_block (read_rust_block n tab) ts = Some (Body (SMacro m # ss) tail)"
    using read unfolding ts
    apply (subst (asm) read_rust_block.simps(2))
    by (auto simp: not_semi Let_def Option.bind_eq_Some_conv map_option_eq_Some excluded
       split: prod.splits if_splits del: read_rust_block.simps assertion_only; metis surj_pair)
  obtain xs where part: "read_assertion ts = Some (m,xs)" "read_rust_block n tab xs = Some (Body ss tail)"
    using reached by auto
  have origin: "assertion_form tab m" "printed_token_names_known tab (macro_tokens m)" "list_all (source_token_valid tab) xs"
    using read_assertion_origin[OF part(1) source] by blast+
  obtain f where g: "source_printed_body_form tab f (Body ss tail)" using cont[OF part(2) origin(3)] by blast
  have after: "printed_block_valid tab f" "printed_block_ast f = Body ss tail"
              "printed_token_names_known tab (printed_block_tokens f)" using g unfolding source_printed_body_form_def by simp_all
  have printed: "printed_block_valid tab (prepend_assertion m f)" by (rule prepend_assertion_valid[OF origin(1) after(1)])
  have names: "printed_token_names_known tab (macro_tokens m @ printed_block_tokens f)"
    using origin(2) after(3) by (simp add: printed_token_names_known_def list_all_append)
  have first: "\<not> ty_starts (ty_sym '';'') (macro_tokens m @ printed_block_tokens f)"
    by (cases m; simp add: ty_sym_def)
  show ?thesis using printed names first after(2)
    by (intro exI[of _ "prepend_assertion m f"]; simp add: source_printed_body_form_def prepend_assertion_def join_block_statement_def)
qed

lemma read_module_body_image_step:
  assumes read: "read_rust_block (Suc n) tab tokens = Some b"
    and source: "list_all (source_token_valid tab) tokens"
    and continuation: "\<And>k ts b. k < Suc n \<Longrightarrow> read_rust_block k tab ts = Some b \<Longrightarrow>
      list_all (source_token_valid tab) ts \<Longrightarrow> \<exists>f. source_printed_body_form tab f b"
    and expr: "\<And>input e. read_expr n tab True 0 input = Some (e,[]) \<Longrightarrow>
      list_all (source_token_valid tab) input \<Longrightarrow> expression_image tab e"
    and stmt: "\<And>input e rest. read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) input = Some (e,rest) \<Longrightarrow>
      list_all (source_token_valid tab) input \<Longrightarrow> expression_image tab e \<and> list_all (source_token_valid tab) rest"
    and control: "\<And>input e rest. read_prefix n tab True input = Some (e,rest) \<Longrightarrow>
      list_all (source_token_valid tab) input \<Longrightarrow> block_expression e \<Longrightarrow>
      \<exists>f. control_image tab f e \<and> list_all (source_token_valid tab) rest"
  shows "\<exists>f. source_printed_body_form tab f b"
proof -
  have body: "\<exists>f. source_printed_body_form tab f inner"
    if "read_rust_block n tab ts = Some inner" "list_all (source_token_valid tab) ts" for ts inner
    by (rule continuation[OF _ that]; simp)
  have cert: "\<exists>f. source_printed_body_form tab f (Body [] (Some e)) \<and>
      ty_sym '';'' \<notin> set (printed_block_tokens f)"
    if "read_expr n tab True 0 input = Some (e,[])" "list_all (source_token_valid tab) input" for input e
    using expression_image_tail[OF expr[OF that]] by blast
  have empty: "\<exists>f. source_printed_body_form tab f (Body [] None)"
  proof -
    have "binary_block_valid tab [] None" by (simp add: binary_block_valid_def)
    from ordinary_printed_block_valid[OF this] show ?thesis
      by (intro exI[of _ "ordinary_printed_block [] None"];
          simp add: source_printed_body_form_def ordinary_printed_block_def binary_block_ast_def printed_token_names_known_def)
  qed
  show ?thesis
  proof (cases "ty_starts (ty_sym '';'') tokens")
    case True
    have exact: "ty_same_atom (ty_sym '';'' ) tok \<Longrightarrow> tok = ty_sym '';''" for tok
      by (cases tok; simp add: ty_sym_def)
    obtain ts where tokens: "tokens = ty_sym '';'' # ts" using True by (cases tokens; auto dest: exact)
    have rest: "read_rust_block n tab ts = Some b"
      using read[unfolded tokens] by (subst (asm) read_rust_block.simps(2); simp only: Let_def list.case refl if_True)
    show ?thesis by (rule body[OF rest]; use source in \<open>simp add: tokens\<close>)
  next
    case False
    note leading = False
    obtain ss tail where b: "b = Body ss tail" by (cases b)
    show ?thesis
    proof (cases ss)
      case Nil
      show ?thesis
      proof (cases tail)
        case None
        show ?thesis using empty unfolding b Nil None .
      next
        case (Some e)
        have actual: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) tokens = Some (e,[])"
          by (rule source_bare_block_tail[OF read[unfolded b Nil Some] leading])
        have image: "expression_image tab e" using stmt[OF actual source] by simp
        show ?thesis using expression_image_tail[OF image] unfolding b Nil Some by blast
      qed
    next
      case (Cons s ss)
      have step: "read_rust_block (Suc n) tab tokens = Some (Body (s # ss) tail)"
        using read unfolding b Cons .
      from step show ?thesis
      proof (cases "source_statement_form_supported s")
        case True
        obtain f rest where f: "statement_valid tab f" "statement_ast f = s"
          "printed_token_names_known tab (statement_head_tokens f)"
          and rest: "read_rust_block n tab rest = Some (Body ss tail)" "list_all (source_token_valid tab) rest"
          by (rule read_source_ordinary_statement[OF step source leading True])
        obtain g where g: "source_printed_body_form tab g (Body ss tail)" using body[OF rest] by blast
        have tail: "printed_block_valid tab g" "printed_block_ast g = Body ss tail"
          "printed_token_names_known tab (printed_block_tokens g)"
          using g unfolding source_printed_body_form_def by simp_all
        let ?f = "prepend_printed_statement f g"
        have valid: "printed_block_valid tab ?f" by (rule prepend_printed_statement_valid[OF f(1) tail(1)])
        have known: "printed_token_names_known tab (printed_block_tokens ?f)" using f(3) tail(3)
          by (simp add: prepend_printed_statement_def printed_token_names_known_def ty_sym_def)
        show ?thesis using valid known f(2) tail(2)
            binary_statement_not_semicolon[OF f(1), of "ty_sym '';'' # printed_block_tokens g"]
          by (intro exI[of _ ?f];
              simp add: source_printed_body_form_def prepend_printed_statement_def join_block_statement_def b Cons)
      next
        case False
        consider (Binding) "(\<exists>e. s = SReturn (Some e)) \<or> (\<exists>p t e. s = SLet p t (Some e))"
          | (Expr) e semi where "s = SExpr e semi" | (Local) fn where "s = SLocalFn fn"
          | (Assertion) m where "s = SMacro m"
          using False by (cases s; auto simp: all_opt_def split: option.splits)
        then show ?thesis
        proof cases
          case Binding
          show ?thesis unfolding b Cons
          proof (rule prepend_source_let_return[OF step source leading Binding])
            fix e input
            assume "read_expr n tab True 0 input = Some (e,[])" "list_all (source_token_valid tab) input"
            then show "\<exists>f. source_printed_body_form tab f (Body [] (Some e)) \<and> ty_sym '';'' \<notin> set (printed_block_tokens f)"
              by (rule cert)
          next
            fix rest
            assume "read_rust_block n tab rest = Some (Body ss tail)" "list_all (source_token_valid tab) rest"
            then show "\<exists>f. source_printed_body_form tab f (Body ss tail)" by (rule body)
          qed
        next
          case (Expr e semi)
          show ?thesis
          proof (cases "block_expression e")
            case True
            show ?thesis unfolding b Cons Expr
            proof (rule append_parsed_control_image[OF step[unfolded Expr] source leading True])
              fix ts b
              assume "read_rust_block n tab ts = Some b" "list_all (source_token_valid tab) ts"
              then show "\<exists>f. source_printed_body_form tab f b" by (rule body)
            next
              fix ts e rest
              assume "read_prefix n tab True ts = Some (e,rest)" "list_all (source_token_valid tab) ts" "block_expression e"
              then show "\<exists>f. control_image tab f e \<and> list_all (source_token_valid tab) rest" by (rule control)
            qed
          next
            case False
            obtain rest where semi: "semi"
              and read: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) tokens = Some (e,rest)"
              and tail: "read_rust_block n tab (tl rest) = Some (Body ss tail)"
              by (rule nonblock_expression_statement_parts[OF step[unfolded Expr] leading False])
            have img: "expression_image tab e" and valid: "list_all (source_token_valid tab) rest" using stmt[OF read source] by simp_all
            have rest: "list_all (source_token_valid tab) (tl rest)" using valid by (cases rest; simp)
            obtain g where g: "source_printed_body_form tab g (Body ss tail)" using body[OF tail rest] by blast
            obtain f where f: "source_printed_body_form tab f (Body [] (Some e))"
              "parses_operand tab 0 (printed_block_tokens f) e"
              "expression_tail_tokens (printed_block_tokens f)"
              "\<not> starts_block_expression (printed_block_tokens f)"
              using expression_image_tail[OF img] False by blast
            have flag: "semi = True" using semi by simp
            show ?thesis unfolding b Cons Expr flag by (rule prepend_plain_statement_image[OF f g])
          qed
        next
          case (Assertion m)
          show ?thesis unfolding b Cons Assertion
            by (rule append_source_assertion_image[OF step[unfolded Assertion] source leading]; rule body)
        next
          case (Local fn)
          show ?thesis unfolding b Cons Local
          proof (rule append_source_local_function_image[OF step[unfolded Local] source])
            fix k ts b
            assume "k < Suc n" "read_rust_block k tab ts = Some b" "list_all (source_token_valid tab) ts"
            then show "\<exists>f. source_printed_body_form tab f b" by (rule continuation)
          qed
        qed
      qed
    qed
  qed
qed

end

end
