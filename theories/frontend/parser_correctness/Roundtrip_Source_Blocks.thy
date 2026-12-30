theory Roundtrip_Source_Blocks
  imports Roundtrip_Signature_Parameters Roundtrip_Source_Binary_Expressions Roundtrip_Functions
begin

context begin

lemma assertion_only [simp]:
  "assertion_block sub ts = Some (Body (s # ss) tail) \<longleftrightarrow>
    (\<exists>m more. s = SMacro m \<and> read_assertion ts = Some (m,more) \<and>
       sub more = Some (Body ss tail))"
proof (cases "read_assertion ts")
  case None
  then show ?thesis by (simp add: assertion_block_def)
next
  case (Some z)
  obtain m more where z: "z = (m,more)" by (cases z; simp)
  show ?thesis
  proof (cases "sub more")
    case None
    with Some z show ?thesis by (simp add: assertion_block_def)
  next
    case (Some b)
    show ?thesis using Some z \<open>read_assertion ts = Some z\<close> by (cases b; auto simp: assertion_block_def)
  qed
qed

lemma assertion_not_empty [simp]:
  "assertion_block sub ts \<noteq> Some (Body [] tail)"
proof -
  have never: "(case b of Body xs r \<Rightarrow> Body (SMacro m # xs) r) \<noteq> Body [] tail"
    for m b by (cases b; simp)
  show ?thesis by (auto simp: assertion_block_def Option.bind_eq_Some_conv map_option_eq_Some never split: prod.splits)
qed

lemma split_plain_source_tokens:
  assumes "split_plain sep ts = (lhs,tail)" "list_all (source_token_valid tab) ts"
  shows "list_all (source_token_valid tab) lhs \<and> list_all (source_token_valid tab) tail"
  using assms
proof (induction ts arbitrary: lhs tail)
  case Nil
  then show ?case by simp
next
  case (Cons t ts)
  show ?case
  proof (cases "ty_same_atom sep t")
    case True
    then show ?thesis using Cons.prems by simp
  next
    case False
    obtain shortened rest where split: "split_plain sep ts = (shortened,rest)" by (cases "split_plain sep ts"; simp)
    have valid: "list_all (source_token_valid tab) ts" and t: "source_token_valid tab t"
      using Cons.prems(2) by simp_all
    have both: "list_all (source_token_valid tab) shortened \<and> list_all (source_token_valid tab) rest"
      by (rule Cons.IH[OF split valid])
    have lhs: "lhs = t # shortened" and tail: "tail = rest"
      using Cons.prems(1) False split by simp_all
    show ?thesis unfolding lhs tail using t both by simp
  qed
qed

lemma source_read_whole:
  "whole reader ts = Some x \<Longrightarrow> reader ts = Some (x,[])"
  unfolding whole_def by (auto split: option.splits prod.splits list.splits)

lemma optional_source_image:
  assumes read: "(if absent then Some None else map_option Some (whole reader ts)) = Some x"
    and source: "list_all (source_token_valid tab) ts" and good: "all_opt supported x"
    and element: "\<And>x. reader ts = Some (x,[]) \<Longrightarrow> supported x \<Longrightarrow>
      list_all (source_token_valid tab) ts \<Longrightarrow> \<exists>f. valid f \<and> ast f = x"
  shows "\<exists>f. all_opt valid f \<and> map_option ast f = x"
proof (cases absent)
  case True
  then have "x = None" using read by simp
  then show ?thesis by (intro exI[of _ None]; simp add: all_opt_def)
next
  case False
  obtain y where shape: "x = Some y" and read: "whole reader ts = Some y"
    using read False by (auto simp: map_option_eq_Some)
  have y: "supported y" using good unfolding shape all_opt_def by simp
  obtain f where f: "valid f" "ast f = y" using element[OF source_read_whole[OF read] y source] by blast
  show ?thesis using f unfolding shape by (intro exI[of _ "Some f"]; simp add: all_opt_def)
qed

fun source_statement_form_supported where
  "source_statement_form_supported (SLet p t e) =
    all_opt source_binary_expr e"
| "source_statement_form_supported (SExpr e semi) = (semi \<and> source_binary_expr e)"
| "source_statement_form_supported (SReturn e) = all_opt source_binary_expr e"
| "source_statement_form_supported SBreak = True"
| "source_statement_form_supported SContinue = True"
| "source_statement_form_supported (SLocalFn _) = False"
| "source_statement_form_supported (SMacro _) = False"

private definition source_statement_form where
  "source_statement_form tab f s =
     (statement_valid tab f \<and> statement_ast f = s \<and>
      printed_token_names_known tab (statement_head_tokens f))"

lemma ordinary_let_parts:
  assumes read: "read_rust_block (Suc n) tab (token_name ''let'' # tokens) = Some (Body ss tail)"
  obtains binding stop rest lhs rhs pats anno pat type init tail_ss where
    "split_plain (ty_sym '';'') tokens = (binding,stop)"
    "after_token (ty_sym '';'') stop = Some rest"
    "split_plain (ty_sym ''='') binding = (lhs,rhs)"
    "split_plain (ty_sym '':'') lhs = (pats,anno)"
    "read_pattern (ty_fuel (token_name ''let'' # tokens)) tab pats = Some pat"
    "(if anno = [] then Some None else map_option Some (whole (read_type (ty_fuel (token_name ''let'' # tokens)) tab) (tl anno))) = Some type"
    "(if rhs = [] then Some None else map_option Some (whole (read_expr n tab True 0) (tl rhs))) = Some init"
    "read_rust_block n tab rest = Some (Body tail_ss tail)"
    "ss = SLet pat type init # tail_ss"
proof -
  note block = read[simplified read_rust_block.simps(2) Let_def list.case]
  obtain binding stop where stop: "split_plain (ty_sym '';'') tokens = (binding,stop)"
    by (cases "split_plain (ty_sym '';'') tokens"; simp)
  obtain lhs rhs where lhs: "split_plain (ty_sym ''='') binding = (lhs,rhs)"
    by (cases "split_plain (ty_sym ''='') binding"; simp)
  obtain pats anno where pats: "split_plain (ty_sym '':'') lhs = (pats,anno)"
    by (cases "split_plain (ty_sym '':'') lhs"; simp)
  have let_ne: "token_name ''let'' \<noteq> ty_sym '';''" by (simp add: token_name_def ty_sym_def)
  note parsed = block[simplified let_ne if_False refl if_True stop lhs pats prod.case]
  obtain rest pat type init tail_ss where result:
    "after_token (ty_sym '';'') stop = Some rest"
    "read_pattern (ty_fuel (token_name ''let'' # tokens)) tab pats = Some pat"
    "(if anno = [] then Some None else map_option Some (whole (read_type (ty_fuel (token_name ''let'' # tokens)) tab) (tl anno))) = Some type"
    "(if rhs = [] then Some None else map_option Some (whole (read_expr n tab True 0) (tl rhs))) = Some init"
    "read_rust_block n tab rest = Some (Body tail_ss tail)"
    "ss = SLet pat type init # tail_ss"
    using parsed by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: blk.splits; metis blk.exhaust)
  show ?thesis by (rule that[OF stop result(1) lhs pats result(2-6)])
qed

lemma ordinary_return_parts:
  assumes read: "read_rust_block (Suc n) tab (token_name ''return'' # tokens) = Some (Body ss tail)"
  obtains used stop return_expr tail_ss where
    "split_plain (ty_sym '';'') tokens = (used,stop)"
    "(if used = [] then Some None else map_option Some (whole (read_expr n tab True 0) used)) = Some return_expr"
    "read_rust_block n tab (tl stop) = Some (Body tail_ss tail)"
    "ss = SReturn return_expr # tail_ss"
proof -
  obtain used stop where parts: "split_plain (ty_sym '';'') tokens = (used,stop)"
    by (cases "split_plain (ty_sym '';'') tokens"; simp)
  have not_let: "token_name ''return'' \<noteq> token_name ''let''" by (simp add: token_name_def)
  have not_semi: "token_name ''return'' \<noteq> ty_sym '';''" by (simp add: token_name_def ty_sym_def)
  have tl_stop: "(if stop = [] then [] else tl stop) = tl stop" by (cases stop; simp)
  note parsed = read[simplified read_rust_block.simps(2) Let_def list.case not_let not_semi if_False refl if_True parts prod.case tl_stop]
  obtain return_expr tail_ss where result:
    "(if used = [] then Some None else map_option Some (whole (read_expr n tab True 0) used)) = Some return_expr"
    "read_rust_block n tab (tl stop) = Some (Body tail_ss tail)"
    "ss = SReturn return_expr # tail_ss"
    using parsed by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: blk.splits; metis blk.exhaust)
  show ?thesis by (rule that[OF parts result])
qed

private lemma ordinary_optional_expr:
  assumes read: "(if absent then Some None else map_option Some (whole (read_expr n tab True 0) ts)) = Some x"
    and source: "list_all (source_token_valid tab) ts" and good: "all_opt source_binary_expr x"
  shows "\<exists>f. all_opt (\<lambda>f. binary_tree_valid tab f \<and> printed_token_names_known tab (binary_tokens 0 f)) f \<and>
    map_option binary_ast f = x"
proof (rule optional_source_image[OF read source good])
  fix e
  assume read: "read_expr n tab True 0 ts = Some (e,[])" and ordinary: "source_binary_expr e"
    and tokens: "list_all (source_token_valid tab) ts"
  show "\<exists>f. (binary_tree_valid tab f \<and> printed_token_names_known tab (binary_tokens 0 f)) \<and> binary_ast f = e"
    using read_source_binary_expression_form[OF read ordinary tokens] unfolding expression_form_def by blast
qed

lemma ordinary_optional_type:
  assumes read: "(if absent then Some None else map_option Some (whole (read_type n tab) ts)) = Some t"
    and source: "list_all (source_token_valid tab) ts"
  shows "\<exists>f. all_opt (\<lambda>f. compound_type_valid tab f \<and> printed_token_names_known tab (compound_type_tokens f)) f \<and>
    map_option compound_type_ast f = t"
proof (cases absent)
  case True
  then show ?thesis using read by (intro exI[of _ None]; simp add: all_opt_def)
next
  case False
  obtain ty where t: "t = Some ty" and parsed: "read_type n tab ts = Some (ty,[])"
    using read False by (auto simp: map_option_eq_Some whole_def split: option.splits prod.splits list.splits)
  obtain f where f: "compound_type_valid tab f" "compound_type_ast f = ty"
    using read_source_compound_type[OF parsed source] by blast
  show ?thesis using f compound_type_names_known[OF f(1)] unfolding t
    by (intro exI[of _ "Some f"]; simp add: all_opt_def)
qed

lemma read_source_ordinary_statement:
  assumes read: "read_rust_block (Suc n) tab tokens = Some (Body (s # ss) tail)"
    and source: "list_all (source_token_valid tab) tokens"
    and leading: "\<not> ty_starts (ty_sym '';'') tokens"
    and supported: "source_statement_form_supported s"
  obtains form rest where "statement_valid tab form" "statement_ast form = s"
    "printed_token_names_known tab (statement_head_tokens form)"
    "read_rust_block n tab rest = Some (Body ss tail)" "list_all (source_token_valid tab) rest"
proof -
  have "tokens \<noteq> []"
  proof
    assume "tokens = []"
    with read have "read_rust_block (Suc n) tab [] = Some (Body (s # ss) tail)" by simp
    then show False by (subst (asm) read_rust_block.simps(2); simp)
  qed
  then obtain tok ts where Cons: "tokens = tok # ts" by (cases tokens; auto)
  have no_semi: "tok \<noteq> ty_sym '';''" using leading unfolding Cons ty_sym_def by auto
  have src: "source_token_valid tab tok" and ts: "list_all (source_token_valid tab) ts"
    using source unfolding Cons by simp_all
  have unsupported_head:
    "(case more of Body xs result \<Rightarrow> Body (unknown # xs) result) \<noteq> Body (s # ss) tail"
    if "\<not> source_statement_form_supported unknown" for more unknown
    using supported that by (cases more; auto)
  note finish = that
  have emit: thesis if ast: "s # ss = first # remaining" and f: "source_statement_form tab f first"
    and rest: "read_rust_block n tab rest = Some (Body remaining tail)" and known: "list_all (source_token_valid tab) rest"
    for first remaining f rest
  proof -
    have f: "statement_valid tab f" "statement_ast f = s"
      "printed_token_names_known tab (statement_head_tokens f)"
      using ast f unfolding source_statement_form_def by simp_all
    have result: "read_rust_block n tab rest = Some (Body ss tail)" using ast rest by simp
    show thesis by (rule finish[OF f result known])
  qed
  consider
    (Binding) "tok = token_name ''let''"
  | (Return) "tok = token_name ''return''"
  | (Transfer) "tok = token_name ''break'' \<or> tok = token_name ''continue''"
  | (LocalFunction) "tok = token_name ''fn''"
  | (Expression) "tok \<noteq> ty_sym '';''" "tok \<noteq> token_name ''let''" "tok \<noteq> token_name ''return''"
      "tok \<noteq> token_name ''break''" "tok \<noteq> token_name ''continue''" "tok \<noteq> token_name ''fn''"
    using no_semi by blast
  then show ?thesis
  proof cases
    case Binding
    obtain binding stop rest lhs rhs pats anno pat type init remaining_statements where
      split_binding: "split_plain (ty_sym '';'') ts = (binding,stop)"
      and semi: "after_token (ty_sym '';'') stop = Some rest"
      and split_value: "split_plain (ty_sym ''='') binding = (lhs,rhs)"
      and split_type: "split_plain (ty_sym '':'') lhs = (pats,anno)"
      and pat: "read_pattern (ty_fuel tokens) tab pats = Some pat"
      and type: "(if anno = [] then Some None else map_option Some (whole (read_type (ty_fuel tokens) tab) (tl anno))) = Some type"
      and init: "(if rhs = [] then Some None else map_option Some (whole (read_expr n tab True 0) (tl rhs))) = Some init"
      and rest: "read_rust_block n tab rest = Some (Body remaining_statements tail)"
      and stmts: "s # ss = SLet pat type init # remaining_statements"
      using ordinary_let_parts[OF read[unfolded Cons Binding]]
      unfolding Cons Binding by blast
    have supported: "all_opt source_binary_expr init"
      using supported stmts by simp_all
    have binding_src: "list_all (source_token_valid tab) binding" and stop: "list_all (source_token_valid tab) stop"
      using split_plain_source_tokens[OF split_binding ts] by simp_all
    have rest_src: "list_all (source_token_valid tab) rest" by (rule after_token_preserves_source[OF stop semi])
    have lhs: "list_all (source_token_valid tab) lhs" and rhs: "list_all (source_token_valid tab) rhs"
      using split_plain_source_tokens[OF split_value binding_src] by simp_all
    have pats: "list_all (source_token_valid tab) pats" and anno: "list_all (source_token_valid tab) anno"
      using split_plain_source_tokens[OF split_type lhs] by simp_all
    have init_toks: "list_all (source_token_valid tab) (tl rhs)" using rhs by (cases rhs; simp)
    have type_toks: "list_all (source_token_valid tab) (tl anno)" using anno by (cases anno; simp)
    obtain h where h: "binder_valid tab h" "binder_pattern h = pat"
      "printed_token_names_known tab (binder_tokens h)"
      using read_source_signature_pattern[OF pat pats] by blast
    obtain t where t: "all_opt (\<lambda>t. compound_type_valid tab t \<and>
           printed_token_names_known tab (compound_type_tokens t)) t"
      "map_option compound_type_ast t = type"
      using ordinary_optional_type[OF type type_toks] by blast
    obtain e where e: "all_opt (\<lambda>e. binary_tree_valid tab e \<and>
           printed_token_names_known tab (binary_tokens 0 e)) e"
      "map_option binary_ast e = init"
      using ordinary_optional_expr[OF init init_toks supported] by blast
    have keyword: "source_token_valid tab (token_name ''let'')" using src unfolding Binding .
    have head: "source_statement_form tab (LetStatement h t e) (SLet pat type init)"
      using keyword h t e
      by (cases t; cases e; simp add: source_statement_form_def let_form_valid_def let_form_ast_def
          let_form_tokens_def all_opt_def annotation_tokens_def initializer_tokens_def
          source_token_valid_def printed_token_names_known_def ty_sym_def list_all_append)
    show ?thesis by (rule emit[OF stmts head rest rest_src])
  next
    case Return
    obtain used stop return_expr remaining_statements where
      split: "split_plain (ty_sym '';'') ts = (used,stop)"
      and read: "(if used = [] then Some None else map_option Some (whole (read_expr n tab True 0) used)) = Some return_expr"
      and rest: "read_rust_block n tab (tl stop) = Some (Body remaining_statements tail)"
      and stmts: "s # ss = SReturn return_expr # remaining_statements"
      by (rule ordinary_return_parts[OF read[unfolded Cons Return]])
    have used: "list_all (source_token_valid tab) used" and stop: "list_all (source_token_valid tab) stop"
      using split_plain_source_tokens[OF split ts] by simp_all
    have tail_src: "list_all (source_token_valid tab) (tl stop)" using stop by (cases stop; simp)
    have valid: "all_opt source_binary_expr return_expr" using supported stmts by simp
    obtain f where f: "all_opt (\<lambda>e. binary_tree_valid tab e \<and>
         printed_token_names_known tab (binary_tokens 0 e)) f" "map_option binary_ast f = return_expr"
      using ordinary_optional_expr[OF read used valid] by blast
    have keyword: "source_token_valid tab (token_name ''return'')" using src unfolding Return .
    have head: "source_statement_form tab (ReturnStatement f) (SReturn return_expr)" using keyword f
      by (cases f; simp add: source_statement_form_def all_opt_def source_token_valid_def printed_token_names_known_def)
    show ?thesis by (rule emit[OF stmts head rest tail_src])
  next
    case Transfer
    have not_earlier: "tok \<noteq> ty_sym '';''" "tok \<noteq> token_name ''let''" "tok \<noteq> token_name ''return''"
      using Transfer by (auto simp: token_name_def ty_sym_def)
    let ?s = "if tok = token_name ''break'' then SBreak else SContinue"
    let ?f = "if tok = token_name ''break'' then BreakStatement else ContinueStatement"
    obtain rest remaining_statements where next_tokens: "(if ts = [] then Some [] else after_token (ty_sym '';'') ts) = Some rest"
      and rest: "read_rust_block n tab rest = Some (Body remaining_statements tail)" and stmts: "s # ss = ?s # remaining_statements"
      using read unfolding Cons
      apply (subst (asm) read_rust_block.simps(2))
      using not_earlier Transfer
      by (auto simp: Let_def Option.bind_eq_Some_conv map_option_eq_Some split: blk.splits if_splits
          del: read_rust_block.simps; metis blk.exhaust)
    have tail_src: "list_all (source_token_valid tab) rest"
      using ts next_tokens by (auto intro: after_token_preserves_source split: if_splits)
    have head: "source_statement_form tab ?f ?s" using Transfer src
      by (auto simp: source_statement_form_def token_name_def source_token_valid_def printed_token_names_known_def)
    show ?thesis by (rule emit[OF stmts head rest tail_src])
  next
    case LocalFunction
    have excluded: "(case more of Body xs result \<Rightarrow> Body (SLocalFn f # xs) result) \<noteq> Body (s # ss) tail"
      for more f by (rule unsupported_head; simp)
    show ?thesis using read unfolding Cons LocalFunction
      apply (subst (asm) read_rust_block.simps(2))
      by (auto simp: Let_def Option.bind_eq_Some_conv map_option_eq_Some token_name_def ty_sym_def
           excluded split: prod.splits del: read_rust_block.simps)
  next
    case Expression
    obtain e remaining where statement:
      "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) tokens = Some (e,remaining)"
      using read unfolding Cons
      apply (subst (asm) read_rust_block.simps(2))
      using Expression
      by (auto simp: Let_def Option.bind_eq_Some_conv split: prod.splits if_splits del: read_rust_block.simps)
    show ?thesis
    proof (cases "remaining = []")
      case True
      show ?thesis using read unfolding Cons
        apply (subst (asm) read_rust_block.simps(2))
        using Expression statement[unfolded Cons] True
        by (simp add: Let_def del: read_rust_block.simps)
    next
      case False
      have excluded: "(case more of Body xs result \<Rightarrow> Body (SExpr e False # xs) result) \<noteq> Body (s # ss) tail"
        for more by (rule unsupported_head; simp)
      have semi: "ty_starts (ty_sym '';'') remaining"
        using read unfolding Cons
        apply (subst (asm) read_rust_block.simps(2))
        using Expression statement[unfolded Cons] False supported
        by (auto simp: Let_def map_option_eq_Some excluded split: if_splits del: read_rust_block.simps)
      obtain remaining_statements where stmts: "s # ss = SExpr e True # remaining_statements"
        and rest: "read_rust_block n tab (tl remaining) = Some (Body remaining_statements tail)"
        using read unfolding Cons
        apply (subst (asm) read_rust_block.simps(2))
        using Expression statement[unfolded Cons] False semi
        by (auto simp: Let_def map_option_eq_Some split: blk.splits del: read_rust_block.simps; metis blk.exhaust)
      have good: "source_binary_expr e" using supported stmts by simp
      obtain f where form: "expression_form tab f e" and lexical: "list_all (source_token_valid tab) remaining"
        using read_source_binary_expression_form[OF ordinary_statement_reads_as_expression[OF statement good]
          good source] by blast
      have head: "source_statement_form tab (ExprStatement f) (SExpr e True)"
        using form by (simp add: expression_form_def source_statement_form_def)
      have rest_src: "list_all (source_token_valid tab) (tl remaining)" using lexical by (cases remaining; simp)
      show ?thesis by (rule emit[OF stmts head rest rest_src])
    qed
  qed
qed

end

end
