theory Roundtrip_Source_Closures
  imports Roundtrip_Printed_Closures Roundtrip_Source_Infix
    Roundtrip_Source_Blocks
begin

context begin

private lemma closure_not_from_call:
  "call_node tab lhs args \<noteq> EClosure moved params ret body"
  unfolding call_node_def by (cases lhs; auto simp: Let_def split: ekind.splits list.splits if_splits)

private lemma closure_not_from_infix:
  "infix_ast op lhs rhs \<noteq> expr_node (EClosure moved params ret body)"
proof (cases op)
  case (OrdinaryInfix b)
  then show ?thesis by (simp add: expr_node_def)
next
  case (AssignmentInfix opt)
  then show ?thesis by (cases opt; simp add: expr_node_def)
qed

private lemma suffix_cannot_make_closure:
  assumes read: "read_suffix n tab records p lhs ts = Some (expr_node (EClosure moved params ret body),rest)"
  shows "lhs = expr_node (EClosure moved params ret body) \<and> ts = rest"
  using read
proof (induction n arbitrary: lhs ts)
  case 0
  then show ?case by simp
next
  case (Suc n)
  from read_source_suffix_step[OF Suc.prems] show ?case
  proof
    assume "lhs = expr_node (EClosure moved params ret body) \<and> ts = rest"
    then show ?thesis .
  next
    assume "\<exists>step after. source_suffix_transition n tab records p lhs ts step after \<and>
        read_suffix n tab records p step after = Some (expr_node (EClosure moved params ret body),rest)"
    then obtain step after where op: "source_suffix_transition n tab records p lhs ts step after"
      and following: "read_suffix n tab records p step after = Some (expr_node (EClosure moved params ret body),rest)"
      by blast
    have "step = expr_node (EClosure moved params ret body)" using Suc.IH[OF following] by simp
    with op show ?thesis
      by (cases rule: source_suffix_transition.cases;
          simp add: expr_node_def closure_not_from_call closure_not_from_infix[unfolded expr_node_def])
  qed
qed

private lemma path_cannot_make_closure:
  "source_path_expression_reader n tab records read ts \<noteq> Some (expr_node (EClosure moved params ret body),rest)"
proof -
  have no_path: "make_path_expr tab ids ap \<noteq> expr_node (EClosure moved params ret body)" for ids ap
    by (cases ids; auto simp: make_path_expr_def expr_node_def split: list.splits)
  show ?thesis unfolding source_path_expression_reader_def
    by (auto simp: no_path[unfolded expr_node_def] expr_node_def Option.bind_eq_Some_conv map_option_eq_Some
        split: if_splits option.splits prod.splits list.splits lexeme.splits delim.splits)
qed

private lemma no_if_closure:
  "read_if_condition n tab c strong tokens = Some (branch,tail) \<Longrightarrow>
    branch yes alt \<noteq> EClosure moved params ret body"
  unfolding read_if_condition_def Let_def
  by (auto simp: map_option_eq_Some apfst_def split: if_splits option.splits prod.splits)

private lemma no_trait_call_closure:
  "read_trait_call n tab parse ts \<noteq> Some (expr_node (EClosure moved params ret body),rest)"
  unfolding read_trait_call_def
  by (auto simp: expr_node_def Option.bind_eq_Some_conv map_option_eq_Some
      split: prod.splits lexeme.splits delim.splits list.splits)

private lemma no_macro_closure:
  "parse_panic ts \<noteq> Some (EClosure moved params ret body)"
  unfolding parse_panic_def
  by (auto split: list.splits lexeme.splits lex_kind.splits option.splits lit.splits)

private lemma read_atom_closure_origin:
  assumes read: "read_prefix (Suc n) tab records (Atom k s # ts) =
      Some (expr_node (EClosure moved args ret body),rest)"
    and literal: "read_lit (Atom k s) = None"
  shows "(k = NameTok \<and> s = ''move'' \<and> moved \<and>
      read_closure (ty_fuel (Atom k s # ts)) tab (read_expr n tab True 0) True ts =
        Some (expr_node (EClosure moved args ret body),rest)) \<or>
    (k = PunctTok \<and> (s = ''|'' \<or> s = ''||'') \<and> \<not> moved \<and>
      read_closure (ty_fuel (Atom k s # ts)) tab (read_expr n tab True 0) False (Atom k s # ts) =
        Some (expr_node (EClosure moved args ret body),rest))"
proof -
  have move_flag: "read_closure f tab parse flag input =
      Some (expr_node (EClosure moved args ret body),rest) \<Longrightarrow> flag = moved"
    for f parse flag input
    unfolding read_closure_def
    by (auto simp: Option.bind_eq_Some_conv expr_node_def split: prod.splits)
  show ?thesis
  proof (cases "k = NameTok \<and> s = ''panic'' \<and> ty_starts (ty_sym ''!'') ts")
    case True
    have "ty_same_atom (ty_sym ''!'') t \<Longrightarrow> t = ty_sym ''!''" for t
      by (cases t; simp add: ty_sym_def)
    with True obtain after where ts: "ts = ty_sym ''!'' # after"
      by (cases ts; auto)
    have "read_prefix (Suc n) tab records (Atom NameTok ''panic'' # ty_sym ''!'' # after) =
       Some (expr_node (EClosure moved args ret body),rest)"
      using read True unfolding ts by simp
    then have False
      by (subst (asm) read_prefix.simps(2); cases after;
          auto simp: Let_def read_lit_def ty_sym_def map_option_eq_Some expr_node_def no_macro_closure
            split: lexeme.splits delim.splits del: read_prefix.simps)
    then show ?thesis by (rule FalseE)
  next
    case False
    show ?thesis using read False
      apply (subst (asm) read_prefix.simps(2))
      apply (simp only: Let_def list.case lexeme.case option.case literal)
      apply (fold source_path_expression_reader_def)
      by (cases k; auto simp: Option.bind_eq_Some_conv map_option_eq_Some expr_node_def apfst_def comp_def
        path_cannot_make_closure[unfolded expr_node_def] no_trait_call_closure[unfolded expr_node_def]
        dest: no_if_closure move_flag[unfolded expr_node_def]
        split: if_splits option.splits list.splits prod.splits lexeme.splits delim.splits)
  qed
qed

private lemma ty_split_one_keeps_input:
  assumes "ty_split_aux sep level acc ts = [p]"
  shows "p = rev acc @ ts"
  using assms
proof (induction ts arbitrary: level acc)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have nonempty: "ty_split_aux sep k a xs \<noteq> []" for k a
    by (induction xs arbitrary: k a; simp add: Let_def split: if_splits prod.splits)
  show ?case
  proof (cases "level = 0 \<and> ty_same_atom x sep")
    case True
    then show ?thesis using Cons.prems nonempty[of 0 "[]"] by simp
  next
    case False
    obtain plus minus where angles: "ty_angle_delta x = (plus,minus)" by (cases "ty_angle_delta x")
    have "ty_split_aux sep (level + plus - minus) (x # acc) xs = [p]"
      using Cons.prems False angles by (simp add: Let_def)
    from Cons.IH[OF this] show ?thesis by simp
  qed
qed

private lemma read_source_closure_parameter:
  assumes read: "read_closure_param k tab ts = Some (p,t)"
    and source: "list_all (source_token_valid tab) ts"
  shows "\<exists>h. (closure_param_valid tab h \<and> printed_token_names_known tab (closure_param_tokens h)) \<and>
        closure_param_ast h = (p,t)"
proof (cases t)
  case None
  obtain chunk where piece: "ty_parts (ty_sym '':'') ts = [chunk]"
    and parse: "read_pattern k tab chunk = Some p"
    using read[unfolded None read_closure_param_def]
    by (cases "ty_parts (ty_sym '':'') ts"; auto simp: map_option_eq_Some apsnd_def split: list.splits prod.splits)
  have ts: "chunk = ts" using ty_split_one_keeps_input[OF piece[unfolded ty_parts_def]] by simp
  obtain h where h: "binder_valid tab h" "binder_pattern h = p"
    "printed_token_names_known tab (binder_tokens h)"
    using read_source_signature_pattern[OF parse[unfolded ts] source] by blast
  show ?thesis using h unfolding None
    by (intro exI[of _ "(h,None)"]; simp add: closure_param_valid_def let_form_valid_def
        closure_param_ast_def closure_param_tokens_def annotation_tokens_def)
next
  case (Some ty)
  have parse: "read_param k tab ts = Some (p,ty)"
    using read[unfolded Some read_closure_param_def]
    by (cases "ty_parts (ty_sym '':'') ts"; auto simp: map_option_eq_Some apsnd_def split: list.splits prod.splits)
  obtain x where x: "parameter_valid tab x" "parameter_ast x = (p,ty)"
    "printed_token_names_known tab (parameter_tokens x)"
    using read_source_parameter_form[OF parse source] by blast
  obtain h a where pair: "x = (h,a)" by (cases x)
  show ?thesis using x unfolding Some pair
    by (intro exI[of _ "(h,Some a)"]; simp add: closure_param_valid_def let_form_valid_def
        closure_param_ast_def closure_param_tokens_def annotation_tokens_def
        parameter_valid_def parameter_ast_def parameter_tokens_def)
qed

private lemma source_closure_body_parts:
  assumes read: "read_closure_body parse ret more = Some (b,rest)"
    and source: "list_all (source_token_valid tab) more"
  obtains input after where "parse input = Some (b,after)"
    "list_all (source_token_valid tab) input" "ret \<noteq> None \<longrightarrow> (\<exists>ts. input = [Group Curly ts])"
    "ret = None \<longrightarrow> after = rest" "ret \<noteq> None \<longrightarrow> list_all (source_token_valid tab) rest"
proof (cases ret)
  case None
  then show thesis using read source by (intro that[of more rest]; simp add: read_closure_body_def)
next
  case (Some t)
  obtain ts where more: "more = Group Curly ts # rest" and parse: "whole parse [Group Curly ts] = Some b"
    using read Some by (cases more; auto simp: read_closure_body_def map_option_eq_Some
      split: lexeme.splits delim.splits)
  show thesis by (rule that[of "[Group Curly ts]" "[]"]; use source parse Some in \<open>simp add: more source_read_whole\<close>)
qed

private lemma read_source_parameter_closure_body:
  assumes read: "read_closure k tab parse moved ts = Some (expr_node (EClosure moved params ret b),rest)"
    and source: "list_all (source_token_valid tab) ts"
  obtains hs t inner after where "list_all (\<lambda>h. closure_param_valid tab h \<and> printed_token_names_known tab (closure_param_tokens h)) hs"
    "closure_parameters_ast hs = params" "all_opt (compound_type_valid tab) t" "map_option compound_type_ast t = ret"
    "parse inner = Some (b,after)" "list_all (source_token_valid tab) inner"
    "ret \<noteq> None \<longrightarrow> (\<exists>ts. inner = [Group Curly ts])"
    "ret = None \<longrightarrow> after = rest" "ret \<noteq> None \<longrightarrow> list_all (source_token_valid tab) rest"
proof -
  let ?opening = "if ty_starts (ty_sym ''||'') ts then Some ([], tl ts)
       else if ty_starts (ty_sym ''|'') ts then
         (case split_plain (ty_sym ''|'') (tl ts) of
           (p, _ # rest) \<Rightarrow> Some (p, rest) | _ \<Rightarrow> None)
       else None"
  have opening_exists: "\<exists>raw inner. ?opening = Some (raw,inner)"
  proof (cases "?opening")
    case None
    then show ?thesis using read unfolding read_closure_def by (simp only: Option.bind.simps option.distinct)
  next
    case (Some pair)
    then show ?thesis by (cases pair; simp)
  qed
  then obtain raw inner where open_read: "?opening = Some (raw,inner)" by blast
  have source: "list_all (source_token_valid tab) raw \<and> list_all (source_token_valid tab) inner"
  proof (cases "ty_starts (ty_sym ''||'') ts")
    case True
    then have "raw = []" "inner = tl ts" using open_read by simp_all
    with source show "list_all (source_token_valid tab) raw \<and> list_all (source_token_valid tab) inner"
      by (cases ts; simp_all)
  next
    case False
    have bar: "ty_starts (ty_sym ''|'') ts" using open_read False by (auto split: if_splits)
    obtain ps stop where split: "split_plain (ty_sym ''|'') (tl ts) = (ps,stop)"
      by (cases "split_plain (ty_sym ''|'') (tl ts)"; simp)
    obtain delimiter where parts: "ps = raw" "stop = delimiter # inner"
      using open_read False bar split by (cases stop; simp_all)
    have src: "list_all (source_token_valid tab) (tl ts)" using source by (cases ts; simp)
    have both: "list_all (source_token_valid tab) ps" "list_all (source_token_valid tab) stop"
      using split_plain_source_tokens[OF split src] by simp_all
    from both show "list_all (source_token_valid tab) raw \<and> list_all (source_token_valid tab) inner"
      unfolding parts by simp_all
  qed
  obtain more where parameters: "ty_map_options (read_closure_param k tab) (ty_csv raw) = Some params"
    and annotation: "closure_return_parse k tab inner = Some (ret,more)" and parsed: "read_closure_body parse ret more = Some (b,rest)"
    using read unfolding read_closure_def open_read
    by (auto simp: Option.bind_eq_Some_conv expr_node_def split: prod.splits)
  have annotated: "\<exists>t. all_opt (compound_type_valid tab) t \<and> map_option compound_type_ast t = ret \<and>
         list_all (source_token_valid tab) more"
  proof (cases "ty_starts (ty_sym ''->'') inner")
    case False
    then show ?thesis using annotation source by (intro exI[of _ None]; simp add: all_opt_def)
  next
    case True
    obtain r where r: "ret = Some r" "read_type k tab (tl inner) = Some (r,more)"
      using annotation True by (auto simp: map_option_eq_Some apfst_def split: prod.splits)
    have input: "list_all (source_token_valid tab) (tl inner)" using source by (cases inner; simp)
    obtain f where f: "compound_type_valid tab f" "compound_type_ast f = r" "list_all (source_token_valid tab) more"
      using read_source_compound_type[OF r(2) input] by blast
    show ?thesis using f r(1) by (intro exI[of _ "Some f"]; simp add: all_opt_def)
  qed
  have input: "list_all (list_all (source_token_valid tab)) (ty_csv raw)"
    using source by (auto intro: ty_csv_keeps_tokens)
  have render: "\<exists>hs. list_all (\<lambda>h. closure_param_valid tab h \<and> printed_token_names_known tab (closure_param_tokens h)) hs \<and>
      map closure_param_ast hs = params"
  proof (rule reader_list_images[OF parameters input])
    fix ts x
    assume source: "list_all (source_token_valid tab) ts"
      and read: "read_closure_param k tab ts = Some x"
    obtain p t where x: "x = (p,t)" by (cases x)
    show "\<exists>h. (closure_param_valid tab h \<and> printed_token_names_known tab (closure_param_tokens h)) \<and>
        closure_param_ast h = x"
      unfolding x by (rule read_source_closure_parameter[OF read[unfolded x] source])
  qed
  then obtain hs where hs: "list_all (\<lambda>h. closure_param_valid tab h \<and> printed_token_names_known tab (closure_param_tokens h)) hs"
    "closure_parameters_ast hs = params" unfolding closure_parameters_ast_def by blast
  obtain t where t: "all_opt (compound_type_valid tab) t" "map_option compound_type_ast t = ret"
    and more: "list_all (source_token_valid tab) more" using annotated by blast
  obtain input after where body: "parse input = Some (b,after)" "list_all (source_token_valid tab) input"
    "ret \<noteq> None \<longrightarrow> (\<exists>ts. input = [Group Curly ts])"
    "ret = None \<longrightarrow> after = rest" "ret \<noteq> None \<longrightarrow> list_all (source_token_valid tab) rest"
    by (rule source_closure_body_parts[OF parsed more])
  show thesis by (rule that[OF hs t body])
qed


lemma read_parameter_closure_prefix:
  assumes read: "read_prefix (Suc n) tab records ts = Some (expr_node (EClosure moved params ret body),rest)"
    and source: "list_all (source_token_valid tab) ts"
  shows "(\<exists>inside after. ts = Group Round inside # rest \<and>
     read_expr n tab True 0 inside = Some (expr_node (EClosure moved params ret body),after) \<and>
     list_all (source_token_valid tab) inside) \<or>
    (\<exists>hs t input suffix. all_opt (compound_type_valid tab) t \<and> map_option compound_type_ast t = ret \<and> list_all (\<lambda>h. closure_param_valid tab h \<and> printed_token_names_known tab (closure_param_tokens h)) hs \<and>
      closure_parameters_ast hs = params \<and> read_expr n tab True 0 input = Some (body,suffix) \<and>
      list_all (source_token_valid tab) input \<and> printed_token_names_known tab (parameter_closure_prefix moved) \<and>
      (ret \<noteq> None \<longrightarrow> (\<exists>ts. input = [Group Curly ts])) \<and>
      (ret = None \<longrightarrow> suffix = rest) \<and> (ret \<noteq> None \<longrightarrow> list_all (source_token_valid tab) rest))"
proof -
  let ?e = "expr_node (EClosure moved params ret body)"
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
    let ?read = "read_expr n tab True 0"
    have tail: "list_all (source_token_valid tab) tail" using source unfolding ts by simp
    from read_atom_closure_origin[OF read[unfolded ts Atom] no_lit[unfolded Atom]] show ?thesis
    proof
      assume origin: "k = NameTok \<and> word = ''move'' \<and> moved \<and>
         read_closure (ty_fuel (Atom k word # tail)) tab ?read True tail = Some (?e,rest)"
      have moved: "moved" using origin by simp
      have parsed: "read_closure (ty_fuel (Atom k word # tail)) tab ?read moved tail = Some (?e,rest)"
        using origin moved by auto
      obtain h t input suffix where h: "list_all (\<lambda>k. closure_param_valid tab k \<and> printed_token_names_known tab (closure_param_tokens k)) h"
        "closure_parameters_ast h = params" "all_opt (compound_type_valid tab) t" "map_option compound_type_ast t = ret"
         "?read input = Some (body,suffix)" "list_all (source_token_valid tab) input"
        "ret \<noteq> None \<longrightarrow> (\<exists>ts. input = [Group Curly ts])"
        "ret = None \<longrightarrow> suffix = rest" "ret \<noteq> None \<longrightarrow> list_all (source_token_valid tab) rest"
        by (rule read_source_parameter_closure_body[OF parsed tail])
      have key: "source_token_valid tab (Atom NameTok ''move'')"
        using source origin unfolding ts Atom by auto
      have known: "printed_token_names_known tab (parameter_closure_prefix moved)"
        using key moved by (simp add: source_token_valid_def parameter_closure_prefix_def
           printed_token_names_known_def token_name_def)
      show ?thesis
        by (intro disjI2 exI[of _ h] exI[of _ t] exI[of _ input] exI[of _ suffix] conjI h known)
    next
      assume origin: "k = PunctTok \<and> (word = ''|'' \<or> word = ''||'') \<and> \<not> moved \<and>
         read_closure (ty_fuel (Atom k word # tail)) tab ?read False (Atom k word # tail) = Some (?e,rest)"
      have moved: "\<not> moved" using origin by simp
      have parsed: "read_closure (ty_fuel ts) tab ?read moved ts = Some (?e,rest)"
        using origin unfolding ts Atom by auto
      obtain h t input suffix where h: "list_all (\<lambda>k. closure_param_valid tab k \<and> printed_token_names_known tab (closure_param_tokens k)) h"
        "closure_parameters_ast h = params" "all_opt (compound_type_valid tab) t" "map_option compound_type_ast t = ret"
         "?read input = Some (body,suffix)" "list_all (source_token_valid tab) input"
        "ret \<noteq> None \<longrightarrow> (\<exists>ts. input = [Group Curly ts])"
        "ret = None \<longrightarrow> suffix = rest" "ret \<noteq> None \<longrightarrow> list_all (source_token_valid tab) rest"
        by (rule read_source_parameter_closure_body[OF parsed source])
      have known: "printed_token_names_known tab (parameter_closure_prefix moved)"
        using moved by (simp add: parameter_closure_prefix_def printed_token_names_known_def)
      show ?thesis
        by (intro disjI2 exI[of _ h] exI[of _ t] exI[of _ input] exI[of _ suffix] conjI h known)
    qed
  qed
qed

text \<open>Keep the depth of the body parser. A caller proving a whole block can
  use its induction hypothesis on a block inside the closure, including
  when the closure itself was parenthesized.\<close>
lemma read_source_closure_parts:
  assumes read: "read_expr fuel tab records prec ts = Some (e,rest)"
    and source: "list_all (source_token_valid tab) ts"
    and e: "e = expr_node (EClosure moved params ret body)"
  shows "\<exists>hs t n input after. n < fuel \<and>
    all_opt (compound_type_valid tab) t \<and> map_option compound_type_ast t = ret \<and>
    list_all (\<lambda>h. closure_param_valid tab h \<and> printed_token_names_known tab (closure_param_tokens h)) hs \<and>
    closure_parameters_ast hs = params \<and> printed_token_names_known tab (parameter_closure_prefix moved) \<and>
    read_expr n tab True 0 input = Some (body,after) \<and> list_all (source_token_valid tab) input"
proof -
  show ?thesis using read source
  proof (induction fuel arbitrary: records prec ts rest rule: less_induct)
    case (less fuel)
    obtain k where fuel: "fuel = Suc k" using less.prems(1) by (cases fuel; auto)
    obtain lhs tail where prefix: "read_prefix k tab records ts = Some (lhs,tail)"
      and suffix: "read_suffix k tab records prec lhs tail = Some (e,rest)"
      using less.prems(1) unfolding fuel by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
    from suffix_cannot_make_closure[OF suffix[unfolded e]] have head: "lhs = e" and tail: "tail = rest"
      unfolding e by simp_all
    have prefix: "read_prefix k tab records ts = Some (e,rest)" using prefix unfolding head tail .
    obtain n where k: "k = Suc n" using prefix by (cases k; auto)
    have n: "n < fuel" by (simp add: fuel k)
    from read_parameter_closure_prefix[OF prefix[unfolded k e] less.prems(2)] show ?case
    proof
      assume "\<exists>inside after. ts = Group Round inside # rest \<and>
         read_expr n tab True 0 inside = Some (expr_node (EClosure moved params ret body),after) \<and>
         list_all (source_token_valid tab) inside"
      then obtain inside after where ts: "ts = Group Round inside # rest" and input:
        "read_expr n tab True 0 inside = Some (e,after)" "list_all (source_token_valid tab) inside"
        unfolding e by blast
      show ?thesis using less.IH[OF n input] n by (blast intro: less_trans)
    next
      assume "\<exists>hs t input suffix. all_opt (compound_type_valid tab) t \<and> map_option compound_type_ast t = ret \<and> list_all (\<lambda>h. closure_param_valid tab h \<and> printed_token_names_known tab (closure_param_tokens h)) hs \<and>
        closure_parameters_ast hs = params \<and> read_expr n tab True 0 input = Some (body,suffix) \<and>
        list_all (source_token_valid tab) input \<and> printed_token_names_known tab (parameter_closure_prefix moved) \<and>
        (ret \<noteq> None \<longrightarrow> (\<exists>ts. input = [Group Curly ts])) \<and>
        (ret = None \<longrightarrow> suffix = rest) \<and> (ret \<noteq> None \<longrightarrow> list_all (source_token_valid tab) rest)"
      then obtain hs t input suffix where hs: "all_opt (compound_type_valid tab) t" "map_option compound_type_ast t = ret"
         "list_all (\<lambda>h. closure_param_valid tab h \<and> printed_token_names_known tab (closure_param_tokens h)) hs"
        "closure_parameters_ast hs = params" and body: "read_expr n tab True 0 input = Some (body,suffix)"
        "list_all (source_token_valid tab) input" and known: "printed_token_names_known tab (parameter_closure_prefix moved)"
        by blast
      show ?thesis using n hs known body
        by (intro exI[of _ hs] exI[of _ t] exI[of _ n] exI[of _ input] exI[of _ suffix]; simp)
    qed
  qed
qed


end

end
