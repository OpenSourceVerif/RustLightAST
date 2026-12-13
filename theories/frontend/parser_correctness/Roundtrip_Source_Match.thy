theory Roundtrip_Source_Match
  imports Roundtrip_Match Roundtrip_Or_Patterns Roundtrip_Source_Infix
begin

context begin

lemma read_first_match_branch:
  assumes read: "read_arms (Suc n) tab tokens = Some (Arm p guard e # arms)"
    and source: "list_all (source_token_valid tab) tokens"
  obtains left condition rhs tail more where
    "read_pattern (ty_fuel tokens) tab left = Some p"
    "(case condition of None \<Rightarrow> Some None
       | Some g \<Rightarrow> map_option Some (whole (read_expr n tab True 0) g)) = Some guard"
    "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) rhs = Some (e,tail)"
    "read_arms n tab more = Some arms"
    "more = (if tail = [] then [] else if ty_starts (ty_sym '','') tail then tl tail else tail)"
    "list_all (source_token_valid tab) left" "all_opt (list_all (source_token_valid tab)) condition"
    "list_all (source_token_valid tab) rhs"
    "condition \<noteq> None \<longrightarrow> printed_token_names_known tab [token_name ''if'']"
proof -
  obtain header arrow where parts: "split_plain (ty_sym ''=>'') tokens = (header,arrow)" by (cases "split_plain (ty_sym ''=>'') tokens")
  obtain lhs g where head: "split_plain (token_name ''if'') header = (lhs,g)" by (cases "split_plain (token_name ''if'') header")
  let ?pat = "if ty_starts (ty_sym ''|'') lhs then tl lhs else lhs"
  let ?cond = "if g = [] then Some None else map_option Some (whole (read_expr n tab True 0) (tl g))"
  let ?body = "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)"
  let ?follow = "\<lambda>tail. if tail = [] then Some [] else if ty_starts (ty_sym '','') tail then Some (tl tail)
         else if block_expression e then Some tail else None"
  have nonempty: "tokens \<noteq> []" using read by (cases tokens; simp)
  have step: "(after_token (ty_sym ''=>'') arrow \<bind> (\<lambda>rhs.
        read_pattern (ty_fuel tokens) tab ?pat \<bind> (\<lambda>p.
          ?cond \<bind> (\<lambda>guard. ?body rhs \<bind> (\<lambda>(expr,tail).
            (if tail = [] then Some [] else if ty_starts (ty_sym '','') tail then Some (tl tail)
             else if block_expression expr then Some tail else None) \<bind> (\<lambda>more.
             map_option ((#) (Arm p guard expr)) (read_arms n tab more))))))) =
       Some (Arm p guard e # arms)"
    using read by (subst (asm) read_arms.simps(2); simp only: nonempty if_False Let_def parts head prod.case)
  obtain rhs tail more where arrow: "after_token (ty_sym ''=>'') arrow = Some rhs"
    and pattern: "read_pattern (ty_fuel tokens) tab ?pat = Some p" and guard: "?cond = Some guard"
    and body: "?body rhs = Some (e,tail)" and more: "?follow tail = Some more"
    and rest: "read_arms n tab more = Some arms"
    using step by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: prod.splits)
  have exact: "ty_same_atom (ty_sym ''=>'') t \<Longrightarrow> t = ty_sym ''=>''" for t
    by (cases t; simp add: ty_sym_def)
  have arrow_shape: "arrow = ty_sym ''=>'' # rhs"
    using arrow by (cases arrow; auto simp: after_token_def split: if_splits dest: exact)
  have token_shape: "tokens = (lhs @ g) @ ty_sym ''=>'' # rhs"
    by (rule split_plain_reassembles[OF parts, unfolded split_plain_reassembles[OF head] arrow_shape])
  have src: "list_all (source_token_valid tab) lhs" "list_all (source_token_valid tab) g"
    "list_all (source_token_valid tab) rhs" using source unfolding token_shape by (simp_all add: list_all_append)
  have pat_src: "list_all (source_token_valid tab) ?pat" using src(1) by (cases lhs; simp)
  let ?g = "if g = [] then None else Some (tl g)"
  have option: "all_opt (list_all (source_token_valid tab)) ?g"
    using src(2) by (cases g; simp add: all_opt_def)
  have printed_guard: "(case ?g of None \<Rightarrow> Some None
       | Some g \<Rightarrow> map_option Some (whole (read_expr n tab True 0) g)) = Some guard"
    using guard by (simp split: if_splits)
  have kw: "printed_token_names_known tab [token_name ''if'']" if "?g \<noteq> None"
  proof -
    have marker: "g = [] \<or> (\<exists>tail. g = token_name ''if'' # tail)"
      unfolding token_name_def by (rule split_plain_keeps_marker[OF head[unfolded token_name_def]])
    have has_guard: "g \<noteq> []" using that by auto
    obtain ts where g: "g = token_name ''if'' # ts" using marker has_guard by blast
    have in_list: "g = [token_name ''if''] @ ts" unfolding g by simp
    show ?thesis by (rule source_prefix_names_known[OF src(2) in_list])
  qed
  have after: "more = (if tail = [] then [] else if ty_starts (ty_sym '','') tail then tl tail else tail)"
    using more by (auto split: if_splits)
  have guard_keyword: "?g \<noteq> None \<longrightarrow> printed_token_names_known tab [token_name ''if'']"
    using kw by blast
  show thesis by (rule that[OF pattern printed_guard body rest after pat_src option src(3) guard_keyword])
qed

lemma source_written_block_prefix:
  assumes read: "read_prefix fuel tab records tokens = Some (e,rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and block: "block_expression e"
  shows "\<exists>n records' ts rem. n \<le> fuel \<and> starts_block_expression ts \<and>
     read_prefix n tab records' ts = Some (e,rem) \<and> list_all (source_token_valid tab) ts \<and>
     (rem = rest \<or> list_all (source_token_valid tab) rest)"
  using read source
proof (induction fuel arbitrary: records tokens rest rule: less_induct)
  case (less fuel)
  obtain n where fuel: "fuel = Suc n" using less.prems(1) by (cases fuel; auto)
  note parsed = less.prems(1)[unfolded fuel]
  from read_prefix_block_origin[OF parsed block] show ?case
  proof
    assume bare: "starts_block_expression tokens"
    show ?thesis using bare less.prems by blast
  next
    assume "\<exists>inner after. tokens = Group Round inner # rest \<and> read_expr n tab True 0 inner = Some (e,after)"
    then obtain inner after where ts: "tokens = Group Round inner # rest"
      and expression: "read_expr n tab True 0 inner = Some (e,after)" by blast
    obtain p where n: "n = Suc p" using expression by (cases n; auto)
    obtain lhs tail where prefix: "read_prefix p tab True inner = Some (lhs,tail)"
      and suffix: "read_suffix p tab True 0 lhs tail = Some (e,after)"
      using expression unfolding n by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
    have read: "read_prefix p tab True inner = Some (e,after)"
      using prefix read_suffix_block_origin[OF suffix block] by simp
    have smaller: "p < fuel" unfolding fuel n by simp
    have head: "source_token_valid tab (Group Round inner)" and rest: "list_all (source_token_valid tab) rest"
      using less.prems(2) unfolding ts by simp_all
    have inner: "list_all (source_token_valid tab) inner"
      using head by (simp add: source_token_valid_def list_all_iff)
    obtain k rec ts rem where k: "k \<le> p" "starts_block_expression ts"
      "read_prefix k tab rec ts = Some (e,rem)" "list_all (source_token_valid tab) ts"
      using less.IH[OF smaller read inner] by blast
    show ?thesis using k order.trans[OF k(1) less_imp_le[OF smaller]] rest by blast
  qed
qed

private lemma if_cannot_make_match:
  assumes "read_if_condition fuel tab c clause tokens = Some (branch,after)"
  shows "branch yes alt \<noteq> EMatch e arms"
  using assms unfolding read_if_condition_def
  by (auto simp: Let_def apfst_def map_option_eq_Some split: if_splits option.splits prod.splits)

lemma written_match_tokens:
  assumes parse: "read_prefix (Suc n) tab records tokens = Some (expr_node (EMatch e arms),rest)"
    and start: "starts_block_expression tokens"
  obtains tail where "tokens = token_name ''match'' # tail"
proof -
  obtain t ts where tokens: "tokens = t # ts" using start by (cases tokens; auto)
  have shape: "(\<exists>s. t = Atom NameTok s \<and> s \<in> set [''if'', ''match'', ''loop'', ''while'']) \<or>
      (\<exists>body. t = Group Curly body)"
  proof (cases t)
    case (Group d args)
    then show ?thesis using start unfolding tokens by (cases d; simp)
  next
    case (Atom k word)
    then show ?thesis using start unfolding tokens by (cases k; simp)
  qed
  from shape show thesis
  proof (elim disjE exE conjE)
    fix s
    assume t: "t = Atom NameTok s" and word: "s \<in> set [''if'', ''match'', ''loop'', ''while'']"
    have tokens': "tokens = Atom NameTok s # ts" unfolding tokens t ..
    show thesis
    proof (cases "s = ''match''")
      case True
      show thesis by (rule that[of ts]; simp only: tokens' True token_name_def)
    next
      case False
      have cases: "s = ''if'' \<or> s = ''while'' \<or> s = ''loop''" using word False by auto
      have no_if: "read_if_condition (ty_fuel tokens) tab (read_expr n tab False 0)
          (read_expr n tab False 4) ts = Some (branch,after) \<Longrightarrow>
            branch yes alt \<noteq> EMatch e arms" for branch after yes alt
        by (rule if_cannot_make_match)
      from cases parse show thesis unfolding tokens'
        apply (subst (asm) read_prefix.simps(2))
        using no_if[unfolded tokens']
        by (auto simp: Let_def read_lit_def Option.bind_eq_Some_conv expr_node_def
          split: prod.splits if_splits del: read_prefix.simps)
    qed
  next
    fix body
    assume t: "t = Group Curly body"
    from parse show thesis unfolding tokens t
      by (subst (asm) read_prefix.simps(2); auto simp: Let_def read_lit_def map_option_eq_Some expr_node_def del: read_prefix.simps)
  qed
qed

lemma match_read_parts:
  assumes "read_prefix (Suc n) tab records (token_name ''match'' # ts) = Some (expr_node (EMatch e arms),rest)"
  obtains block where "read_expr n tab False 0 ts = Some (e,Group Curly block # rest)"
    "read_arms n tab block = Some arms"
proof -
  obtain tail block where "read_expr n tab False 0 ts = Some (e,tail)" "take_block tail = Some (block,rest)"
    "read_arms n tab block = Some arms"
    using assms by (subst (asm) read_prefix.simps(2); auto simp: expr_node_def token_name_def Let_def
        read_lit_def Option.bind_eq_Some_conv split: prod.splits del: read_expr.simps read_arms.simps)
  then show thesis by (intro that; cases tail;
      auto simp: take_block_def split: lexeme.splits delim.splits)
qed

lemma source_match_expression_parts:
  assumes read: "read_prefix fuel tab records tokens = Some (expr_node (EMatch e arms),rest)"
    and source: "list_all (source_token_valid tab) tokens" and ordinary: "source_value_argument e"
  obtains n ts subject where "n < fuel" "read_arms n tab ts = Some arms"
    "list_all (source_token_valid tab) ts" "source_argument_form tab subject e"
    "printed_token_names_known tab [token_name ''match'']" "list_all (source_token_valid tab) rest"
proof -
  let ?ast = "expr_node (EMatch e arms)"
  have block: "block_expression ?ast" by (simp add: expr_node_def)
  obtain m records' input rem where m: "m \<le> fuel" and start: "starts_block_expression input"
    and parsed: "read_prefix m tab records' input = Some (?ast,rem)"
    and input_source: "list_all (source_token_valid tab) input"
    and remainder: "rem = rest \<or> list_all (source_token_valid tab) rest"
    using source_written_block_prefix[OF read source block] by blast
  obtain n where suc: "m = Suc n" using parsed by (cases m; auto)
  have small: "n < fuel" using m suc by arith
  obtain more where input: "input = token_name ''match'' # more"
    by (rule written_match_tokens[OF parsed[unfolded suc] start])
  obtain ts where subject: "read_expr n tab False 0 more = Some (e,Group Curly ts # rem)"
    and arms: "read_arms n tab ts = Some arms"
    by (rule match_read_parts[OF parsed[unfolded suc input]])
  have src: "list_all (source_token_valid tab) more" using input_source unfolding input by simp
  obtain subject where subject: "source_argument_form tab subject e"
    and remaining: "list_all (source_token_valid tab) (Group Curly ts # rem)"
    using read_source_value_argument[OF subject ordinary src] by blast
  have ts: "list_all (source_token_valid tab) ts" using remaining by (simp add: source_valid_curly)
  have rest: "list_all (source_token_valid tab) rest" using remaining remainder by auto
  have first: "input = [token_name ''match''] @ more" unfolding input by simp
  have word: "printed_token_names_known tab [token_name ''match'']"
    by (rule source_prefix_names_known[OF input_source first])
  show thesis by (rule that[OF small arms ts subject word rest])
qed

lemma source_value_argument_nonblock:
  assumes "source_value_argument e"
  shows "\<not> block_expression e"
  using assms unfolding source_value_argument_def source_generic_path_value_def
  by (cases e; auto simp: expr_node_def split: ekind.splits option.splits)

lemma read_source_match_argument:
  assumes read: "read_expr n tab records q ts = Some (e,rest)"
    and shape: "source_value_argument e" and source: "list_all (source_token_valid tab) ts"
  obtains a where "match_guard_valid tab a" "argument_ast a = e"
      "\<not> starts_block_expression (argument_tokens a)"
      "printed_token_names_known tab (argument_tokens a)" "list_all (source_token_valid tab) rest"
  using shape unfolding source_value_argument_def
proof
  assume covered: "in_infix_scope e"
  have witness: "infix_witness tab e" and rest: "list_all (source_token_valid tab) rest"
    using read_infix_witness[OF read covered source] by simp_all
  obtain a where form: "source_argument_form tab a e" "ty_sym ''=>'' \<notin> set (argument_tokens a)"
      "\<not> starts_block_expression (argument_tokens a)"
    by (rule infix_witness_argument[OF witness])
  show thesis using form rest by (intro that[of a]; simp add: source_argument_form_def match_guard_valid_def)
next
  assume generic: "source_generic_path_value e"
  obtain p fs m where p: "plain_path_valid tab p" and fs: "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
    and m: "generic_path_member_valid tab m" and ast: "generic_path_value_ast tab p fs m = e"
    and rest: "list_all (source_token_valid tab) rest"
    using read_source_generic_path_value[OF read generic source] by blast
  let ?f = "generic_path_argument tab p fs m"
  have valid: "printed_argument_valid tab ?f" by (rule valid_generic_path_argument[OF p fs m])
  have relative: "ty_sym ''=>'' \<notin> set (written_path_tokens ns)" for ns
    by (induction ns; auto simp: ty_sym_def)
  have path: "ty_sym ''=>'' \<notin> set (plain_type_tokens p)"
    using relative by (cases p; auto simp: ty_sym_def)
  have generic: "ty_sym ''=>'' \<notin> set (complete_type_prefix_tokens (path_type_arguments fs))"
    by (rule turbofish_path_tree_no_marker[OF fs(2)]; simp)
  have no_arrow: "ty_sym ''=>'' \<notin> set (generic_path_value_tokens p fs m)" using path generic
    by (cases m; auto simp: generic_path_value_tokens_def generic_path_member_tokens_def ty_sym_def split: prod.splits)
  have plain: "\<not> starts_block_expression (generic_path_value_tokens p fs m)"
  proof (cases p)
    case (PlainRelative ns)
    obtain s i tail where ns: "ns = (s,i) # tail" using p unfolding PlainRelative by (cases ns; auto)
    have s: "ty_ident s" using p unfolding PlainRelative ns by (simp add: written_path_names_def)
    show ?thesis using s unfolding generic_path_value_tokens_def PlainRelative ns
      by (simp add: ty_ident_def ty_sym_def)
  next
    case PlainAbsolute
    then show ?thesis by (simp add: generic_path_value_tokens_def ty_sym_def)
  qed
  show thesis using valid ast no_arrow plain generic_path_value_names[OF p fs(1) m] rest
    by (intro that[of ?f]; simp add: generic_path_argument_def match_guard_valid_def)
qed

private lemma source_optional_match_guard:
  assumes src: "all_opt (list_all (source_token_valid tab)) tokens"
    and scope: "all_opt source_value_argument guard"
    and read: "(case tokens of None \<Rightarrow> Some None
       | Some ts \<Rightarrow> map_option Some (whole (read_expr n tab True 0) ts)) = Some guard"
  shows "\<exists>g. all_opt (match_guard_valid tab) g \<and>
    all_opt (\<lambda>f. printed_token_names_known tab (argument_tokens f)) g \<and> map_option argument_ast g = guard \<and>
    (g = None \<longleftrightarrow> tokens = None)"
proof (cases tokens)
  case None
  have "guard = None" using read unfolding None by simp
  then show ?thesis unfolding None by (intro exI[of _ None]; simp add: all_opt_def)
next
  case (Some ts)
  obtain e where g: "guard = Some e" and read: "read_expr n tab True 0 ts = Some (e,[])"
    using read unfolding Some whole_def by (auto simp: Option.bind_eq_Some_conv map_option_eq_Some split: option.splits prod.splits list.splits)
  have e: "source_value_argument e" using scope unfolding g by (simp add: all_opt_def)
  have tokens: "list_all (source_token_valid tab) ts" using src unfolding Some by (simp add: all_opt_def)
  obtain f where "match_guard_valid tab f" "argument_ast f = e" "printed_token_names_known tab (argument_tokens f)"
    by (rule read_source_match_argument[OF read e tokens])
  then show ?thesis unfolding Some g by (intro exI[of _ "Some f"]; simp add: all_opt_def)
qed

lemma read_source_match_value:
  assumes expr: "read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0) ts = Some (r,after)"
    and supported: "source_value_argument r"
    and source: "list_all (source_token_valid tab) ts"
  shows "\<exists>f. match_rendered_result_valid tab f \<and> match_result_ast f = r \<and>
         printed_token_names_known tab (match_result_tokens f) \<and> list_all (source_token_valid tab) after"
proof -
  have read: "read_expr (Suc k) tab True 0 ts = Some (r,after)"
    by (rule nonblock_statement_reads_as_expression[OF expr source_value_argument_nonblock[OF supported]])
  obtain a where valid: "match_guard_valid tab a" and ast: "argument_ast a = r"
    and nonblock: "\<not> starts_block_expression (argument_tokens a)"
    and names: "printed_token_names_known tab (argument_tokens a)"
    and tail: "list_all (source_token_valid tab) after"
    by (rule read_source_match_argument[OF read supported source])
  have arg: "printed_argument_valid tab a" using valid unfolding match_guard_valid_def by blast
  show ?thesis using match_argument_result_valid[OF arg nonblock] ast names tail
    by (intro exI[of _ "match_argument_result a"]; simp add: match_argument_result_def)
qed

definition source_rendered_match_branch where
  "source_rendered_match_branch tab a f =
     (rendered_branch_valid tab f \<and> rendered_branch_ast f = a \<and>
       printed_token_names_known tab (rendered_branch_tokens f))"

lemma source_match_arm_list:
  assumes read: "read_arms n tab tokens = Some arms"
    and source: "list_all (source_token_valid tab) tokens"
    and arm_scope: "list_all (\<lambda>a. case a of Arm p g e \<Rightarrow> all_opt source_value_argument g \<and> allowed e) arms"
    and body: "\<And>k ts e tail. k < limit \<Longrightarrow> allowed e \<Longrightarrow>
        read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0) ts = Some (e,tail) \<Longrightarrow>
        list_all (source_token_valid tab) ts \<Longrightarrow>
        \<exists>f. match_rendered_result_valid tab f \<and> match_result_ast f = e \<and>
            printed_token_names_known tab (match_result_tokens f) \<and> list_all (source_token_valid tab) tail"
    and limit: "n \<le> limit"
  shows "\<exists>fs. list_all (case_prod (source_rendered_match_branch tab)) (zip arms fs) \<and>
      length arms = length fs"
  using read source arm_scope limit
proof (induction n arbitrary: tokens arms)
  case 0
  then have "arms = []" by (cases tokens; simp_all)
  then show ?case by (intro exI[of _ "[]"]; simp)
next
  case (Suc n)
  show ?case
  proof (cases arms)
    case Nil
    then show ?thesis by (intro exI[of _ "[]"]; simp)
  next
    case (Cons a rest)
    obtain p g e where a: "a = Arm p g e" by (cases a)
    obtain left condition rhs tail more where pattern: "read_pattern (ty_fuel tokens) tab left = Some p"
      and guard: "(case condition of None \<Rightarrow> Some None
       | Some ts \<Rightarrow> map_option Some (whole (read_expr n tab True 0) ts)) = Some g"
      and expr: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) rhs = Some (e,tail)"
      and rest: "read_arms n tab more = Some rest"
      and more: "more = (if tail = [] then [] else if ty_starts (ty_sym '','') tail then tl tail else tail)"
      and src: "list_all (source_token_valid tab) left" "all_opt (list_all (source_token_valid tab)) condition"
        "list_all (source_token_valid tab) rhs"
      and word: "condition \<noteq> None \<longrightarrow> printed_token_names_known tab [token_name ''if'']"
      by (rule read_first_match_branch[OF Suc.prems(1)[unfolded Cons a] Suc.prems(2)])
    have allowed: "all_opt source_value_argument g" "allowed e"
      using Suc.prems(3) unfolding Cons a by simp_all
    obtain pf where pf: "match_rendered_pattern_valid tab pf" "match_pattern_ast pf = p"
        "printed_token_names_known tab (match_pattern_tokens pf)"
      by (rule read_source_match_pattern[OF pattern src(1)])
    obtain gf where gf: "all_opt (match_guard_valid tab) gf"
        "all_opt (\<lambda>f. printed_token_names_known tab (argument_tokens f)) gf" "map_option argument_ast gf = g"
        "gf = None \<longleftrightarrow> condition = None"
      using source_optional_match_guard[OF src(2) allowed(1) guard] by blast
    have small: "n < limit" using Suc.prems(4) by arith
    obtain ef where ef: "match_rendered_result_valid tab ef" "match_result_ast ef = e"
        "printed_token_names_known tab (match_result_tokens ef)" "list_all (source_token_valid tab) tail"
      using body[OF small allowed(2) expr src(3)] by blast
    let ?f = "canonical_match_branch pf gf ef"
    have valid: "rendered_branch_valid tab ?f"
      by (rule canonical_match_branch_valid[OF pf(1) gf(1) ef(1)])
    have ast: "rendered_branch_ast ?f = a"
      unfolding a canonical_match_branch_def rendered_branch_ast_def printed_match_branch_ast_def
      by (simp only: rendered_match_branch.select_convs match_branch_form.select_convs match_rendered_pattern.select_convs pf(2) gf(3) ef(2))
    have known_g: "printed_token_names_known tab (case_option [] (\<lambda>ts. token_name ''if'' # ts) (match_guard_tokens gf))"
      using gf(2,4) word by (cases gf; simp add: match_guard_tokens_def all_opt_def printed_token_names_known_def)
    have known: "printed_token_names_known tab (rendered_branch_tokens ?f)"
      using known_g pf(3) ef(3) by (simp add: rendered_branch_tokens_def printed_match_branch_tokens_def
         canonical_match_branch_def match_branch_tokens_def match_branch_head_tokens_def
         printed_token_names_known_def list_all_append ty_sym_def)
    have more_source: "list_all (source_token_valid tab) more"
      using ef(4) unfolding more by (cases tail; simp)
    have rest_scope: "list_all (\<lambda>a. case a of Arm p g e \<Rightarrow>
      all_opt source_value_argument g \<and> allowed e) rest"
      using Suc.prems(3) unfolding Cons by simp
    obtain fs where fs: "list_all (case_prod (source_rendered_match_branch tab)) (zip rest fs)" "length rest = length fs"
      using Suc.IH[OF rest more_source rest_scope less_imp_le[OF small]] by blast
    have one: "source_rendered_match_branch tab a ?f"
      unfolding source_rendered_match_branch_def using valid ast known by blast
    show ?thesis unfolding Cons using one fs
      by (intro exI[of _ "?f # fs"]; simp)
  qed
qed

lemma rendered_match_arms_names:
  assumes "list_all (printed_token_names_known tab \<circ> rendered_branch_tokens) fs"
  shows "printed_token_names_known tab (rendered_match_arms_tokens fs)"
  using assms
  unfolding rendered_match_arms_tokens_def
proof (induction fs)
  case Nil
  then show ?case by (simp add: printed_token_names_known_def)
next
  case (Cons f fs)
  then show ?case
    unfolding list.map printed_match_branch_list.simps match_branch_suffix_def
    by (auto simp: list_all_append rendered_branch_tokens_def printed_token_names_known_def ty_sym_def)
qed

lemma match_branch_certificates:
  assumes pairs: "list_all (case_prod (source_rendered_match_branch tab)) (zip arms fs)"
    and count: "length arms = length fs"
  shows "list_all (rendered_branch_valid tab) fs \<and> map rendered_branch_ast fs = arms \<and>
      list_all (printed_token_names_known tab \<circ> rendered_branch_tokens) fs"
  using pairs count
proof (induction fs arbitrary: arms)
  case Nil
  then show ?case by simp
next
  case (Cons f fs)
  then obtain a rest where arms: "arms = a # rest" by (cases arms; simp)
  have pair: "source_rendered_match_branch tab a f" and rest: "list_all (case_prod (source_rendered_match_branch tab)) (zip rest fs)"
    using Cons.prems(1) unfolding arms by simp_all
  have count: "length rest = length fs" using Cons.prems(2) unfolding arms by simp
  show ?case using Cons.IH[OF rest count] pair unfolding arms
    by (simp add: source_rendered_match_branch_def)
qed

lemma source_match_control_form:
  assumes read: "read_prefix fuel tab records tokens = Some (expr_node (EMatch e arms),rest)"
    and source: "list_all (source_token_valid tab) tokens" and ordinary: "source_value_argument e"
    and arms: "list_all (\<lambda>a. case a of Arm p g e \<Rightarrow> all_opt source_value_argument g \<and> allowed e) arms"
    and body: "\<And>k ts e tail. k < fuel \<Longrightarrow> allowed e \<Longrightarrow>
        read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0) ts = Some (e,tail) \<Longrightarrow>
        list_all (source_token_valid tab) ts \<Longrightarrow>
        \<exists>f. match_rendered_result_valid tab f \<and> match_result_ast f = e \<and>
            printed_token_names_known tab (match_result_tokens f) \<and> list_all (source_token_valid tab) tail"
  obtains f where "printed_control_valid tab f" "printed_control_ast f = expr_node (EMatch e arms)"
    "printed_token_names_known tab (printed_control_tokens f)"
    "ty_sym '';'' \<notin> set (printed_control_tokens f)"
    "\<not> ty_starts (ty_sym '';'') (printed_control_tokens f)" "list_all (source_token_valid tab) rest"
proof -
  obtain n ts subject where sub: "n < fuel" "read_arms n tab ts = Some arms"
    "list_all (source_token_valid tab) ts" "source_argument_form tab subject e"
    "printed_token_names_known tab [token_name ''match'']" "list_all (source_token_valid tab) rest"
    by (rule source_match_expression_parts[OF read source ordinary])
  have forms: "\<exists>fs. list_all (case_prod (source_rendered_match_branch tab)) (zip arms fs) \<and>
      length arms = length fs"
  proof (rule source_match_arm_list[OF sub(2,3) arms _ less_imp_le[OF sub(1)]])
    fix k ts e tail
    assume "k < fuel" "allowed e"
      "read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0) ts = Some (e,tail)"
      "list_all (source_token_valid tab) ts"
    then show "\<exists>f. match_rendered_result_valid tab f \<and> match_result_ast f = e \<and>
      printed_token_names_known tab (match_result_tokens f) \<and> list_all (source_token_valid tab) tail"
      by (rule body)
  qed
  then obtain fs where pairs: "list_all (case_prod (source_rendered_match_branch tab)) (zip arms fs)"
    and count: "length arms = length fs" by blast
  have fs: "list_all (rendered_branch_valid tab) fs" "map rendered_branch_ast fs = arms"
    "list_all (printed_token_names_known tab \<circ> rendered_branch_tokens) fs"
    using match_branch_certificates[OF pairs count] by blast+
  have subject: "condition_argument_valid tab subject" "argument_ast subject = e"
    "printed_token_names_known tab (argument_tokens subject)"
    using sub(4) unfolding source_argument_form_def condition_argument_valid_def by simp_all
  let ?f = "rendered_match_expression subject fs"
  have ok: "printed_control_valid tab ?f" by (rule rendered_match_expression_valid[OF subject(1) fs(1)])
  have ast: "printed_control_ast ?f = expr_node (EMatch e arms)"
    by (simp add: rendered_match_expression_def subject(2) fs(2))
  have known: "printed_token_names_known tab (printed_control_tokens ?f)"
    using sub(5) subject(3) rendered_match_arms_names[OF fs(3)]
    by (simp add: rendered_match_expression_def rendered_match_head_tokens_def printed_token_names_known_def)
  have start: "\<not> ty_starts (ty_sym '';'') (printed_control_tokens ?f)"
    by (simp add: rendered_match_expression_def rendered_match_head_tokens_def token_name_def ty_sym_def)
  have clean: "ty_sym '';'' \<notin> set (printed_control_tokens ?f)"
    by (simp add: rendered_match_expression_def rendered_match_head_tokens_def token_name_def ty_sym_def)
  show thesis by (rule that[OF ok ast known clean start sub(6)])
qed

end

end
