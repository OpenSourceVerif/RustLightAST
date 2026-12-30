theory Roundtrip_Source_Control
  imports Roundtrip_Control_Bodies Roundtrip_Source_Infix
begin

context begin

private lemma prepended_statement_not_tail:
  "(case b of Body ss tail \<Rightarrow> Body (s # ss) tail) \<noteq> Body [] (Some e)"
  by (cases b; simp)

lemma source_block_tail_only:
  assumes read: "read_rust_block n tab ts = Some (Body [] (Some e))"
    and source: "list_all (source_token_valid tab) ts"
  shows "\<exists>fuel tokens. fuel < n \<and> list_all (source_token_valid tab) tokens \<and>
    read_statement_expr (read_prefix fuel tab True) (read_suffix fuel tab True 0) tokens = Some (e,[])"
  using read source
proof (induction n arbitrary: ts)
  case 0
  then show ?case by (cases ts; simp)
next
  case (Suc n)
  obtain t rest where ts: "ts = t # rest" using Suc.prems(1)
    by (cases ts; simp del: read_rust_block.simps add: read_rust_block.simps(2))
  have tail_source: "list_all (source_token_valid tab) rest" using Suc.prems(2) unfolding ts by simp
  show ?case
  proof (cases "t = ty_sym '';''")
    case True
    have next_read: "read_rust_block n tab rest = Some (Body [] (Some e))"
      using Suc.prems(1)[unfolded ts True]
      by (subst (asm) read_rust_block.simps(2); simp only: Let_def list.case refl if_True)
    obtain fuel toks where "fuel < n" "list_all (source_token_valid tab) toks"
      "read_statement_expr (read_prefix fuel tab True) (read_suffix fuel tab True 0) toks = Some (e,[])"
      using Suc.IH[OF next_read tail_source] by blast
    then show ?thesis by (meson less_Suc_eq)
  next
    case False
    let ?statement = "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)"
    have read: "?statement ts = Some (e,[])"
      using Suc.prems(1) unfolding ts
      apply (subst (asm) read_rust_block.simps(2))
      using False
      by (auto simp: Let_def Option.bind_eq_Some_conv prepended_statement_not_tail
          split: prod.splits blk.splits if_splits del: read_rust_block.simps; metis surj_pair)
    show ?thesis
      using read Suc.prems(2) by (intro exI[of _ n] exI[of _ ts]; simp)
  qed
qed

private lemma call_cannot_make_block:
  "\<not> block_expression (expr_node (call_node tab lhs args))"
  unfolding call_node_def expr_node_def
  by (cases lhs; auto simp: Let_def split: ekind.splits list.splits if_splits)

lemma read_suffix_block_origin:
  assumes read: "read_suffix n tab records p lhs ts = Some (e,rest)"
    and block: "block_expression e"
  shows "lhs = e \<and> ts = rest"
  using read
proof (induction n arbitrary: lhs ts)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have impossible: "read_suffix n tab records p step next_tokens \<noteq> Some (e,rest)" if
    "\<not> block_expression step" for step next_tokens
  proof
    assume read: "read_suffix n tab records p step next_tokens = Some (e,rest)"
    have "step = e" using Suc.IH[OF read] by simp
    then show False using block that by simp
  qed
  show ?case
  proof (cases ts)
    case Nil
    then show ?thesis using Suc.prems by (subst (asm) read_suffix.simps(2); simp)
  next
    case (Cons tok tail)
    show ?thesis
    proof (cases tok)
      case (Group d args)
      have call: "read_suffix n tab records p (expr_node (call_node tab lhs es)) tail \<noteq> Some (e,rest)"
        for es by (rule impossible[OF call_cannot_make_block])
      have index: "read_suffix n tab records p (expr_node (EIndex lhs idx)) tail \<noteq> Some (e,rest)"
        for idx by (rule impossible; simp add: expr_node_def)
      show ?thesis using Suc.prems unfolding Cons Group
        apply (subst (asm) read_suffix.simps(2))
        by (cases d; auto simp: Let_def Option.bind_eq_Some_conv call index split: if_splits)
    next
      case (Atom kind word)
      have cast: "read_suffix n tab records p (expr_node (ECast lhs t)) us \<noteq> Some (e,rest)" for t us
        by (rule impossible; simp add: expr_node_def)
      have field: "read_suffix n tab records p (expr_node (EField lhs f)) us \<noteq> Some (e,rest)" for f us
        by (rule impossible; simp add: expr_node_def)
      have method: "read_suffix n tab records p (expr_node (EMethod lhs name tys args None)) us \<noteq> Some (e,rest)"
        for name tys args us by (rule impossible; simp add: expr_node_def)
      have assignment: "read_suffix n tab records p (expr_node (EAssign lhs rhs)) us \<noteq> Some (e,rest)"
        for rhs us by (rule impossible; simp add: expr_node_def)
      have compound: "read_suffix n tab records p (expr_node (EAssignOp op lhs rhs)) us \<noteq> Some (e,rest)"
        for op rhs us by (rule impossible; simp add: expr_node_def)
      have binary: "read_suffix n tab records p (expr_node (EBinOp op lhs rhs)) us \<noteq> Some (e,rest)"
        for op rhs us by (rule impossible; simp add: expr_node_def)
      show ?thesis using Suc.prems unfolding Cons Atom
        apply (subst (asm) read_suffix.simps(2))
        by (cases kind; auto simp: Let_def Option.bind_eq_Some_conv cast field method assignment compound binary
            split: if_splits option.splits list.splits member.splits prod.splits lexeme.splits delim.splits)
    qed
  qed
qed

lemma read_statement_block_origin:
  assumes read: "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0) ts = Some (e,rest)"
    and block: "block_expression e"
  shows "read_prefix n tab True ts = Some (e,rest)"
proof -
  obtain lhs tail where head: "read_prefix n tab True ts = Some (lhs,tail)"
    using read unfolding read_statement_expr_def by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have shaped: "(if starts_block_expression ts \<and> \<not> ty_starts (ty_sym ''.'') tail
          then Some (lhs,tail) else read_suffix n tab True 0 lhs tail) = Some (e,rest)"
    using read unfolding read_statement_expr_def head by simp
  show ?thesis
  proof (cases "starts_block_expression ts \<and> \<not> ty_starts (ty_sym ''.'') tail")
    case True
    then show ?thesis using shaped head by simp
  next
    case False
    have result: "read_suffix n tab True 0 lhs tail = Some (e,rest)" using shaped False by simp
    from read_suffix_block_origin[OF result block] head show ?thesis by simp
  qed
qed


private lemma path_prefix_not_block:
  assumes "source_path_expression_reader n tab records expression tokens = Some (e,rest)"
  shows "\<not> block_expression e"
proof -
  obtain p more where path: "read_path tab tokens = Some (p,more)"
    using assms by (auto simp: source_path_expression_reader_def Option.bind_eq_Some_conv split: prod.splits)
  note after_path = assms[unfolded source_path_expression_reader_def,
        simplified path Option.bind.simps prod.case]
  obtain tys tail where args: "generic_args n tab more = Some (tys,tail)"
    using after_path by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  have ordinary: "\<not> block_expression (make_path_expr tab p tys)"
    unfolding make_path_expr_def expr_node_def by (cases p; auto split: list.splits)
  show ?thesis
    using after_path[simplified args Option.bind.simps prod.case] ordinary
    by (cases tail; auto simp: expr_node_def map_option_eq_Some
        split: if_splits lexeme.splits delim.splits prod.splits)
qed

private lemma closure_prefix_not_block:
  assumes "read_closure n tab expression moved ts = Some (e,rest)"
  shows "\<not> block_expression e"
  using assms unfolding read_closure_def
  by (auto simp: Option.bind_eq_Some_conv expr_node_def split: prod.splits)

private lemma trait_call_prefix_not_block:
  assumes "read_trait_call n tab args ts = Some (e,rest)"
  shows "\<not> block_expression e"
proof -
  obtain head after where angled: "ty_open_angles ts = Some (head,after)"
    using assms unfolding read_trait_call_def
    by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  note after_angles = assms[simplified read_trait_call_def angled Option.bind.simps prod.case]
  obtain target trait where parts: "ty_parts (token_name ''as'') head = [target,trait]"
    using after_angles by (cases "ty_parts (token_name ''as'') head"; auto split: list.splits)
  note readers = after_angles[simplified parts list.case]
  obtain lhs rhs tokens name rest where
    left: "whole (read_type n tab) target = Some lhs" and right: "whole (read_path tab) trait = Some rhs"
    and tokens: "after_token (ty_sym ''::'') after = Some tokens" and name: "take_name tab tokens = Some (name,rest)"
    using readers by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  note after_name = readers[simplified left right tokens name Option.bind.simps prod.case]
  obtain tys more where tys: "generic_args n tab rest = Some (tys,more)"
    using after_name by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  show ?thesis
    using after_name[simplified tys Option.bind.simps prod.case]
    by (cases more; auto simp: expr_node_def map_option_eq_Some split: lexeme.splits delim.splits)

qed

private lemma panic_prefix_not_block:
  "parse_panic args = Some node \<Longrightarrow> \<not> block_expression (expr_node node)"
  by (cases args; auto simp: parse_panic_def expr_node_def
      split: list.splits lexeme.splits lex_kind.splits option.splits lit.splits)

lemma read_prefix_block_origin:
  assumes read: "read_prefix (Suc n) tab records tokens = Some (e,rest)"
    and block: "block_expression e"
  shows "starts_block_expression tokens \<or>
       (\<exists>inner after. tokens = Group Round inner # rest \<and> read_expr n tab True 0 inner = Some (e,after))"
proof -
  obtain first tail where tokens: "tokens = first # tail" using read by (cases tokens; simp)
  have literal: "read_lit first = None"
    using read block unfolding tokens
    by (subst (asm) read_prefix.simps(2);
        cases "read_lit first"; auto simp: expr_node_def del: read_prefix.simps)
  show ?thesis
  proof (cases first)
    case (Group d contents)
    show ?thesis
    proof (cases d)
      case Curly
      then show ?thesis unfolding tokens Group by simp
    next
      case Square
      from read block show ?thesis unfolding tokens Group Square
        by (subst (asm) read_prefix.simps(2); auto simp: literal[unfolded Group Square]
            Let_def expr_node_def map_option_eq_Some del: read_prefix.simps)
    next
      case Round
      obtain es where args: "whole (delimited_list (Suc (length contents)) (read_expr n tab True 0)) contents = Some es"
        and shape:
           "(case es of [x] \<Rightarrow> Some ((if contents \<noteq> [] \<and> last contents = ty_sym '',''
                                    then expr_node (ETuple [x]) else x),tail)
              | _ \<Rightarrow> Some (expr_node (ETuple es),tail)) = Some (e,rest)"
        using read unfolding tokens Group Round
        apply (subst (asm) read_prefix.simps(2))
        using literal[unfolded Group Round]
        by (auto simp only: Let_def list.case lexeme.case delim.case option.case Option.bind_eq_Some_conv)
      have eq: "es = [e]" "tail = rest"
        using shape block by (cases es; auto simp: expr_node_def split: list.splits if_splits)+
      have ready: "delimited_list (Suc (length contents)) (read_expr n tab True 0) contents = Some ([e],[])"
        by (rule source_read_whole[OF args[unfolded eq(1)]])
      obtain a more where nonempty: "contents = a # more" using ready by (cases contents) auto
      obtain head after where parsed: "read_expr n tab True 0 contents = Some (head,after)"
        using ready unfolding nonempty
        by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
      have same: "head = e"
        using ready unfolding nonempty
        by (auto simp: parsed[unfolded nonempty] Option.bind_eq_Some_conv map_option_eq_Some split: if_splits prod.splits)
      show ?thesis using parsed same unfolding tokens Group Round eq(2) by blast
    qed
  next
    case (Atom kind word)
    let ?ts = "Atom kind word # tail"
    have no_path: "source_path_expression_reader (ty_fuel ?ts) tab records (read_expr n tab True 0) ?ts \<noteq> Some (e,rest)"
      using block path_prefix_not_block by blast
    have no_closure: "read_closure (ty_fuel ?ts) tab parser moved more \<noteq> Some (e,rest)" for parser moved more
      using block closure_prefix_not_block by blast
    have no_trait: "read_trait_call (ty_fuel ?ts) tab parser more \<noteq> Some (e,rest)" for parser more
      using block trait_call_prefix_not_block by blast
    have no_panic: "parse_panic inner \<noteq> Some node" if "e = expr_node node" for inner node
      using block that panic_prefix_not_block by blast
    show ?thesis
    proof (cases kind)
      case NameTok
      show ?thesis
      proof (cases "word \<in> set [''if'', ''match'', ''loop'', ''while'']")
        case True
        then show ?thesis unfolding tokens Atom NameTok by simp
      next
        case False
        show ?thesis using read False no_path no_closure no_panic
          unfolding tokens Atom NameTok source_path_expression_reader_def
          apply (subst (asm) read_prefix.simps(2))
          using literal[unfolded Atom NameTok]
          by (auto simp: Let_def map_option_eq_Some split: list.splits lexeme.splits delim.splits if_splits del: read_prefix.simps)
      qed
    next
      case PunctTok
      show ?thesis using read no_path no_closure no_trait block
        unfolding tokens Atom PunctTok source_path_expression_reader_def
        apply (subst (asm) read_prefix.simps(2))
        using literal[unfolded Atom PunctTok]
        by (auto simp: Let_def map_option_eq_Some expr_node_def
            split: option.splits prod.splits if_splits del: read_prefix.simps)
    qed (use read literal in \<open>simp_all add: tokens Atom read_prefix.simps(2)\<close>)
  qed
qed


private lemma if_condition_cannot_make_while:
  assumes "read_if_condition fuel tab condition clause ts = Some (branch,more)"
  shows "branch yes alt \<noteq> EWhile c b"
  using assms unfolding read_if_condition_def
  by (auto simp: Let_def map_option_eq_Some split: if_splits option.splits prod.splits)

lemma bare_while_source:
  assumes parse: "read_prefix (Suc n) tab records tokens = Some (expr_node (EWhile c b),rest)"
    and bare: "starts_block_expression tokens"
  obtains tail where "tokens = token_name ''while'' # tail"
proof -
  obtain t ts where tokens: "tokens = t # ts" using bare by (cases tokens; auto)
  have starts: "(\<exists>s. t = Atom NameTok s \<and> s \<in> set [''if'', ''match'', ''loop'', ''while''])
       \<or> (\<exists>body. t = Group Curly body)"
  proof (cases t)
    case (Group d args)
    then show ?thesis using bare unfolding tokens by (cases d; simp)
  next
    case (Atom k word)
    then show ?thesis using bare unfolding tokens by (cases k; simp)
  qed
  from starts show thesis
  proof (elim disjE exE conjE)
    fix s
    assume t: "t = Atom NameTok s" and word: "s \<in> set [''if'', ''match'', ''loop'', ''while'']"
    have tokens': "tokens = Atom NameTok s # ts" unfolding tokens t ..
    show thesis
    proof (cases "s = ''while''")
      case True
      show thesis by (rule that[of ts]; simp only: tokens' True token_name_def)
    next
      case False
      have cases: "s = ''if'' \<or> s = ''match'' \<or> s = ''loop''" using word False by auto
      have no_if: "read_if_condition (ty_fuel tokens) tab (read_expr n tab False 0)
          (read_expr n tab False 4) ts = Some (branch,after) \<Longrightarrow>
            branch yes alt \<noteq> EWhile c b" for branch after yes alt
        by (rule if_condition_cannot_make_while)
      from cases parse show thesis
        unfolding tokens'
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

lemma source_while_parts:
  assumes read: "read_prefix fuel tab records tokens = Some (expr_node (EWhile condition body),rest)"
    and source: "list_all (source_token_valid tab) tokens"
    and condition: "source_value_argument condition"
  shows "\<exists>n ts guard. n < fuel \<and> read_rust_block n tab ts = Some body \<and>
      list_all (source_token_valid tab) ts \<and> source_argument_form tab guard condition \<and>
      printed_token_names_known tab [token_name ''while''] \<and> list_all (source_token_valid tab) rest"
  using read source
proof (induction fuel arbitrary: records tokens rest rule: less_induct)
  case (less budget)
  obtain n where fuel: "budget = Suc n" using less.prems(1) by (cases budget; auto)
  note parsed = less.prems(1)[unfolded fuel]
  let ?e = "expr_node (EWhile condition body)"
  have block: "block_expression ?e" by (simp add: expr_node_def)
  from read_prefix_block_origin[OF parsed block] show ?case
  proof
    assume "starts_block_expression tokens"
    then obtain ts where ts: "tokens = token_name ''while'' # ts"
      by (rule bare_while_source[OF parsed])
    obtain inner where guard: "read_expr n tab False 0 ts = Some (condition,Group Curly inner # rest)"
      and body: "read_rust_block n tab inner = Some body"
      by (rule source_while_prefix[OF parsed[unfolded ts]])
    have valid: "list_all (source_token_valid tab) ts" using less.prems(2) unfolding ts by simp
    obtain g where g: "source_argument_form tab g condition"
      and remaining: "list_all (source_token_valid tab) (Group Curly inner # rest)"
      using read_source_value_argument[OF guard condition valid] by blast
    have grp: "source_token_valid tab (Group Curly inner)" and rest: "list_all (source_token_valid tab) rest"
      using remaining by simp_all
    have inner: "list_all (source_token_valid tab) inner" by (rule source_valid_curly[OF grp])
    have split: "tokens = [token_name ''while''] @ ts" unfolding ts by simp
    have keyword: "printed_token_names_known tab [token_name ''while'']"
      by (rule source_prefix_names_known[OF less.prems(2) split])
    show ?thesis using body inner g keyword rest unfolding fuel by blast
  next
    assume "\<exists>inner after. tokens = Group Round inner # rest \<and> read_expr n tab True 0 inner = Some (?e,after)"
    then obtain inner after where tokens: "tokens = Group Round inner # rest"
      and expression: "read_expr n tab True 0 inner = Some (?e,after)" by blast
    obtain p where n: "n = Suc p" using expression by (cases n; auto)
    obtain lhs tail where prefix: "read_prefix p tab True inner = Some (lhs,tail)"
      and suffix: "read_suffix p tab True 0 lhs tail = Some (?e,after)"
      using expression unfolding n by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
    have read: "read_prefix p tab True inner = Some (?e,after)"
      using prefix read_suffix_block_origin[OF suffix block] by simp
    have smaller: "p < budget" unfolding fuel n by simp
    have head: "source_token_valid tab (Group Round inner)" and rest: "list_all (source_token_valid tab) rest"
      using less.prems(2) unfolding tokens by simp_all
    have inner: "list_all (source_token_valid tab) inner" using head by (simp add: source_token_valid_def list_all_iff)
    obtain f inside g where f: "f < p" "read_rust_block f tab inside = Some body"
      "list_all (source_token_valid tab) inside" "source_argument_form tab g condition"
      "printed_token_names_known tab [token_name ''while'']"
      using less.IH[OF smaller read inner] by blast
    show ?thesis using f less_trans[OF f(1) smaller] rest by blast
  qed
qed

definition native_block_node where
  "native_block_node repeat b = (if repeat then ELoop b else EBlock b)"

definition native_block_tokens where
  "native_block_tokens repeat ts = (if repeat then [token_name ''loop''] else []) @ [Group Curly ts]"

private lemma if_condition_not_native_block:
  "read_if_condition fuel tab condition clause ts = Some (branch,more) \<Longrightarrow>
   branch yes alt \<noteq> native_block_node repeat b"
  unfolding read_if_condition_def native_block_node_def
  by (auto simp: Let_def map_option_eq_Some split: if_splits option.splits prod.splits)

lemma source_bare_native_block:
  assumes parse: "read_prefix (Suc n) tab records tokens = Some (expr_node (native_block_node repeat b),rest)"
    and bare: "starts_block_expression tokens"
  shows "\<exists>inside. tokens = native_block_tokens repeat inside @ rest \<and> read_rust_block n tab inside = Some b"
proof -
  obtain t ts where tokens: "tokens = t # ts" using bare by (cases tokens; auto)
  have starts: "(\<exists>s. t = Atom NameTok s \<and> s \<in> set [''if'', ''match'', ''loop'', ''while''])
       \<or> (\<exists>body. t = Group Curly body)"
  proof (cases t)
    case (Group d args)
    then show ?thesis using bare unfolding tokens by (cases d; simp)
  next
    case (Atom k word)
    then show ?thesis using bare unfolding tokens by (cases k; simp)
  qed
  from starts show ?thesis
  proof (elim disjE exE conjE)
    fix s
    assume t: "t = Atom NameTok s" and word: "s \<in> set [''if'', ''match'', ''loop'', ''while'']"
    have tokens': "tokens = Atom NameTok s # ts" unfolding tokens t ..
    show ?thesis
    proof (cases "s = ''loop''")
      case True
      obtain inside where parts: "ts = Group Curly inside # rest" and body: "read_rust_block n tab inside = Some b"
        and mode: "repeat"
        using parse unfolding tokens' True
        apply (subst (asm) read_prefix.simps(2))
        by (auto simp: Let_def read_lit_def expr_node_def native_block_node_def take_block_def
          Option.bind_eq_Some_conv split: if_splits prod.splits list.splits lexeme.splits delim.splits del: read_prefix.simps)
      show ?thesis by (intro exI[of _ inside]; simp add: tokens' True parts body mode native_block_tokens_def token_name_def)
    next
      case False
      have alts: "s = ''if'' \<or> s = ''match'' \<or> s = ''while''" using word False by auto
      have no_if: "read_if_condition (ty_fuel tokens) tab (read_expr n tab False 0)
          (read_expr n tab False 4) ts = Some (branch,after) \<Longrightarrow>
            branch yes alt \<noteq> native_block_node repeat b" for branch after yes alt
        by (rule if_condition_not_native_block)
      from alts parse show ?thesis unfolding tokens'
        apply (subst (asm) read_prefix.simps(2))
        using no_if[unfolded tokens']
        by (auto simp: Let_def read_lit_def Option.bind_eq_Some_conv expr_node_def native_block_node_def
          split: prod.splits if_splits del: read_prefix.simps)
    qed
  next
    fix body
    assume t: "t = Group Curly body"
    have parsed: "read_rust_block n tab body = Some b" and mode: "\<not> repeat" and ts: "ts = rest"
      using parse unfolding tokens t
      by (subst (asm) read_prefix.simps(2); auto simp: Let_def map_option_eq_Some read_lit_def
          expr_node_def native_block_node_def split: if_splits del: read_prefix.simps)+
    show ?thesis by (intro exI[of _ body]; simp add: tokens t native_block_tokens_def parsed mode ts)
  qed
qed

lemma source_native_block_parts:
  assumes read: "read_prefix fuel tab records tokens = Some (expr_node (native_block_node repeat body),rest)"
    and source: "list_all (source_token_valid tab) tokens"
  shows "\<exists>n ts. n < fuel \<and> read_rust_block n tab ts = Some body \<and>
      list_all (source_token_valid tab) ts \<and>
      (repeat \<longrightarrow> printed_token_names_known tab [token_name ''loop'']) \<and>
      list_all (source_token_valid tab) rest"
  using read source
proof (induction fuel arbitrary: records tokens rest rule: less_induct)
  case (less budget)
  obtain n where fuel: "budget = Suc n" using less.prems(1) by (cases budget; auto)
  note parsed = less.prems(1)[unfolded fuel]
  let ?e = "expr_node (native_block_node repeat body)"
  have block: "block_expression ?e" by (simp add: native_block_node_def expr_node_def)
  from read_prefix_block_origin[OF parsed block] show ?case
  proof
    assume bare: "starts_block_expression tokens"
    obtain ts where ts: "tokens = native_block_tokens repeat ts @ rest" and yes: "read_rust_block n tab ts = Some body"
      using source_bare_native_block[OF parsed bare] by blast
    have src: "source_token_valid tab (Group Curly ts)" and rest: "list_all (source_token_valid tab) rest"
      using less.prems(2) unfolding ts native_block_tokens_def by (cases repeat; simp_all)+
    have inner: "list_all (source_token_valid tab) ts" by (rule source_valid_curly[OF src])
    have keyword: "repeat \<Longrightarrow> printed_token_names_known tab [token_name ''loop'']"
      using less.prems(2) unfolding ts native_block_tokens_def printed_token_names_known_def source_token_valid_def
      by simp
    show ?thesis using yes inner keyword rest unfolding fuel by blast
  next
    assume "\<exists>inner after. tokens = Group Round inner # rest \<and> read_expr n tab True 0 inner = Some (?e,after)"
    then obtain inner after where tokens: "tokens = Group Round inner # rest"
      and expression: "read_expr n tab True 0 inner = Some (?e,after)" by blast
    obtain p where n: "n = Suc p" using expression by (cases n; auto)
    obtain lhs tail where prefix: "read_prefix p tab True inner = Some (lhs,tail)"
      and suffix: "read_suffix p tab True 0 lhs tail = Some (?e,after)"
      using expression unfolding n by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
    have read: "read_prefix p tab True inner = Some (?e,after)"
      using prefix read_suffix_block_origin[OF suffix block] by simp
    have smaller: "p < budget" unfolding fuel n by simp
    have head: "source_token_valid tab (Group Round inner)" and rest: "list_all (source_token_valid tab) rest"
      using less.prems(2) unfolding tokens by simp_all
    have inner: "list_all (source_token_valid tab) inner" using head by (simp add: source_token_valid_def list_all_iff)
    obtain f inside where f: "f < p" "read_rust_block f tab inside = Some body"
      "list_all (source_token_valid tab) inside" "repeat \<longrightarrow> printed_token_names_known tab [token_name ''loop'']"
      using less.IH[OF smaller read inner] by blast
    show ?thesis using f less_trans[OF f(1) smaller] rest by blast
  qed
qed

end

end
