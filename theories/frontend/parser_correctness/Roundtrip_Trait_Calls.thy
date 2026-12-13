theory Roundtrip_Trait_Calls
  imports Roundtrip_Expression_Structs Roundtrip_Source_Blocks
begin

context begin

abbreviation trait_target_tokens where
  "trait_target_tokens t \<equiv> complete_type_prefix_tokens (type_path_tree_prefix t)"

abbreviation trait_target_text where
  "trait_target_text t \<equiv> complete_type_prefix_text (type_path_tree_prefix t)"

abbreviation trait_target_steps where
  "trait_target_steps t \<equiv> complete_type_prefix_steps (type_path_tree_prefix t)"

definition trait_call_tokens where
  "trait_call_tokens t p s gs args =
     ty_sym ''<'' # trait_target_tokens t @ token_name ''as'' # plain_type_tokens p @
        ty_sym ''>'' # ty_sym ''::'' # Atom NameTok s # method_type_tokens gs @ [Group Round (printed_arguments_tokens args)]"

definition trait_call_text where
  "trait_call_text t p s gs args =
     enclosure ''<'' ''>'' (trait_target_text t @ '' as '' @ plain_type_text p) @
       ''::'' @ s @ method_type_text gs @ printed_arguments_text args"

definition trait_call_steps where
  "trait_call_steps t p gs args = trait_target_steps t + plain_type_steps p + 7 +
       method_type_steps gs + printed_arguments_steps args"

definition trait_call_ast where
  "trait_call_ast tab t p i gs args =
    expr_node (ETraitCall (plain_type_ids p) (type_path_tree_ast tab t) i
       (map (type_path_tree_ast tab) gs) (map argument_ast args))"

private lemma trait_path_excludes_as:
  assumes "plain_path_valid tab p"
  shows "token_name ''as'' \<notin> set (plain_type_tokens p)"
proof -
  have names: "written_path_names tab ns \<Longrightarrow> token_name ''as'' \<notin> set (written_path_tokens ns)" for ns
    unfolding written_path_names_def by (induction ns; auto simp: token_name_def ty_sym_def ty_ident_def split: prod.splits)
  show ?thesis using assms names by (cases p; auto simp: token_name_def ty_sym_def)
qed

private lemma trait_target_excludes_as:
  assumes valid: "type_path_tree_valid tab f"
  shows "token_name ''as'' \<notin> set (complete_type_prefix_tokens (type_path_tree_prefix f))"
proof -
  have closes: "token_name ''as'' \<notin> set (closing_angle_tokens n)" for n
    by (induction n rule: closing_angle_tokens.induct; simp add: ty_sym_def token_name_def)
  have join: "list_all (\<lambda>f. token_name ''as'' \<notin> set (type_prefix_tokens f)) fs \<Longrightarrow>
      token_name ''as'' \<notin> set (type_prefix_tokens (join_type_prefixes fs))" for fs
  proof (induction fs)
    case Nil
    show ?case by simp
  next
    case (Cons f fs)
    show ?case using Cons.prems Cons.IH closes
      by (cases "fs = []"; simp add: complete_type_prefix_tokens_def Let_def ty_sym_def token_name_def)
  qed
  have "token_name ''as'' \<notin> set (type_prefix_tokens (type_path_tree_prefix f))"
    using valid
  proof (induction f)
    case (SquareTypeTree len child)
    show ?case by (cases len; simp add: ty_sym_def token_name_def)
  next
    case (CallableTypeTree fs ret)
    show ?case using CallableTypeTree.prems CallableTypeTree.IH(2)
      by (simp add: callable_type_prefix_def ty_sym_def token_name_def)
  next
    case (ReferenceTypeTree count l m child)
    have amps: "token_name ''as'' \<notin> set (reference_ampersands n)" for n
      by (induction n rule: reference_ampersands.induct; simp add: ty_sym_def token_name_def)
    show ?case using ReferenceTypeTree.prems ReferenceTypeTree.IH amps[of "Suc count"]
      by (cases l; cases m; simp add: reference_run_prefix_def reference_lifetime_tokens_def ty_sym_def token_name_def split: prod.splits)
  next
    case (TupleTypeTree fs)
    show ?case by (simp add: tuple_type_prefix_def ty_sym_def token_name_def)
  next
    case NeverTypeTree
    show ?case by (simp add: ty_sym_def token_name_def)
  next
    case UnitTypeTree
    then show ?case by (simp add: ty_sym_def token_name_def)
  next
    case InferredTypeTree
    then show ?case by (simp add: ty_sym_def token_name_def)
  next
    case (TypePathTree p ts)
    have known: "list_all (\<lambda>f. token_name ''as'' \<notin> set (type_prefix_tokens f)) (map type_path_tree_prefix ts)"
      using TypePathTree.IH TypePathTree.prems by (auto simp: list_all_iff)
    have path: "plain_path_valid tab p" using TypePathTree.prems by simp
    show ?case using trait_path_excludes_as[OF path] join[OF known]
      by (cases "ts = []"; simp add: type_path_prefix_def generic_type_path_prefix_def Let_def ty_sym_def token_name_def)
  qed
  then show ?thesis using closes unfolding complete_type_prefix_tokens_def by simp
qed

private lemma span_before_as:
  assumes span: "angle_span (ty_sym '','') n ts = Some m" and clean: "token_name ''as'' \<notin> set ts"
  shows "angle_span (token_name ''as'') n ts = Some m"
  using span clean
proof (induction ts arbitrary: n)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have safe: "\<not> ty_same_atom (token_name ''as'') x"
    using Cons.prems(2) by (cases x; simp add: token_name_def)
  show ?case using Cons.prems by (auto simp: safe Let_def split: prod.splits if_splits intro: Cons.IH)
qed

private lemma trait_head_parser:
  assumes target: "type_path_tree_valid tab t" and path: "plain_path_valid tab p"
  defines "body \<equiv> trait_target_tokens t @ token_name ''as'' # plain_type_tokens p"
  shows "ty_open_angles (ty_sym ''<'' # body @ ty_sym ''>'' # rest) = Some (body,rest)"
    "ty_parts (token_name ''as'') body = [trait_target_tokens t,plain_type_tokens p]"
proof -
  let ?sep = "token_name ''as''"
  have first: "angle_span ?sep 0 (trait_target_tokens t) = Some 0"
    by (rule span_before_as[OF _ trait_target_excludes_as[OF target]]; rule complete_type_path_tree_span; simp)
  have plain: "angle_span (ty_sym '','') 0 (trait_target_tokens (TypePathTree p [])) = Some 0"
    by (rule complete_type_path_tree_span; simp)
  have second: "angle_span ?sep 0 (plain_type_tokens p) = Some 0"
    by (rule span_before_as[OF _ trait_path_excludes_as[OF path]];
        use plain in \<open>simp add: complete_type_prefix_tokens_def type_path_prefix_def\<close>)
  have middle: "balanced_angles [?sep]" by (rule balanced_angles_with_atom; simp add: token_name_def)
  have balanced: "balanced_angles body"
    using balanced_angles_append[OF zero_angle_span_balanced[OF first]
        balanced_angles_append[OF middle zero_angle_span_balanced[OF second]]] by (simp add: body_def)
  show "ty_open_angles (ty_sym ''<'' # body @ ty_sym ''>'' # rest) = Some (body,rest)"
    by (rule open_balanced_angles[OF balanced])
  have same: "ty_same_atom ?sep ?sep" by (simp add: token_name_def)
  show "ty_parts ?sep body = [trait_target_tokens t,plain_type_tokens p]"
    unfolding body_def ty_parts_def sliced_angle_chunk[OF zero_angle_span_opaque[OF first] same]
    using opaque_chunk_as_single_part[OF zero_angle_span_opaque[OF second]] by (simp add: ty_parts_def)
qed

private lemma delimited_list_increase:
  assumes "delimited_list n r ts = Some x" "n \<le> m"
  shows "delimited_list m r ts = Some x"
  using assms
proof (induction n arbitrary: m ts x)
  case 0
  then show ?case by (cases m; auto split: if_splits)
next
  case (Suc n)
  obtain k where k: "m = Suc k" "n \<le> k" using Suc.prems(2) by (cases m; auto)
  show ?case using Suc.prems(1) unfolding k(1) delimited_list.simps(2)
    by (cases "r ts"; auto simp: map_option_eq_Some split: if_splits prod.splits
        intro: Suc.IH[OF _ k(2)])
qed

private lemma read_trait_arguments:
  assumes valid: "list_all (printed_argument_valid tab) args"
    and fuel: "4 * weight (printed_arguments_tokens args) + 2 \<le> n"
    and count: "Suc (weight (printed_arguments_tokens args)) \<le> k"
  shows "whole (delimited_list k (read_expr n tab True 0)) (printed_arguments_tokens args) = Some (map argument_ast args)"
proof -
  let ?ts = "printed_arguments_tokens args"
  let ?r = "read_expr n tab True 0"
  have ready: "delimited_list (Suc (length ?ts)) ?r ?ts = Some (map argument_ast args,[])"
    using read_printed_arguments[OF valid fuel] unfolding whole_def
    by (auto split: option.splits prod.splits list.splits)
  have bound: "length xs \<le> weight xs" for xs by (induction xs; simp; case_tac a; simp)
  have size: "Suc (length ?ts) \<le> k" using bound[of ?ts] count by simp
  show ?thesis unfolding whole_def delimited_list_increase[OF ready size] by simp
qed

lemma read_printed_trait_prefix:
  assumes target: "type_path_tree_valid tab t" and path: "plain_path_valid tab p"
    and name: "item_name_valid tab s i" and types: "list_all (type_path_tree_valid tab) gs"
    and args: "list_all (printed_argument_valid tab) fs"
    and n: "4 * weight (printed_arguments_tokens fs) + 2 \<le> n"
  shows "read_prefix (Suc n) tab True (trait_call_tokens t p s gs fs @ rest) =
       Some (trait_call_ast tab t p i gs fs, rest)"
proof -
  let ?ts = "trait_call_tokens t p s gs fs @ rest"
  let ?fuel = "ty_fuel ?ts"
  let ?body = "trait_target_tokens t @ token_name ''as'' # plain_type_tokens p"
  let ?tail = "Group Round (printed_arguments_tokens fs) # rest"
  let ?gens = "method_type_tokens gs @ ?tail"
  let ?after = "ty_sym ''::'' # Atom NameTok s # ?gens"
  have layout: "?ts = ty_sym ''<'' # ?body @ ty_sym ''>'' # ?after" by (simp add: trait_call_tokens_def)
  have angles: "ty_open_angles ?ts = Some (?body,?after)"
    using trait_head_parser(1)[OF target path, of ?after] by (simp only: layout)
  have parts: "ty_parts (token_name ''as'') ?body = [trait_target_tokens t,plain_type_tokens p]"
    by (rule trait_head_parser(2)[OF target path])
  have fuel: "?fuel = 2 * Suc (weight ?ts)" by (simp add: ty_fuel_def weight_def)
  have bound: "2 * weight (trait_target_tokens t) \<le> ?fuel"
    "2 * weight (method_type_tokens gs) \<le> ?fuel"
    "Suc (weight (printed_arguments_tokens fs)) \<le> ?fuel"
    unfolding fuel unfolding trait_call_tokens_def by (simp only: weight_append weight_nil_cons group_token_count; arith)+
  have ty: "whole (read_type ?fuel tab) (trait_target_tokens t) = Some (type_path_tree_ast tab t)"
    by (rule read_complete_type_path_tree[OF target order_trans[OF complete_type_path_tree_weight[OF target] bound(1)]])
  have path: "whole (read_path tab) (plain_type_tokens p) = Some (plain_type_ids p)"
    using read_printed_item_path[OF path, of "[]"] by (simp add: whole_def)
  have generic: "generic_args ?fuel tab ?gens = Some (map (type_path_tree_ast tab) gs,?tail)"
    by (rule read_method_type_arguments[OF types bound(2)]; blast)
  have parsed: "whole (delimited_list ?fuel (read_expr n tab True 0)) (printed_arguments_tokens fs) =
      Some (map argument_ast fs)" by (rule read_trait_arguments[OF args n bound(3)])
  have after: "after_token (ty_sym ''::'') ?after = Some (Atom NameTok s # ?gens)"
    by (simp add: after_token_def ty_sym_def)
  have id: "take_name tab (Atom NameTok s # ?gens) = Some (i,?gens)" using name by (simp add: item_name_valid_def)
  have read: "read_trait_call ?fuel tab (delimited_list ?fuel (read_expr n tab True 0)) ?ts =
      Some (trait_call_ast tab t p i gs fs,rest)"
    by (simp only: read_trait_call_def angles parts ty path after id generic parsed
         Option.bind.simps prod.case list.case lexeme.case delim.case option.map trait_call_ast_def)
  have prefix: "read_prefix (Suc n) tab True ?ts =
      read_trait_call ?fuel tab (delimited_list ?fuel (read_expr n tab True 0)) ?ts"
    unfolding layout by (subst read_prefix.simps(2); simp add: Let_def ty_sym_def read_lit_def del: read_expr.simps)
  show ?thesis by (rule trans[OF prefix read])
qed

private lemma scan_trait_qualification:
  assumes target: "type_path_tree_valid tab t" and path: "plain_path_valid tab p"
  shows "lx_scan (trait_target_steps t + plain_type_steps p + 6 + n)
        ((enclosure ''<'' ''>'' (trait_target_text t @ '' as '' @ plain_type_text p) @ ''::'') @ rest) a st =
     lx_scan n rest (ty_sym ''::'' # ty_sym ''>'' # rev (plain_type_tokens p) @
        token_name ''as'' # rev (trait_target_tokens t) @ ty_sym ''<'' # a) st"
proof -
  let ?tail = "''>::'' @ rest"
  let ?more = "plain_type_text p @ ?tail"
  let ?k = "plain_type_steps p + Suc (Suc n)"
  let ?j = "Suc (Suc (Suc ?k))"
  let ?acc = "rev (trait_target_tokens t) @ ty_sym ''<'' # a"
  let ?stack = "token_name ''as'' # ?acc"
  let ?last = "rev (plain_type_tokens p) @ ?stack"
  obtain c cs where start: "type_prefix_text (type_path_tree_prefix t) = c # cs"
    and safe: "c \<noteq> CHR ''<''" "c \<noteq> CHR ''=''"
    using type_path_tree_lexes[OF target] unfolding type_prefix_has_start_def by blast
  have open_angle: "lx_scan (Suc (trait_target_steps t + ?j))
        (CHR ''<'' # trait_target_text t @ '' as '' @ ?more) a st =
      lx_scan (trait_target_steps t + ?j) (trait_target_text t @ '' as '' @ ?more) (ty_sym ''<'' # a) st"
    unfolding complete_type_prefix_text_def start by (simp only: append_Cons scan_opening_type_angle[OF safe])
  have lex: "type_prefix_lexes (type_path_tree_prefix t)" using type_path_tree_lexes[OF target] by blast
  have ty: "lx_scan (trait_target_steps t + ?j) (trait_target_text t @ '' as '' @ ?more) (ty_sym ''<'' # a) st =
      lx_scan ?j ('' as '' @ ?more) ?acc st"
    unfolding append_Cons append_Nil by (rule scan_complete_type_prefix[OF lex]; simp add: type_prefix_separator_def)
  obtain d ds where first: "plain_type_text p = d # ds" and d: "\<not> lx_space d"
    using printed_item_path_starts[OF path] by blast
  have gap: "lx_scan ?j ('' as '' @ ?more) ?acc st = lx_scan ?k ?more ?stack st"
    unfolding first append_Cons append_Nil token_name_def by (rule scan_as_separator[unfolded append_Cons append_Nil, OF _ d]; use d in \<open>auto simp: lx_space_def\<close>)
  have path_lex: "type_prefix_lexes (type_path_prefix p)" by (rule type_path_prefix_lexes[OF path])
  have edge: "type_prefix_separator (CHR ''>'')" by (simp add: type_prefix_separator_def)
  have name: "lx_scan ?k ?more ?stack st = lx_scan (Suc (Suc n)) ?tail ?last st"
    unfolding append_Cons append_Nil
    by (rule path_lex[unfolded type_prefix_lexes_def type_path_prefix_def printed_type_prefix.select_convs,
         rule_format, OF edge])
  have last: "lx_scan (Suc (Suc n)) ?tail ?last st =
      lx_scan n rest (ty_sym ''::'' # ty_sym ''>'' # ?last) st"
    using scan_one_closing_angle[of "CHR '':''" "Suc n" "CHR '':'' # rest" ?last st]
        scan_turbofish_double_colon[of n rest "ty_sym ''>'' # ?last" st]
    by (simp del: lx_scan.simps)
  show ?thesis using trans[OF open_angle trans[OF ty trans[OF gap trans[OF name last]]]]
    by (simp add: enclosure_def add.assoc numeral_eq_Suc del: lx_scan.simps)
qed

lemma scan_trait_call:
  assumes target: "type_path_tree_valid tab t" and path: "plain_path_valid tab p"
    and name: "item_name_valid tab s i" and types: "list_all (type_path_tree_valid tab) gs"
    and args: "list_all (printed_argument_valid tab) fs"
  shows "scans_closed_piece (trait_call_steps t p gs fs)
      (trait_call_text t p s gs fs) (trait_call_tokens t p s gs fs)"
  unfolding scans_closed_piece_def
proof (intro allI)
  fix n :: nat and c :: char and rest :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
  let ?rhs = "method_type_text gs @ printed_arguments_text fs"
  let ?tail = "?rhs @ c # rest"
  let ?k = "method_type_steps gs + printed_arguments_steps fs + n"
  let ?acc = "ty_sym ''::'' # ty_sym ''>'' # rev (plain_type_tokens p) @
      token_name ''as'' # rev (trait_target_tokens t) @ ty_sym ''<'' # a"
  let ?stack = "Atom NameTok s # ?acc"
  have id: "printed_identifier s" using name by (simp add: item_name_valid_def)
  obtain b bs where end_name: "?rhs = b # bs" and sep: "b = CHR ''('' \<or> b = CHR '':''"
    by (cases gs; auto simp: method_type_text_def printed_arguments_text_def parens_def enclosure_def
      complete_type_prefix_text_def turbofish_prefix_def Let_def)
  have label: "lx_scan (Suc ?k) (s @ ?tail) ?acc st = lx_scan ?k ?tail ?stack st"
    unfolding end_name append_Cons by (rule scan_printed_identifier[OF id]; use sep in blast)
  have tail: "lx_scan ?k ?tail ?stack st = lx_scan n (c # rest)
      (rev (method_type_tokens gs @ [Group Round (printed_arguments_tokens fs)]) @ ?stack) st"
    by (rule scans_closed_piece_at[OF scan_method_arguments[OF types args]])
  show "lx_scan (trait_call_steps t p gs fs + n) (trait_call_text t p s gs fs @ c # rest) a st =
      lx_scan n (c # rest) (rev (trait_call_tokens t p s gs fs) @ a) st"
    using trans[OF scan_trait_qualification[OF target path, of "Suc ?k" "s @ ?tail" a st] trans[OF label tail]]
    by (simp add: trait_call_text_def trait_call_steps_def trait_call_tokens_def add.assoc numeral_eq_Suc del: lx_scan.simps)
qed

lemma expression_image_trait_call:
  assumes target: "type_path_tree_valid tab t" and path: "plain_path_valid tab p"
    and name: "item_name_valid tab s i" and types: "list_all (type_path_tree_valid tab) gs"
    and args: "list_all (argument_image tab) fs" and keyword: "printed_token_names_known tab [token_name ''as'']"
  shows "expression_image tab (trait_call_ast tab t p i gs fs)"
proof -
  let ?e = "trait_call_ast tab t p i gs fs"
  let ?xs = "trait_call_text t p s gs fs"
  let ?ts = "trait_call_tokens t p s gs fs"
  let ?k = "trait_call_steps t p gs fs"
  have valid: "list_all (printed_argument_valid tab) fs" by (rule argument_images_valid[OF args])
  have id: "printed_identifier s" "decl_name s" "symbol tab s = Some i" using name by (simp_all add: item_name_valid_def)
  have print: "expression_text tab q ?e = parenthesize q postfix_precedence ?xs" for q
    by (simp only: trait_call_ast_def expr_node_def expression_text.simps expression_kind_text.simps
          print_type_path_tree[OF target] print_item_path[OF path] printed_name[OF id(3)]
          print_method_types[OF types] argument_images_print[OF args] trait_call_text_def printed_arguments_text_def)
  have lex: "scans_closed_piece ?k ?xs ?ts" by (rule scan_trait_call[OF target path name types valid])
  have width: "?k \<le> length ?xs"
  proof -
    have "1 \<le> length s" using id(1) by (cases s; simp add: printed_identifier_def simple_identifier_def)
    then show ?thesis using complete_type_path_tree_width[OF target] printed_item_path_steps[OF path]
        method_type_width[OF types] printed_arguments_width[OF valid]
      by (simp add: trait_call_steps_def trait_call_text_def enclosure_def; arith)
  qed
  have names: "printed_token_names_known tab ?ts"
    using complete_type_path_tree_names[OF target] plain_path_tokens_known[OF path] keyword id(2,3)
      method_type_names[OF types] argument_images_known[OF args]
    by (simp add: trait_call_tokens_def printed_token_names_known_def ty_sym_def decl_name_def ty_ident_def)
  have clean: "ty_sym sep \<notin> set ?ts" if sep: "sep = '';'' \<or> sep = ''=>''" for sep
  proof -
    have ty: "ty_sym sep \<notin> set (trait_target_tokens t)"
      by (rule no_separator_punct_in_path_tree; use sep in auto)
    have plain: "ty_sym sep \<notin> set (plain_type_tokens p)"
      using no_separator_punct_in_path_tree[where sep=sep and f="TypePathTree p []"] sep
      by (auto simp: type_path_prefix_def complete_type_prefix_tokens_def)
    have generic: "ty_sym sep \<notin> set (method_type_tokens gs)"
    proof (cases "gs = []")
      case True
      then show ?thesis by (simp add: method_type_tokens_def)
    next
      case False
      show ?thesis unfolding method_type_tokens_def
        by (simp only: False if_False; rule turbofish_path_tree_no_marker[OF False]; use sep in auto)
    qed
    show ?thesis using ty plain generic sep by (auto simp: trait_call_tokens_def ty_sym_def token_name_def)
  qed
  have semi: "ty_sym '';'' \<notin> set ?ts" and arrow: "ty_sym ''=>'' \<notin> set ?ts" by (rule clean; simp)+
  have scan: "scans_as ?k ?xs ?ts" using lex by (auto simp: scans_as_def scans_closed_piece_def)
  have start: "\<exists>c cs. ?xs = c # cs \<and> \<not> lx_space c" by (simp add: trait_call_text_def enclosure_def lx_space_def)
  have scanned: "scanned_expression tab ?xs ?ts" using scan width start names semi unfolding scanned_expression_def by blast
  have last: "last ?ts \<noteq> ty_sym '',''" by (simp add: trait_call_tokens_def ty_sym_def)
  have front: "expression_front q ?e ?xs ?ts" for q by (simp add: trait_call_tokens_def trait_call_text_def
      enclosure_def expression_front_def expression_tail_tokens_def ty_sym_def token_name_def)
  have read: "reads_to_suffix tab q ?ts ?e" for q
  proof (rule prefix_reads_to_suffix)
    fix k rest
    assume budget: "4 * weight ?ts \<le> k"
    have enough: "4 * weight (printed_arguments_tokens fs) + 4 \<le> k"
      using budget unfolding trait_call_tokens_def
      by (simp only: weight_append weight_nil_cons group_token_count; arith)
    obtain n where k: "k = Suc n" and n: "4 * weight (printed_arguments_tokens fs) + 2 \<le> n"
      using enough by (cases k; auto)
    show "read_prefix k tab True (?ts @ rest) = Some (?e,rest)"
      unfolding k by (rule read_printed_trait_prefix[OF target path name types valid n])
  qed
  show ?thesis by (rule expression_image_by_precedence[OF print, where ts="?ts"];
      simp add: expression_piece_def scanned front last arrow receiver_closed[OF lex width] read)
qed

lemma read_trait_call_image:
  assumes read: "read_trait_call fuel tab (delimited_list count (read_expr n tab True 0)) ts = Some (e,rest)"
    and source: "list_all (source_token_valid tab) ts"
    and child: "\<And>input x suffix. read_expr n tab True 0 input = Some (x,suffix) \<Longrightarrow>
      list_all (source_token_valid tab) input \<Longrightarrow>
      expression_image tab x \<and> list_all (source_token_valid tab) suffix"
  shows "expression_image tab e \<and> list_all (source_token_valid tab) rest"
proof -
  let ?sep = "token_name ''as''"
  obtain head after where head: "ty_open_angles ts = Some (head,after)"
    using read unfolding read_trait_call_def by (cases "ty_open_angles ts"; auto split: prod.splits)
  note parsed = read[simplified read_trait_call_def head Option.bind.simps prod.case]
  obtain ty tr where split: "ty_parts ?sep head = [ty,tr]"
    using parsed by (auto split: list.splits)
  have inside: "list_all (source_token_valid tab) head" and after: "list_all (source_token_valid tab) after"
    using ty_angle_result_has_source_tokens[OF source head] by simp_all
  have same: "\<And>a. ty_same_atom a ?sep \<Longrightarrow> a = ?sep" by (case_tac a; simp add: token_name_def)
  have both: "head = ty @ ?sep # tr" using parts_rejoin_same_tokens[OF same, of head] unfolding split by simp
  have valid: "list_all (source_token_valid tab) ty" "list_all (source_token_valid tab) tr"
    and sep: "source_token_valid tab ?sep" using inside unfolding both by simp_all
  have keyword: "printed_token_names_known tab [?sep]" using sep by (simp add: source_token_valid_def printed_token_names_known_def)
  note ready = parsed[simplified split list.case]
  obtain target trait tail i more tys end_args where
      target: "whole (read_type fuel tab) ty = Some target"
    and trait: "whole (read_path tab) tr = Some trait"
    and tail: "after_token (ty_sym ''::'') after = Some tail"
    and name: "take_name tab tail = Some (i,more)"
    and generic: "generic_args fuel tab more = Some (tys,end_args)"
    using ready by (auto simp: Option.bind_eq_Some_conv split: prod.splits)
  obtain body args where end_args: "end_args = Group Round body # rest"
    and args: "whole (delimited_list count (read_expr n tab True 0)) body = Some args"
    and ast: "e = expr_node (ETraitCall trait target i tys args)"
    using ready[simplified target trait tail name generic Option.bind.simps prod.case]
    by (auto simp: map_option_eq_Some split: list.splits lexeme.splits delim.splits)
  obtain t where target: "type_path_tree_valid tab t" "type_path_tree_ast tab t = target"
    using read_source_generic_path_tree[OF source_read_whole[OF target] valid(1)] by blast
  obtain p where path: "plain_path_valid tab p" "plain_type_ids p = trait"
    using read_path_image[OF source_read_whole[OF trait] valid(2)] by blast
  have input: "list_all (source_token_valid tab) tail" by (rule after_token_preserves_source[OF after tail])
  obtain s where s: "tail = Atom NameTok s # more" "printed_identifier s" "symbol tab s = Some i" "decl_name s"
    by (rule read_source_declared_name[OF name source_tokens_are_lexed[OF input]])
  have label: "item_name_valid tab s i" using s by (simp add: item_name_valid_def)
  have more: "list_all (source_token_valid tab) more" using input unfolding s(1) by simp
  obtain gs where types: "list_all (type_path_tree_valid tab) gs" "map (type_path_tree_ast tab) gs = tys"
    and tokens: "list_all (source_token_valid tab) (Group Round body # rest)"
    using read_source_generic_path_arguments[OF generic more] unfolding end_args by blast
  have body: "list_all (source_token_valid tab) body" and rest: "list_all (source_token_valid tab) rest"
    using tokens by (simp_all add: source_token_valid_def list_all_iff)
  have images: "\<exists>fs. list_all (argument_image tab) fs \<and> map argument_ast fs = args"
    by (rule read_argument_images[OF args body]; rule child; assumption)
  then obtain fs where fs: "list_all (argument_image tab) fs" "map argument_ast fs = args" by blast
  show ?thesis using expression_image_trait_call[OF target(1) path(1) label types(1) fs(1) keyword] rest
    unfolding trait_call_ast_def ast path(2) target(2) types(2) fs(2) by blast
qed

end

end
