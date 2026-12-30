theory Roundtrip_Postfix_Programs
  imports Roundtrip_Postfix_Calls Roundtrip_Postfix_Members Roundtrip_Type_Arguments Roundtrip_Printed_Expression_Arguments
begin

record postfix_segment =
  postfix_segment_tokens :: "lexeme list"
  postfix_segment_ast :: "expr \<Rightarrow> expr"
  postfix_segment_ready :: "expr \<Rightarrow> lexeme list \<Rightarrow> bool"

hide_const (open) postfix_segment.more postfix_segment.fields

datatype postfix_operation =
    ProjectField canonical_member
  | ProjectIndex printed_argument
  | CallArguments "printed_argument list"
  | CallMethod string sym_id "type_path_tree list" "printed_argument list"

context begin

definition postfix_segment_valid where
  "postfix_segment_valid tab segment =
    (postfix_segment_tokens segment \<noteq> [] \<and>
     (\<forall>n p recv rest. p \<le> postfix_precedence \<longrightarrow>
       4 * weight (postfix_segment_tokens segment) + 1 \<le> Suc n \<longrightarrow>
       postfix_segment_ready segment recv rest \<longrightarrow>
       read_suffix (Suc n) tab True p recv (postfix_segment_tokens segment @ rest) =
            read_suffix n tab True p (postfix_segment_ast segment recv) rest))"

definition postfix_chain_tokens where
  "postfix_chain_tokens segments = concat (map postfix_segment_tokens segments)"

fun postfix_chain_ready where
  "postfix_chain_ready recv [] rest = True"
| "postfix_chain_ready recv (segment # segments) rest =
    (postfix_segment_ready segment recv (postfix_chain_tokens segments @ rest) \<and>
     postfix_chain_ready (postfix_segment_ast segment recv) segments rest)"

lemma read_postfix_chain:
  assumes segments: "list_all (postfix_segment_valid tab) segments"
    and ready: "postfix_chain_ready recv segments rest" and precedence: "p \<le> postfix_precedence"
    and total: "4 * weight (postfix_chain_tokens segments) + 1 \<le> n"
  shows "read_suffix n tab True p recv (postfix_chain_tokens segments @ rest) =
       read_suffix (n - length segments) tab True p (fold postfix_segment_ast segments recv) rest"
  using segments ready total
proof (induction segments arbitrary: n recv)
  case Nil
  then show ?case by (simp add: postfix_chain_tokens_def)
next
  case (Cons segment segments)
  let ?head = "postfix_segment_tokens segment"
  let ?tail = "postfix_chain_tokens segments"
  let ?recv = "postfix_segment_ast segment recv"
  obtain k where n: "n = Suc k" using Cons.prems(3) by (cases n; auto)
  have h: "?head \<noteq> []" and step: "postfix_segment_valid tab segment"
    using Cons.prems(1) by (simp_all add: postfix_segment_valid_def)
  obtain token more where parts: "?head = token # more" using h by (cases ?head; auto)
  have positive: "0 < weight ?head" unfolding parts by (cases token; simp)
  have size: "4 * (weight ?head + weight ?tail) + 1 \<le> Suc k"
    using Cons.prems(3) unfolding n by (simp add: postfix_chain_tokens_def)
  then have head: "4 * weight ?head + 1 \<le> Suc k" and tail: "4 * weight ?tail + 1 \<le> k"
    using positive by arith+
  have safe: "postfix_segment_ready segment recv (?tail @ rest)" and after: "postfix_chain_ready ?recv segments rest"
    using Cons.prems(2) by simp_all
  have parsed: "read_suffix (Suc k) tab True p recv (?head @ (?tail @ rest)) =
     read_suffix k tab True p ?recv (?tail @ rest)"
    using step[unfolded postfix_segment_valid_def] precedence head safe by blast
  have later: "read_suffix k tab True p ?recv (?tail @ rest) =
    read_suffix (k - length segments) tab True p (fold postfix_segment_ast segments ?recv) rest"
    by (rule Cons.IH[OF _ after tail]; use Cons.prems(1) in simp)
  show ?case using trans[OF parsed later] unfolding n by (simp add: postfix_chain_tokens_def append_assoc)
qed

definition index_segment where
  "index_segment i = \<lparr>
      postfix_segment_tokens = [Group Square (argument_tokens i)],
      postfix_segment_ast = (\<lambda>x. expr_node (EIndex x (argument_ast i))),
      postfix_segment_ready = (\<lambda>_ _. True)\<rparr>"

lemma index_segment_valid:
  assumes valid: "printed_argument_valid tab i"
  shows "postfix_segment_valid tab (index_segment i)"
  unfolding postfix_segment_valid_def index_segment_def postfix_segment.select_convs
proof (intro conjI allI impI)
  fix n p recv rest
  assume p: "p \<le> postfix_precedence"
    and bound: "4 * weight [Group Square (argument_tokens i)] + 1 \<le> Suc n"
  let ?body = "argument_tokens i"
  have group: "weight [Group Square ?body] = Suc (weight ?body)"
    by (simp add: weight_def)
  have enough: "4 * weight ?body + 2 \<le> n" using bound unfolding group by arith
  have read: "read_expr n tab True 0 ?body = Some (argument_ast i,[])"
  proof -
    have parses: "parses_operand tab 0 ?body (argument_ast i)"
      using valid unfolding printed_argument_valid_def by simp
    show ?thesis using parses[unfolded parses_operand_def, rule_format, OF enough, of "[]"] by simp
  qed
  have whole: "whole (read_expr n tab True 0) ?body = Some (argument_ast i)"
    by (simp add: whole_def read)
  show "read_suffix (Suc n) tab True p recv ([Group Square ?body] @ rest) =
     read_suffix n tab True p (expr_node (EIndex recv (argument_ast i))) rest"
    by (simp only: append_Cons append_Nil index_suffix_step[OF p whole])
qed simp

definition call_segment where
  "call_segment tab args = \<lparr>
      postfix_segment_tokens = [Group Round (printed_arguments_tokens args)],
      postfix_segment_ast = (\<lambda>x. expr_node (call_node tab x (map argument_ast args))),
      postfix_segment_ready = (\<lambda>_ _. True)\<rparr>"

lemma call_segment_valid:
  assumes valid: "list_all (printed_argument_valid tab) args"
  shows "postfix_segment_valid tab (call_segment tab args)"
  unfolding postfix_segment_valid_def call_segment_def postfix_segment.select_convs
proof (intro conjI allI impI)
  fix n p recv rest
  assume p: "p \<le> postfix_precedence"
    and bound: "4 * weight [Group Round (printed_arguments_tokens args)] + 1 \<le> Suc n"
  let ?body = "printed_arguments_tokens args"
  have group: "weight [Group Round ?body] = Suc (weight ?body)" by (simp add: weight_def)
  have enough: "4 * weight ?body + 2 \<le> n" using bound unfolding group by arith
  from read_printed_arguments[OF valid enough] show
    "read_suffix (Suc n) tab True p recv ([Group Round ?body] @ rest) =
     read_suffix n tab True p (expr_node (call_node tab recv (map argument_ast args))) rest"
    by (simp only: append_Cons append_Nil call_suffix_step[OF p])
qed simp

definition field_segment where
  "field_segment tab field = \<lparr>
      postfix_segment_tokens = [ty_sym ''.'', canonical_member_tok field],
      postfix_segment_ast = (\<lambda>x. expr_node (EField x (canonical_member_ast field))),
      postfix_segment_ready = (\<lambda>x rest.
        canonical_member_valid tab x field \<and>
        (case field of WrittenMember _ _ \<Rightarrow>
            \<not> ty_starts (ty_sym ''::'') rest \<and> (\<forall>body after. rest \<noteq> Group Round body # after)
         | NumericMember _ \<Rightarrow> True))\<rparr>"

lemma field_segment_valid:
  "postfix_segment_valid tab (field_segment tab field)"
  unfolding postfix_segment_valid_def field_segment_def postfix_segment.select_convs
proof (intro conjI allI impI)
  fix n p recv rest
  assume p: "p \<le> postfix_precedence"
    and ready: "canonical_member_valid tab recv field \<and>
       (case field of WrittenMember _ _ \<Rightarrow>
          \<not> ty_starts (ty_sym ''::'') rest \<and> (\<forall>body after. rest \<noteq> Group Round body # after)
        | NumericMember _ \<Rightarrow> True)"
  let ?tok = "canonical_member_tok field"
  have token: "member_of tab ?tok = Some (canonical_member_ast field)"
    by (rule canonical_member_token[where recv=recv]; use ready in simp)
  show "read_suffix (Suc n) tab True p recv ([ty_sym ''.'', ?tok] @ rest) =
        read_suffix n tab True p (expr_node (EField recv (canonical_member_ast field))) rest"
  proof (cases field)
    case (WrittenMember name label)
    have token: "member_of tab ?tok = Some (NamedField label)" using token unfolding WrittenMember by simp
    have no_types: "\<not> ty_starts (ty_sym ''::'') rest" and closed: "rest \<noteq> Group Round body # after" for body after
      using ready unfolding WrittenMember by simp_all
    have types: "generic_args (ty_fuel (ty_sym ''.'' # ?tok # rest)) tab rest = Some ([],rest)"
      using no_types by (simp add: generic_args_def)
    show ?thesis using named_field_suffix_step[OF p token types closed, of n True recv]
      by (simp only: WrittenMember canonical_member_ast.simps append_Cons append_Nil)
  next
    case (NumericMember i)
    have token: "member_of tab ?tok = Some (TupleIdx i)" using token unfolding NumericMember by simp
    have recv: "tuple_index_receiver recv" using ready unfolding NumericMember by simp
    show ?thesis using tuple_projection_suffix_step[OF p token recv, of n True rest]
      by (simp only: NumericMember canonical_member_ast.simps append_Cons append_Nil)
  qed
qed simp

definition method_type_tokens where
  "method_type_tokens fs =
    (if fs = [] then [] else complete_type_prefix_tokens (path_type_arguments fs))"

definition method_type_text where
  "method_type_text fs =
    (if fs = [] then [] else complete_type_prefix_text (path_type_arguments fs))"

definition method_type_steps where
  "method_type_steps fs =
    (if fs = [] then 0 else complete_type_prefix_steps (path_type_arguments fs))"

lemma print_method_types:
  assumes valid: "list_all (type_path_tree_valid tab) fs"
  shows "turbofish tab (map (type_path_tree_ast tab) fs) = method_type_text fs"
proof (cases fs)
  case Nil
  then show ?thesis by (simp add: method_type_text_def turbofish_def)
next
  case (Cons f more)
  have texts: "map (type_text tab \<circ> type_path_tree_ast tab) fs =
      map (complete_type_prefix_text \<circ> type_path_tree_prefix) fs"
    by (rule map_cong[OF refl]; use valid in \<open>auto simp: list_all_iff print_type_path_tree\<close>)
  have "map type_path_tree_prefix fs \<noteq> []" using Cons by simp
  from print_turbofish_prefix[OF this] show ?thesis
    unfolding turbofish_def method_type_text_def map_map texts
    using Cons by simp
qed

lemma method_type_width:
  assumes valid: "list_all (type_path_tree_valid tab) fs"
  shows "method_type_steps fs \<le> length (method_type_text fs)"
  using turbofish_path_tree_width[OF valid]
  by (cases fs; simp add: method_type_steps_def method_type_text_def)

lemma method_type_names:
  assumes valid: "list_all (type_path_tree_valid tab) fs"
  shows "printed_token_names_known tab (method_type_tokens fs)"
proof (cases fs)
  case Nil
  then show ?thesis by (simp add: method_type_tokens_def printed_token_names_known_def)
next
  case (Cons f more)
  then show ?thesis using turbofish_path_tree_names[OF valid]
    by (simp add: method_type_tokens_def)
qed

lemma read_group_type_arguments:
  assumes valid: "list_all (type_path_tree_valid tab) fs"
    and enough: "2 * weight (method_type_tokens fs) \<le> n"
    and shape: "\<exists>body more. rest = Group d body # more"
  shows "generic_args n tab (method_type_tokens fs @ rest) = Some (map (type_path_tree_ast tab) fs,rest)"
proof (cases fs)
  case Nil
  obtain b more where rest: "rest = Group d b # more" using shape by blast
  show ?thesis unfolding Nil rest by (simp add: generic_args_def method_type_tokens_def)
next
  case (Cons f more)
  have available: "2 * weight (complete_type_prefix_tokens (path_type_arguments fs)) \<le> n"
    using enough Cons by (simp add: method_type_tokens_def)
  have depth: "list_all (\<lambda>x. type_path_tree_depth x \<le> n) fs"
    unfolding list_all_iff
  proof (intro ballI)
    fix x
    assume member: "x \<in> set fs"
    then have tree: "type_path_tree_valid tab x" using valid by (simp add: list_all_iff)
    show "type_path_tree_depth x \<le> n" by (rule order_trans[OF turbofish_argument_depth[OF member tree] available])
  qed
  show ?thesis using read_printed_turbofish[OF valid depth, of rest] Cons
    by (simp add: method_type_tokens_def)
qed

lemma read_method_type_arguments:
  assumes valid: "list_all (type_path_tree_valid tab) fs"
    and enough: "2 * weight (method_type_tokens fs) \<le> n"
    and shape: "\<exists>body more. rest = Group Round body # more"
  shows "generic_args n tab (method_type_tokens fs @ rest) = Some (map (type_path_tree_ast tab) fs,rest)"
  by (rule read_group_type_arguments[OF valid enough shape])

definition typed_method_segment where
  "typed_method_segment tab name label fs args = \<lparr>
      postfix_segment_tokens = ty_sym ''.'' # Atom NameTok name #
          method_type_tokens fs @ [Group Round (printed_arguments_tokens args)],
      postfix_segment_ast = (\<lambda>x. expr_node
         (EMethod x label (map (type_path_tree_ast tab) fs) (map argument_ast args) None)),
      postfix_segment_ready = (\<lambda>_ _. True)\<rparr>"

lemma typed_method_segment_valid:
  assumes types: "list_all (type_path_tree_valid tab) fs" and arguments: "list_all (printed_argument_valid tab) args"
    and name: "decl_name name" "symbol tab name = Some label"
  shows "postfix_segment_valid tab (typed_method_segment tab name label fs args)"
  unfolding postfix_segment_valid_def typed_method_segment_def postfix_segment.select_convs
proof (intro conjI allI impI)
  fix n p recv rest
  let ?inside = "printed_arguments_tokens args"
  let ?body = "Group Round ?inside"
  let ?field = "Atom NameTok name"
  let ?ts = "method_type_tokens fs"
  let ?head = "ty_sym ''.'' # ?field # ?ts @ [?body]"
  assume p: "p \<le> postfix_precedence" and bound: "4 * weight ?head + 1 \<le> Suc n"
  have group: "ty_node_count ?body = Suc (weight ?inside)" by (simp add: weight_def)
  have count: "weight ?head = 3 + weight ?ts + weight ?inside" using group by (simp add: ty_sym_def)
  have enough: "4 * weight ?inside + 2 \<le> n" using bound unfolding count by arith
  let ?fuel = "ty_fuel (ty_sym ''.'' # ?field # ?ts @ ?body # rest)"
  have fuel_eq: "ty_fuel us = 2 * Suc (weight us)" for us by (simp add: weight_def ty_fuel_def)
  have fuel: "2 * weight ?ts \<le> ?fuel"
    unfolding fuel_eq by (simp add: ty_sym_def; arith)
  have member: "member_of tab ?field = Some (NamedField label)" using name by simp
  have types_read: "generic_args ?fuel tab (?ts @ ?body # rest) =
     Some (map (type_path_tree_ast tab) fs,?body # rest)"
    by (rule read_method_type_arguments[OF types fuel]; blast)
  from method_suffix_step[OF p member types_read read_printed_arguments[OF arguments enough], of True recv]
  show "read_suffix (Suc n) tab True p recv (?head @ rest) =
       read_suffix n tab True p (expr_node (EMethod recv label (map (type_path_tree_ast tab) fs) (map argument_ast args) None)) rest"
    by (simp only: append_Cons append_Nil append_assoc)
qed simp

lemma scan_method_arguments:
  assumes types: "list_all (type_path_tree_valid tab) fs" and args: "list_all (printed_argument_valid tab) args"
  shows "scans_closed_piece (method_type_steps fs + printed_arguments_steps args)
      (method_type_text fs @ printed_arguments_text args)
      (method_type_tokens fs @ [Group Round (printed_arguments_tokens args)])"
  unfolding scans_closed_piece_def
proof (intro allI)
  fix n :: nat and c :: char and s :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
  let ?body = "printed_arguments_text args"
  let ?args = "printed_arguments_steps args"
  let ?lex = "Group Round (printed_arguments_tokens args)"
  show "lx_scan (method_type_steps fs + ?args + n) ((method_type_text fs @ ?body) @ c # s) a st =
    lx_scan n (c # s) (rev (method_type_tokens fs @ [?lex]) @ a) st"
  proof (cases fs)
    case Nil
    show ?thesis using scans_closed_piece_at[OF scan_printed_arguments[OF args], of n c s a st]
      unfolding Nil by (simp add: method_type_steps_def method_type_tokens_def method_type_text_def)
  next
    case (Cons f more)
    let ?prefix = "path_type_arguments fs"
    let ?tyts = "complete_type_prefix_tokens ?prefix"
    let ?inner = "comma_join (map argument_text args)"
    have groups: "list_all type_prefix_lexes (map type_path_tree_prefix fs)"
      "list_all type_prefix_has_start (map type_path_tree_prefix fs)"
      using types type_path_tree_lexes by (auto simp: list_all_iff)
    have typed: "type_prefix_lexes ?prefix" by (rule turbofish_prefix_lexes[OF groups]; simp add: Cons)
    have sep: "type_prefix_separator (CHR ''('')" "CHR ''('' \<noteq> CHR ''>''"
      by (simp_all add: type_prefix_separator_def)
    have scan: "lx_scan (complete_type_prefix_steps ?prefix + (?args + n))
        (complete_type_prefix_text ?prefix @ ?body @ c # s) a st =
        lx_scan (?args + n) (?body @ c # s) (rev ?tyts @ a) st"
      using scan_complete_type_prefix[OF typed sep, of "?args + n" "?inner @ CHR '')'' # c # s" a st]
      by (simp only: printed_arguments_text_def parens_def enclosure_def append_Cons append_assoc append_Nil)
    show ?thesis using trans[OF scan scans_closed_piece_at[OF scan_printed_arguments[OF args], of n c s "rev ?tyts @ a" st]]
      unfolding method_type_steps_def method_type_tokens_def method_type_text_def
      by (simp add: Cons add.assoc del: lx_scan.simps)
  qed
qed

fun operation_segment where
  "operation_segment tab (ProjectField m) = field_segment tab m"
| "operation_segment tab (ProjectIndex i) = index_segment i"
| "operation_segment tab (CallArguments xs) = call_segment tab xs"
| "operation_segment tab (CallMethod name label ts xs) = typed_method_segment tab name label ts xs"

fun operation_text where
  "operation_text (ProjectField m) = ''.'' @ canonical_member_text m"
| "operation_text (ProjectIndex i) = enclosure ''['' '']'' (argument_text i)"
| "operation_text (CallArguments xs) = printed_arguments_text xs"
| "operation_text (CallMethod name label ts xs) = ''.'' @ name @ method_type_text ts @ printed_arguments_text xs"

fun operation_steps where
  "operation_steps (ProjectField m) = 2"
| "operation_steps (ProjectIndex i) = argument_steps i + 2"
| "operation_steps (CallArguments xs) = printed_arguments_steps xs"
| "operation_steps (CallMethod name label ts xs) = 2 + method_type_steps ts + printed_arguments_steps xs"

fun operation_valid where
  "operation_valid tab (ProjectField m) =
     (case m of WrittenMember name label \<Rightarrow> printed_identifier name \<and> decl_name name \<and> symbol tab name = Some label
      | NumericMember _ \<Rightarrow> True)"
| "operation_valid tab (ProjectIndex i) = printed_argument_valid tab i"
| "operation_valid tab (CallArguments xs) = list_all (printed_argument_valid tab) xs"
| "operation_valid tab (CallMethod name label ts xs) =
    (printed_identifier name \<and> decl_name name \<and> symbol tab name = Some label \<and> list_all (type_path_tree_valid tab) ts \<and> list_all (printed_argument_valid tab) xs)"

lemma operation_segment_valid:
  "operation_valid tab op \<Longrightarrow> postfix_segment_valid tab (operation_segment tab op)"
  by (cases op; auto intro: index_segment_valid field_segment_valid call_segment_valid typed_method_segment_valid)

lemma operation_start:
  obtains c cs where "operation_text op = c # cs" "c = CHR ''.'' \<or> c = CHR ''['' \<or> c = CHR ''(''"
  using that by (cases op; auto simp: printed_arguments_text_def parens_def enclosure_def)

private lemma dot_scanned_before:
  assumes "c \<noteq> CHR ''.''"
  shows "lx_scan (Suc n) (CHR ''.'' # c # rest) a st =
     lx_scan n (c # rest) (ty_sym ''.'' # a) st"
  using assms
  by (cases rest; subst lx_scan.simps;
      simp add: lx_next_def lx_space_def lx_punctuation_def lx_delim_def lx_name_start_def lx_digit_def
           ty_sym_def spelling_view_def Let_def del: lx_scan.simps)

definition postfix_end_char where
  "postfix_end_char c = (c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or>
    c = CHR '']'' \<or> c = CHR ''['' \<or> c = CHR ''('' \<or> c = CHR ''.'')"

private lemma scan_member_text_before:
  assumes valid: "operation_valid tab (ProjectField m)" and terminal: "postfix_end_char c"
  shows "lx_scan (Suc n) (canonical_member_text m @ c # rest) a st =
     lx_scan n (c # rest) (canonical_member_tok m # a) st"
proof -
  have sep: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or>
    c = CHR '','' \<or> c = CHR '':'' \<or> c = CHR '']'' \<or> c = CHR ''['' \<or> c = CHR ''.''"
    using terminal unfolding postfix_end_char_def by blast
  show ?thesis
  proof (cases m)
    case (WrittenMember name label)
    have printed: "printed_identifier name" using valid unfolding WrittenMember by simp
    show ?thesis unfolding WrittenMember canonical_member_text.simps canonical_member_tok.simps
      by (rule scan_identifier_before_postfix[OF printed sep])
  next
    case (NumericMember i)
    show ?thesis unfolding NumericMember canonical_member_text.simps canonical_member_tok.simps
      by (rule scan_decimal_before_postfix[OF sep])
  qed
qed

private lemma operation_member_starts:
  assumes valid: "operation_valid tab (ProjectField m)"
  obtains c cs where "canonical_member_text m = c # cs" "c \<noteq> CHR ''.''"
proof (cases m)
  case (WrittenMember name label)
  have printed: "printed_identifier name" using valid unfolding WrittenMember by simp
  have begins: "lx_starts lx_name_start name"
    using printed by (auto simp: printed_identifier_def simple_identifier_def lx_name_start_def)
  obtain c cs where name: "name = c # cs" and "lx_name_start c" using begins by (cases name; auto)
  then have clear: "c \<noteq> CHR ''.''" by (auto simp: lx_name_start_def)
  have shown: "canonical_member_text m = c # cs" by (simp only: WrittenMember canonical_member_text.simps name)
  show thesis by (rule that[OF shown clear])
next
  case (NumericMember i)
  obtain c cs where chars: "decimal_text (index_value i) = c # cs" and "lx_digit c"
    using decimal_starts_digit[of "index_value i"] by blast
  then have clear: "c \<noteq> CHR ''.''" by (auto simp: lx_digit_def)
  have shown: "canonical_member_text m = c # cs" by (simp only: NumericMember canonical_member_text.simps chars)
  show thesis by (rule that[OF shown clear])
qed

lemma scan_postfix_operation:
  assumes valid: "operation_valid tab op" and terminal: "postfix_end_char c"
  shows "lx_scan (operation_steps op + n) (operation_text op @ c # rest) a st =
    lx_scan n (c # rest) (rev (postfix_segment_tokens (operation_segment tab op)) @ a) st"
proof (cases op)
  case (ProjectField m)
  have field: "operation_valid tab (ProjectField m)" using valid unfolding ProjectField .
  obtain d ds where render: "canonical_member_text m = d # ds" and d: "d \<noteq> CHR ''.''"
    by (rule operation_member_starts[OF field])
  show ?thesis unfolding ProjectField operation_steps.simps operation_text.simps operation_segment.simps field_segment_def
    using scan_member_text_before[OF field terminal, of n rest "ty_sym ''.'' # a" st]
    unfolding render
    by (simp only: numeral_2_eq_2 append_Cons append_Nil append_assoc rev.simps postfix_segment.select_convs
      add_Suc add_0 dot_scanned_before[OF d])
next
  case (ProjectIndex i)
  have index: "scans_as (argument_steps i) (argument_text i) (argument_tokens i)"
    using valid unfolding ProjectIndex by (simp add: printed_argument_valid_def)
  show ?thesis unfolding ProjectIndex operation_steps.simps operation_text.simps operation_segment.simps index_segment_def
    by (simp only: postfix_segment.select_convs scans_closed_piece_at[OF scan_square_closed_piece[OF index]])
next
  case (CallArguments xs)
  have args: "list_all (printed_argument_valid tab) xs" using valid unfolding CallArguments by simp
  show ?thesis unfolding CallArguments operation_steps.simps operation_text.simps operation_segment.simps call_segment_def
    by (simp only: postfix_segment.select_convs scans_closed_piece_at[OF scan_printed_arguments[OF args]])
next
  case (CallMethod name label ts xs)
  from valid[unfolded CallMethod] have printed: "printed_identifier name" and args: "list_all (printed_argument_valid tab) xs"
    by simp_all
  have begins: "lx_starts lx_name_start name"
    using printed by (auto simp: printed_identifier_def simple_identifier_def lx_name_start_def)
  obtain d ds where render: "name = d # ds" and d: "lx_name_start d" using begins by (cases name; auto)
  have d: "d \<noteq> CHR ''.''" using d by (auto simp: lx_name_start_def)
  have types: "list_all (type_path_tree_valid tab) ts" using valid unfolding CallMethod by simp
  let ?rhs = "method_type_text ts @ printed_arguments_text xs"
  let ?tail = "?rhs @ c # rest"
  let ?fuel = "method_type_steps ts + printed_arguments_steps xs + n"
  let ?acc = "Atom NameTok name # ty_sym ''.'' # a"
  obtain b bs where end_name: "?rhs = b # bs" and sep: "b = CHR ''('' \<or> b = CHR '':''"
  proof (cases ts)
    case Nil
    have layout: "?rhs = CHR ''('' # (comma_join (map argument_text xs) @ '')'')"
      unfolding Nil method_type_text_def printed_arguments_text_def
      by (simp add: parens_def enclosure_def)
    show thesis by (rule that[OF layout]; simp)
  next
    case (Cons h more)
    have "method_type_text ts = CHR '':'' # tl (method_type_text ts)"
      using Cons by (simp add: method_type_text_def complete_type_prefix_text_def turbofish_prefix_def Let_def)
    then have layout: "?rhs = CHR '':'' # (tl (method_type_text ts) @ printed_arguments_text xs)"
      by simp
    show thesis by (rule that[OF layout]; simp)
  qed
  have dot: "lx_scan (Suc (Suc ?fuel)) (CHR ''.'' # name @ ?tail) a st =
       lx_scan (Suc ?fuel) (name @ ?tail) (ty_sym ''.'' # a) st"
    unfolding render by (simp only: append_Cons dot_scanned_before[OF d])
  have name: "lx_scan (Suc ?fuel) (name @ ?tail) (ty_sym ''.'' # a) st = lx_scan ?fuel ?tail ?acc st"
    unfolding end_name append_Cons
    by (rule scan_printed_identifier[OF printed]; use sep in blast)
  have tail: "lx_scan ?fuel ?tail ?acc st = lx_scan n (c # rest)
       (rev (method_type_tokens ts @ [Group Round (printed_arguments_tokens xs)]) @ ?acc) st"
    by (rule scans_closed_piece_at[OF scan_method_arguments[OF types args]])
  show ?thesis unfolding CallMethod operation_steps.simps operation_text.simps operation_segment.simps typed_method_segment_def
    using trans[OF dot trans[OF name tail]] by (simp add: add.assoc del: lx_scan.simps)

qed

lemma scan_postfix_program:
  assumes valid: "list_all (operation_valid tab) operations" and terminal: "postfix_end_char c"
  shows "lx_scan (sum_list (map operation_steps operations) + n)
       (concat (map operation_text operations) @ c # rest) a st =
    lx_scan n (c # rest)
       (rev (postfix_chain_tokens (map (operation_segment tab) operations)) @ a) st"
  using valid
proof (induction operations arbitrary: a)
  case Nil
  then show ?case by (simp add: postfix_chain_tokens_def del: lx_scan.simps)
next
  case (Cons op ops)
  have current: "operation_valid tab op" and later: "list_all (operation_valid tab) ops"
    using Cons.prems by simp_all
  let ?s = "concat (map operation_text ops) @ c # rest"
  obtain d ds where all: "?s = d # ds" and boundary: "postfix_end_char d"
  proof (cases ops)
    case Nil
    with that[of c rest] terminal show thesis by simp
  next
    case (Cons x xs)
    obtain d ds where written: "operation_text x = d # ds"
      and d: "d = CHR ''.'' \<or> d = CHR ''['' \<or> d = CHR ''(''" by (rule operation_start)
    have safe: "postfix_end_char d" using d unfolding postfix_end_char_def by blast
    show thesis by (rule that[OF _ safe]; simp add: Cons written)
  qed
  let ?fuel = "sum_list (map operation_steps ops) + n"
  let ?acc = "rev (postfix_segment_tokens (operation_segment tab op)) @ a"
  have head: "lx_scan (operation_steps op + ?fuel) (operation_text op @ ?s) a st =
      lx_scan ?fuel ?s ?acc st"
    unfolding all by (rule scan_postfix_operation[OF current boundary])
  show ?case
    using trans[OF head Cons.IH[OF later, of ?acc]]
    by (simp add: postfix_chain_tokens_def add.assoc del: lx_scan.simps)
qed

definition program_steps where
  "program_steps e ops = binary_steps postfix_precedence e + sum_list (map operation_steps ops)"

definition program_text where
  "program_text e ops = binary_text postfix_precedence e @ concat (map operation_text ops)"

definition program_tokens where
  "program_tokens tab e ops = binary_tokens postfix_precedence e @ postfix_chain_tokens (map (operation_segment tab) ops)"

definition program_ast where
  "program_ast tab e ops = fold (postfix_segment_ast \<circ> operation_segment tab) ops (binary_ast e)"

lemma scan_program_expression:
  assumes base: "binary_tree_valid tab e" and ops: "list_all (operation_valid tab) ops"
  shows "scans_as (program_steps e ops) (program_text e ops) (program_tokens tab e ops)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n c rest a st
  assume stop: "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  show "lx_scan (program_steps e ops + n) (program_text e ops @ c # rest) a st =
      lx_scan n (c # rest) (rev (program_tokens tab e ops) @ a) st"
  proof (cases ops)
    case Nil
    show ?thesis using scans[OF binary_lexes[OF base, of postfix_precedence] stop, of n rest a st]
      by (simp only: Nil program_steps_def program_text_def program_tokens_def postfix_chain_tokens_def
        list.map concat.simps sum_list.Nil append_Nil2 add_0_right)
  next
    case (Cons op more)
    let ?tail = "concat (map operation_text ops) @ c # rest"
    let ?fuel = "sum_list (map operation_steps ops) + n"
    let ?ht = "binary_tokens postfix_precedence e"
    let ?acc = "rev ?ht @ a"
    obtain d ds where first: "operation_text op = d # ds"
      and d: "d = CHR ''.'' \<or> d = CHR ''['' \<or> d = CHR ''(''" by (rule operation_start)
    have tail: "?tail = d # (ds @ concat (map operation_text more) @ c # rest)"
      by (simp only: Cons list.map concat.simps first append_Cons append_assoc)
    have head: "lx_scan (binary_steps postfix_precedence e + ?fuel) (binary_text postfix_precedence e @ ?tail) a st =
      lx_scan ?fuel ?tail ?acc st"
      unfolding tail by (rule scan_binary_receiver[OF base d])
    have terminal: "postfix_end_char c" using stop unfolding postfix_end_char_def by blast
    show ?thesis using trans[OF head scan_postfix_program[OF ops terminal, of n rest ?acc st]]
      unfolding program_steps_def program_text_def program_tokens_def
      by (simp only: rev_append append_assoc add.assoc)
  qed
qed

lemma read_program_expression_before:
  assumes base: "binary_tree_valid tab e" and ops: "list_all (operation_valid tab) ops"
    and nonempty: "ops \<noteq> []"
    and ready: "postfix_chain_ready (binary_ast e) (map (operation_segment tab) ops) rest"
    and stop_at: "stopped_suffix 0 rest"
    and fuel: "4 * weight (program_tokens tab e ops) + 1 \<le> n"
  shows "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
      (program_tokens tab e ops @ rest) =
      Some (program_ast tab e ops,rest)"
proof -
  let ?segments = "map (operation_segment tab) ops"
  let ?tail = "postfix_chain_tokens ?segments"
  let ?head = "binary_tokens postfix_precedence e"
  have edge: "postfix_prefix_boundary (?tail @ rest)"
  proof (cases ops)
    case Nil
    with nonempty show ?thesis by simp
  next
    case (Cons op more)
    show ?thesis
      unfolding Cons postfix_chain_tokens_def list.map concat.simps
      by (cases op; simp add: postfix_prefix_boundary_def field_segment_def index_segment_def
          call_segment_def typed_method_segment_def)
  qed
  have bound: "4 * weight ?head \<le> n" using fuel unfolding program_tokens_def weight_append by arith
  have head: "read_prefix n tab True (?head @ (?tail @ rest)) = Some (binary_ast e,?tail @ rest)"
    by (rule read_binary_receiver[OF base bound edge])
  have valid: "list_all (postfix_segment_valid tab) ?segments"
    using ops by (auto simp: list_all_iff intro: operation_segment_valid)
  have enough: "4 * weight ?tail + 1 \<le> n"
    using fuel unfolding program_tokens_def weight_append by arith
  have stop: "read_suffix n tab True 0 (binary_ast e) (?tail @ rest) = Some (program_ast tab e ops,rest)"
  proof -
    have prec: "0 \<le> postfix_precedence" by simp
    have "fold postfix_segment_ast ?segments (binary_ast e) = program_ast tab e ops"
      by (simp add: program_ast_def fold_map)
    then show ?thesis
      using read_postfix_chain[OF valid ready prec enough]
        stopped_read_suffix[OF stop_at] by simp
  qed
  show ?thesis unfolding program_tokens_def read_statement_expr_def
    using binary_receiver_is_nonblock[OF base, of "?tail @ rest"] head stop
    by (simp only: append_assoc Option.bind.simps prod.case simp_thms if_False)
qed

lemma read_program_expression_tail:
  assumes base: "binary_tree_valid tab e" and ops: "list_all (operation_valid tab) ops"
    and nonempty: "ops \<noteq> []"
    and ready: "postfix_chain_ready (binary_ast e) (map (operation_segment tab) ops) []"
    and fuel: "4 * weight (program_tokens tab e ops) + 2 \<le> n"
  shows "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
      (program_tokens tab e ops) = Some (program_ast tab e ops,[])"
  
proof -
  have budget: "4 * weight (program_tokens tab e ops) + 1 \<le> n" using fuel by arith
  show ?thesis using read_program_expression_before[OF base ops nonempty ready _ budget] by simp
qed

fun direct_call_receiver where
  "direct_call_receiver (Expr (EField _ (NamedField _)) _) = False"
| "direct_call_receiver _ = True"

fun operation_receiver where
  "operation_receiver tab recv (ProjectField member) = canonical_member_valid tab recv member"
| "operation_receiver tab recv (CallArguments args) =
    (direct_call_receiver recv \<and> call_node tab recv (map argument_ast args) = ECall recv [] (map argument_ast args))"
| "operation_receiver tab recv _ = True"

fun projection_receivers where
  "projection_receivers tab recv [] = True"
| "projection_receivers tab recv (op # more) =
      (operation_receiver tab recv op \<and>
       projection_receivers tab (postfix_segment_ast (operation_segment tab op) recv) more)"

lemma call_node_cases:
  "call_node tab lhs args = ECall lhs [] args \<or>
    (\<exists>p ts x. call_node tab lhs args = EIdentity p ts x) \<or>
    (\<exists>p x. call_node tab lhs args = EBoxNew p x) \<or>
    (\<exists>p x. call_node tab lhs args = ERcNew p x)"
  unfolding call_node_def
  by (cases lhs; auto simp: Let_def split: ekind.splits list.splits if_splits)

private lemma method_args_text:
  assumes "list_all (printed_argument_valid tab) args"
  shows "map (expression_text tab 0) (map argument_ast args) = map argument_text args"
  unfolding map_map
  by (rule map_cong[OF refl]; use assms in \<open>auto simp: printed_argument_valid_def list_all_iff\<close>)

lemma operation_printer:
  assumes valid: "operation_valid tab op" and receiver: "operation_receiver tab x op"
    and p: "p \<le> postfix_precedence"
  shows "expression_text tab p (postfix_segment_ast (operation_segment tab op) x) =
      expression_text tab postfix_precedence x @ operation_text op"
proof (cases op)
  case (ProjectField m)
  have print: "member_text tab (canonical_member_ast m) = canonical_member_text m"
    using valid[unfolded ProjectField] by (cases m; simp add: printed_name)
  show ?thesis using p unfolding ProjectField operation_segment.simps field_segment_def
    postfix_segment.select_convs operation_text.simps expr_node_def expression_text.simps expression_kind_text.simps print
    by (simp add: parenthesize_def)
next
  case (ProjectIndex i)
  have i: "expression_text tab 0 (argument_ast i) = argument_text i"
    using valid[unfolded ProjectIndex] by (simp add: printed_argument_valid_def)
  show ?thesis using p unfolding ProjectIndex operation_segment.simps index_segment_def
    postfix_segment.select_convs operation_text.simps expr_node_def expression_text.simps expression_kind_text.simps
    i by (simp add: parenthesize_def)
next
  case (CallArguments xs)
  have good: "direct_call_receiver x" using receiver unfolding CallArguments by simp
  have plain: "call_node tab x (map argument_ast xs) = ECall x [] (map argument_ast xs)"
    using receiver unfolding CallArguments by simp
  have arg: "list_all (printed_argument_valid tab) xs" using valid unfolding CallArguments by simp
  show ?thesis unfolding CallArguments operation_segment.simps call_segment_def postfix_segment.select_convs plain
    using good p by (cases x; auto simp: expr_node_def parenthesize_def turbofish_def
        printed_arguments_text_def method_args_text[OF arg, unfolded map_map] split: ekind.splits member.splits)
next
  case (CallMethod name label ts xs)
  from valid[unfolded CallMethod] have name: "symbol tab name = Some label"
    and args: "list_all (printed_argument_valid tab) xs" and types: "list_all (type_path_tree_valid tab) ts"
    by simp_all
  show ?thesis using p unfolding CallMethod operation_text.simps operation_segment.simps
    typed_method_segment_def postfix_segment.select_convs printed_arguments_text_def expr_node_def
    expression_text.simps expression_kind_text.simps printed_name[OF name] method_args_text[OF args]
    print_method_types[OF types] by (simp add: parenthesize_def)
qed

lemma print_projection_program:
  assumes base: "binary_tree_valid tab e" and ops: "list_all (operation_valid tab) ops"
    and receivers: "projection_receivers tab (binary_ast e) ops" and nonempty: "ops \<noteq> []"
    and precedence: "p \<le> postfix_precedence"
  shows "expression_text tab p (program_ast tab e ops) = program_text e ops"
proof -
  let ?operation = "\<lambda>op. postfix_segment_ast (operation_segment tab op)"
  have print: "expression_text tab p (fold ?operation ys x) =
      expression_text tab (if ys = [] then p else postfix_precedence) x @ concat (map operation_text ys)"
    if "list_all (operation_valid tab) ys" "projection_receivers tab x ys" "p \<le> postfix_precedence" for ys x p
    using that
  proof (induction ys arbitrary: x)
    case Nil
    then show ?case by simp
  next
    case (Cons op more)
    have step: "operation_valid tab op" "operation_receiver tab x op" using Cons.prems by simp_all
    have prec: "(if more = [] then p else postfix_precedence) \<le> postfix_precedence" using Cons.prems(3) by simp
    have tail: "expression_text tab p (fold ?operation more (?operation op x)) =
      expression_text tab (if more = [] then p else postfix_precedence) (?operation op x) @ concat (map operation_text more)"
      by (rule Cons.IH; use Cons.prems in simp_all)
    have middle: "expression_text tab (if more = [] then p else postfix_precedence) (?operation op x) =
      expression_text tab postfix_precedence x @ operation_text op"
      using operation_printer[OF step prec] by (simp only: comp_apply)
    show ?case using tail middle
      by (simp only: fold.simps comp_apply list.map concat.simps append_assoc list.distinct if_False)
  qed
  show ?thesis using print[OF ops receivers precedence] nonempty print_binary[OF base, of postfix_precedence]
    unfolding program_ast_def program_text_def comp_def by simp
qed

lemma operation_step_budget:
  assumes valid: "operation_valid tab op"
  shows "operation_steps op \<le> length (operation_text op)"
proof (cases op)
  case (ProjectField m)
  show ?thesis
  proof (cases m)
    case (WrittenMember name key)
    have "name \<noteq> []" using valid unfolding ProjectField WrittenMember
      by (auto simp: printed_identifier_def simple_identifier_def)
    then show ?thesis unfolding ProjectField WrittenMember by (cases name; simp)
  next
    case (NumericMember i)
    from decimal_starts_digit[of "index_value i"] show ?thesis
      unfolding ProjectField NumericMember by (auto simp del: decimal_text.simps)
  qed
next
  case (ProjectIndex i)
  have "argument_steps i \<le> length (argument_text i)"
    using valid unfolding ProjectIndex by (simp add: printed_argument_valid_def)
  then show ?thesis unfolding ProjectIndex by (simp add: enclosure_def)
next
  case (CallArguments xs)
  show ?thesis unfolding CallArguments operation_steps.simps operation_text.simps
    by (rule printed_arguments_width; use valid[unfolded CallArguments] in simp)
next
  case (CallMethod name label ts xs)
  have args: "list_all (printed_argument_valid tab) xs" and name: "name \<noteq> []"
    and types: "list_all (type_path_tree_valid tab) ts"
    using valid unfolding CallMethod by (auto simp: printed_identifier_def simple_identifier_def)
  show ?thesis using printed_arguments_width[OF args] method_type_width[OF types] name
    unfolding CallMethod by (cases name; simp; arith)
qed

lemma read_program_expression_operand:
  assumes base: "binary_tree_valid tab e" and ops: "list_all (operation_valid tab) ops"
    and nonempty: "ops \<noteq> []"
    and ready: "\<And>rest. operator_boundary 0 rest \<Longrightarrow>
      postfix_chain_ready (binary_ast e) (map (operation_segment tab) ops) rest"
  shows "parses_operand tab 0 (program_tokens tab e ops) (program_ast tab e ops)"
  unfolding parses_operand_def
proof (intro allI impI)
  fix n rest
  assume budget: "4 * weight (program_tokens tab e ops) + 2 \<le> n"
    and ending: "operator_boundary 0 rest"
  obtain k where n: "n = Suc k" using budget by (cases n; auto)
  have stop: "stopped_suffix 0 rest"
    using zero_binding_boundary[OF ending]
    by (auto simp: ty_sym_def assignment_tokens_def read_operator_def operators_code)
  have size: "4 * weight (program_tokens tab e ops) + 1 \<le> k"
    using budget unfolding n by arith
  have parsed: "read_statement_expr (read_prefix k tab True) (read_suffix k tab True 0)
      (program_tokens tab e ops @ rest) = Some (program_ast tab e ops,rest)"
    by (rule read_program_expression_before[OF base ops nonempty ready[OF ending] stop size])
  have start: "\<not> starts_block_expression (program_tokens tab e ops @ rest)"
    unfolding program_tokens_def append_assoc by (rule binary_receiver_is_nonblock[OF base])
  show "read_expr n tab True 0 (program_tokens tab e ops @ rest) = Some (program_ast tab e ops,rest)"
    using parsed unfolding n read_statement_expr_def read_expr.simps(2) by (simp only: start simp_thms if_False)
qed

lemma projection_program_tail_valid:
  assumes base: "binary_tree_valid tab e" and ops: "list_all (operation_valid tab) ops"
    and receivers: "projection_receivers tab (binary_ast e) ops" and nonempty: "ops \<noteq> []"
    and ready: "postfix_chain_ready (binary_ast e) (map (operation_segment tab) ops) []"
  shows "printed_block_valid tab (printed_expression_tail
    (program_ast tab e ops) (program_text e ops) (program_tokens tab e ops) (program_steps e ops))"
proof -
  have prec: "0 \<le> postfix_precedence" by simp
  have limit: "sum_list (map operation_steps ops) \<le> length (concat (map operation_text ops))"
    using ops by (induction ops; auto intro: operation_step_budget add_mono)
  have fuel: "program_steps e ops \<le> length (program_text e ops)"
    using limit binary_fuel[OF base, of postfix_precedence]
    unfolding program_steps_def program_text_def by simp
  obtain c cs where head: "binary_text postfix_precedence e = c # cs" "\<not> lx_space c"
    using binary_start[OF base, of postfix_precedence] by blast
  have begins: "program_text e ops \<noteq> []" "\<not> lx_space (hd (program_text e ops))"
    using head by (simp_all add: program_text_def)
  have tokens: "expression_tail_tokens (program_tokens tab e ops)"
    unfolding program_tokens_def by (rule binary_receiver_tail_tokens[OF base])
  show ?thesis by (rule printed_expression_tail_valid[OF print_projection_program[OF base ops receivers nonempty prec]
    scan_program_expression[OF base ops] fuel begins tokens read_program_expression_tail[OF base ops nonempty ready]])
qed

end

end
