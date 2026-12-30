theory Roundtrip_Postfix_Calls
  imports Roundtrip_Postfix_Tails
begin

context begin

definition call_argument_tokens where
  "call_argument_tokens xs = join_tokens (ty_sym '','') (map (binary_tokens 0) xs)"

definition call_argument_text where
  "call_argument_text xs = parens (comma_join (map (binary_text 0) xs))"

definition call_argument_steps where
  "call_argument_steps xs = comma_list_steps (binary_steps 0) xs + 2"

lemma read_binary_arguments:
  assumes valid: "list_all (binary_tree_valid tab) xs"
    and fuel: "4 * weight (call_argument_tokens xs) + 2 \<le> n"
  shows "whole (delimited_list (Suc (length (call_argument_tokens xs))) (read_expr n tab True 0))
      (call_argument_tokens xs) = Some (map binary_ast xs)"
proof -
  have bound: "4 * weight (binary_tokens 0 x) + 2 \<le> n" if member: "x \<in> set xs" for x
  proof -
    have "binary_tokens 0 x \<in> set (map (binary_tokens 0) xs)" using member by simp
    from weight_join_contains[OF this, where sep="ty_sym '',''"] have "weight (binary_tokens 0 x) \<le> weight (call_argument_tokens xs)"
      unfolding call_argument_tokens_def .
    with fuel show ?thesis by arith
  qed
  have reads: "parses_operand tab 0 (binary_tokens 0 x) (binary_ast x)" if member: "x \<in> set xs" for x
  proof -
    have tree: "binary_tree_valid tab x" using valid member by (simp add: list_all_iff)
    from binary_parses[OF tree] show ?thesis by (blast intro: expr_from_parts)
  qed
  show ?thesis using delimited_arguments_parse[where trailing=False, OF _ bound reads]
    unfolding call_argument_tokens_def by (simp add: delimited_expr_tokens_def)
qed

private lemma binary_argument_piece:
  assumes valid: "binary_tree_valid tab e"
  shows "piece_valid (binary_steps 0) (binary_text 0) (binary_tokens 0) e"
proof -
  have boundary: "c = CHR '','' \<or> c = CHR '')'' \<Longrightarrow>
    c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''" for c by blast
  have lexed: "lexes_piece (binary_steps 0 e) (binary_text 0 e) (binary_tokens 0 e)"
    unfolding lexes_piece_def by (intro allI impI; rule scans[OF binary_lexes[OF valid] boundary])
  show ?thesis using binary_start[OF valid, of 0] lexed by (simp add: piece_valid_def)
qed

lemma scan_binary_call_arguments:
  assumes valid: "list_all (binary_tree_valid tab) xs"
  shows "scans_closed_piece (call_argument_steps xs) (call_argument_text xs) [Group Round (call_argument_tokens xs)]"
  unfolding scans_closed_piece_def
proof (intro allI)
  fix n :: nat and c :: char and s :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
  let ?cost = "comma_list_steps (binary_steps 0) xs"
  let ?text = "comma_join (map (binary_text 0) xs)"
  let ?ts = "call_argument_tokens xs"
  let ?frame = "(Round,a) # st"
  have pieces: "list_all (piece_valid (binary_steps 0) (binary_text 0) (binary_tokens 0)) xs"
    using valid by (auto simp: list_all_iff intro: binary_argument_piece)
  have body: "lx_scan (?cost + Suc n) (?text @ CHR '')'' # c # s) [] ?frame =
      lx_scan (Suc n) (CHR '')'' # c # s) (rev ?ts) ?frame"
    using scan_comma_list[OF pieces, of "Suc n" "c # s" "[]" ?frame]
    unfolding call_argument_tokens_def by (simp only: append_Nil2)
  have cost: "?cost + 2 + n = Suc (?cost + Suc n)" by simp
  show "lx_scan (call_argument_steps xs + n) (call_argument_text xs @ c # s) a st =
      lx_scan n (c # s) (rev [Group Round ?ts] @ a) st"
    unfolding call_argument_steps_def call_argument_text_def cost parens_def enclosure_def
    by (simp only: append_Cons append_Nil append_assoc scan_open body scan_close rev.simps rev_rev_ident)
qed

lemma binary_argument_steps_bound:
  assumes "list_all (binary_tree_valid tab) xs"
  shows "call_argument_steps xs \<le> length (call_argument_text xs)"
proof -
  have all: "list_all (\<lambda>e. binary_steps 0 e \<le> length (binary_text 0 e)) xs"
    using assms unfolding list_all_iff by (blast intro: binary_fuel)
  show ?thesis
    using comma_list_fuel[OF all] unfolding call_argument_steps_def call_argument_text_def parens_def enclosure_def
    by simp
qed

definition binary_call_tokens where
  "binary_call_tokens e args = binary_tokens postfix_precedence e @ [Group Round (call_argument_tokens args)]"

lemma read_binary_call_before_statement_boundary:
  assumes recv: "binary_tree_valid tab e" and arguments: "list_all (binary_tree_valid tab) args"
    and boundary: "stopped_suffix 0 rest"
    and budget: "4 * weight (binary_call_tokens e args) + 2 \<le> n"
  shows "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
    (binary_call_tokens e args @ rest) = Some (expr_node (call_node tab (binary_ast e) (map binary_ast args)),rest)"
proof -
  let ?head = "binary_tokens postfix_precedence e"
  let ?inside = "call_argument_tokens args"
  let ?tail = "Group Round ?inside # rest"
  let ?ast = "expr_node (call_node tab (binary_ast e) (map binary_ast args))"
  obtain k where n: "n = Suc k" using budget by (cases n; auto)
  have sum: "weight (binary_call_tokens e args) = weight ?head + (1 + weight ?inside)"
  proof -
    have "ty_node_count (Group Round ?inside) = 1 + weight ?inside"
      by (simp add: weight_def)
    then show ?thesis unfolding binary_call_tokens_def weight_append weight_nil_cons by simp
  qed
  have base: "4 * weight ?head \<le> n" and child: "4 * weight ?inside + 2 \<le> k"
    using budget unfolding sum n by arith+
  have edge: "postfix_prefix_boundary ?tail" unfolding postfix_prefix_boundary_def by blast
  have head: "read_prefix n tab True (?head @ ?tail) = Some (binary_ast e,?tail)"
    by (rule read_binary_receiver[OF recv base edge])
  have whole: "whole (delimited_list (Suc (length ?inside)) (read_expr k tab True 0)) ?inside =
       Some (map binary_ast args)"
    by (rule read_binary_arguments[OF arguments child])
  have stop: "read_suffix k tab True 0 ?ast rest = Some (?ast,rest)"
    by (rule stopped_read_suffix[OF boundary])
  have prec: "0 \<le> postfix_precedence" by simp
  show ?thesis unfolding binary_call_tokens_def read_statement_expr_def
    using binary_receiver_is_nonblock[OF recv, of ?tail] head call_suffix_step[OF prec whole, of True "binary_ast e" rest] stop
    by (simp only: Option.bind.simps prod.case simp_thms n if_False append_assoc append_Cons append_Nil)
qed

lemma read_binary_call_as_statement:
  assumes recv: "binary_tree_valid tab e" and arguments: "list_all (binary_tree_valid tab) args"
    and budget: "4 * weight (binary_call_tokens e args) + 2 \<le> n"
  shows "read_statement_expr (read_prefix n tab True) (read_suffix n tab True 0)
    (binary_call_tokens e args) = Some (expr_node (call_node tab (binary_ast e) (map binary_ast args)),[])"
  using read_binary_call_before_statement_boundary[OF recv arguments, of "[]" n] budget by simp

definition binary_call_text where
  "binary_call_text e args = binary_text postfix_precedence e @ call_argument_text args"

definition binary_call_steps where
  "binary_call_steps e args = binary_steps postfix_precedence e + call_argument_steps args"

lemma binary_call_scans:
  assumes recv: "binary_tree_valid tab e" and args: "list_all (binary_tree_valid tab) args"
  shows "scans_as (binary_call_steps e args) (binary_call_text e args) (binary_call_tokens e args)"
  unfolding scans_as_def
proof (intro allI impI)
  fix n c s a st
  assume "c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''"
  let ?head = "binary_text postfix_precedence e"
  let ?hts = "binary_tokens postfix_precedence e"
  let ?steps = "binary_steps postfix_precedence e"
  let ?body = "comma_join (map (binary_text 0) args)"
  let ?tail = "call_argument_text args"
  let ?fuel = "call_argument_steps args"
  have edge: "CHR ''('' = CHR ''.'' \<or> CHR ''('' = CHR ''['' \<or> CHR ''('' = CHR ''(''" by simp
  have head: "lx_scan (?steps + (?fuel + n)) (?head @ ?tail @ c # s) a st =
       lx_scan (?fuel + n) (?tail @ c # s) (rev ?hts @ a) st"
    using scan_binary_receiver[OF recv edge, of "?fuel + n" "?body @ CHR '')'' # c # s" a st]
    unfolding call_argument_text_def parens_def enclosure_def
    by (simp only: append_Cons append_assoc append_Nil)
  have tail: "lx_scan (?fuel + n) (?tail @ c # s) (rev ?hts @ a) st =
       lx_scan n (c # s) (rev [Group Round (call_argument_tokens args)] @ rev ?hts @ a) st"
    by (rule scans_closed_piece_at[OF scan_binary_call_arguments[OF args]])
  show "lx_scan (binary_call_steps e args + n) (binary_call_text e args @ c # s) a st =
      lx_scan n (c # s) (rev (binary_call_tokens e args) @ a) st"
    using trans[OF head tail] unfolding binary_call_steps_def binary_call_text_def binary_call_tokens_def
    by (simp only: add.assoc append_assoc rev_append)
qed

private lemma print_binary_arguments:
  assumes "list_all (binary_tree_valid tab) args"
  shows "parens (comma_join (map (expression_text tab 0) (map binary_ast args))) = call_argument_text args"
proof -
  have rendered: "map (expression_text tab 0) (map binary_ast args) = map (binary_text 0) args"
    unfolding map_map
  proof (rule map_cong[OF refl])
    fix a
    assume member: "a \<in> set args"
    then have "binary_tree_valid tab a" using assms by (simp add: list_all_iff)
    then show "(expression_text tab 0 \<circ> binary_ast) a = binary_text 0 a"
      by (simp add: print_binary)
  qed
  show ?thesis unfolding call_argument_text_def rendered ..
qed

private lemma binary_ast_not_named_field:
  "binary_ast f \<noteq> Expr (EField x (NamedField i)) t"
proof -
  have "infix_ast op l r \<noteq> Expr (EField x (NamedField i)) t" for op l r
  proof (cases op)
    case (OrdinaryInfix b)
    then show ?thesis by (simp add: expr_node_def)
  next
    case (AssignmentInfix opt)
    then show ?thesis by (cases opt; simp add: expr_node_def)
  qed
  then show ?thesis by (cases f; auto simp: expr_node_def)
qed

lemma ordinary_binary_call_print:
  assumes valid: "binary_tree_valid tab e"
    and args: "list_all (binary_tree_valid tab) args"
    and plain: "call_node tab (binary_ast e) (map binary_ast args) = ECall (binary_ast e) [] (map binary_ast args)"
  shows "expression_text tab 0 (expr_node (call_node tab (binary_ast e) (map binary_ast args))) =
      binary_call_text e args"
proof -
  have recv: "(case binary_ast e of Expr (EField _ (NamedField _)) _ \<Rightarrow>
       parens (expression_text tab 0 (binary_ast e))
     | _ \<Rightarrow> expression_text tab postfix_precedence (binary_ast e)) = binary_text postfix_precedence e"
    using print_binary[OF valid, of postfix_precedence] binary_ast_not_named_field[of e]
    by (cases "binary_ast e"; auto split: ekind.splits member.splits)
  show ?thesis unfolding plain binary_call_text_def expr_node_def expression_text.simps expression_kind_text.simps
    using recv print_binary_arguments[OF args] by (simp add: turbofish_def parenthesize_def)
qed


private lemma binary_call_path_has_no_arguments:
  assumes read: "binary_ast e = Expr (EPath p ts) ann"
  shows "ts = []"
proof -
  have "infix_ast op l r \<noteq> Expr (EPath p ts) ann" for op l r
  proof (cases op)
    case (OrdinaryInfix b)
    then show ?thesis by (simp add: expr_node_def)
  next
    case (AssignmentInfix b)
    then show ?thesis by (cases b; simp add: expr_node_def)
  qed
  with read show ?thesis by (cases e; auto simp: expr_node_def)
qed

lemma binary_call_print:
  assumes valid: "binary_tree_valid tab e" and args: "list_all (binary_tree_valid tab) args"
  shows "expression_text tab 0 (expr_node (call_node tab (binary_ast e) (map binary_ast args))) =
      binary_call_text e args"
proof (cases "call_node tab (binary_ast e) (map binary_ast args) = ECall (binary_ast e) [] (map binary_ast args)")
  case True
  then show ?thesis by (rule ordinary_binary_call_print[OF valid args])
next
  case False
  obtain p ann a where e: "binary_ast e = Expr (EPath p []) ann" and as: "args = [a]"
    using False binary_call_path_has_no_arguments[of e]
    unfolding call_node_def
    by (cases "binary_ast e"; cases args; auto simp: Let_def split: ekind.splits list.splits if_splits)
  have path: "path_text tab (written_path p) = binary_text postfix_precedence e"
    using print_binary[OF valid, of postfix_precedence] unfolding e by (simp add: turbofish_def)
  have a: "binary_tree_valid tab a" using args unfolding as by simp
  have arg: "expression_text tab 0 (binary_ast a) = binary_text 0 a"
    by (rule print_binary[OF a])
  show ?thesis
    unfolding binary_call_text_def call_argument_text_def as e call_node_def
    by (simp add: Let_def expr_node_def parenthesize_def turbofish_def comma_join_def path arg split: if_splits)
qed

lemma binary_call_tail_valid:
  assumes recv: "binary_tree_valid tab e" and args: "list_all (binary_tree_valid tab) args"
  shows "printed_block_valid tab (printed_expression_tail
    (expr_node (call_node tab (binary_ast e) (map binary_ast args)))
    (binary_call_text e args) (binary_call_tokens e args) (binary_call_steps e args))"
proof -
  let ?e = "expr_node (call_node tab (binary_ast e) (map binary_ast args))"
  have size: "binary_call_steps e args \<le> length (binary_call_text e args)"
    using binary_argument_steps_bound[OF args] binary_fuel[OF recv, of postfix_precedence]
    unfolding binary_call_steps_def binary_call_text_def by simp
  obtain c cs where head: "binary_text postfix_precedence e = c # cs" "\<not> lx_space c"
    using binary_start[OF recv, of postfix_precedence] by blast
  have begins: "binary_call_text e args \<noteq> []" "\<not> lx_space (hd (binary_call_text e args))"
    using head by (simp_all add: binary_call_text_def)
  have tokens: "expression_tail_tokens (binary_call_tokens e args)"
    unfolding binary_call_tokens_def by (rule binary_receiver_tail_tokens[OF recv])
  show "printed_block_valid tab (printed_expression_tail ?e (binary_call_text e args)
      (binary_call_tokens e args) (binary_call_steps e args))"
    by (rule printed_expression_tail_valid[OF binary_call_print[OF recv args]
          binary_call_scans[OF recv args] size begins tokens read_binary_call_as_statement[OF recv args]])
qed

end

end
