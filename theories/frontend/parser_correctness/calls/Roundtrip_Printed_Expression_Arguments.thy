theory Roundtrip_Printed_Expression_Arguments
  imports Roundtrip_Postfix_Calls
begin

record printed_argument =
  argument_ast :: expr
  argument_text :: string
  argument_tokens :: "lexeme list"
  argument_steps :: nat

hide_const (open) printed_argument.fields printed_argument.more

context begin

definition printed_argument_valid :: "symtab \<Rightarrow> printed_argument \<Rightarrow> bool" where
  "printed_argument_valid tab f =
    (expression_text tab 0 (argument_ast f) = argument_text f \<and>
     argument_tokens f \<noteq> [] \<and> argument_text f \<noteq> [] \<and> \<not> lx_space (hd (argument_text f)) \<and>
     argument_steps f \<le> length (argument_text f) \<and>
     scans_as (argument_steps f) (argument_text f) (argument_tokens f) \<and>
     parses_operand tab 0 (argument_tokens f) (argument_ast f))"

lemma zero_binding_boundary:
  "operator_boundary 0 rest \<Longrightarrow>
    rest = [] \<or> (\<exists>tail. rest = ty_sym '';'' # tail \<or> rest = ty_sym '','' # tail)"
  by (cases rest; auto simp: ty_sym_def split: lexeme.splits lex_kind.splits)


definition binary_argument where
  "binary_argument v = \<lparr>argument_ast = binary_ast v, argument_text = binary_text 0 v,
    argument_tokens = binary_tokens 0 v, argument_steps = binary_steps 0 v\<rparr>"

lemma binary_argument_valid:
  assumes valid: "binary_tree_valid tab v"
  shows "printed_argument_valid tab (binary_argument v)"
proof -
  have "parses_operand tab 0 (binary_tokens 0 v) (binary_ast v)"
    using binary_parses[OF valid] by (blast intro: expr_from_parts)
  with binary_start[OF valid, of 0] show ?thesis
    unfolding binary_argument_def printed_argument_valid_def printed_argument.select_convs
    by (auto simp: print_binary[OF valid] binary_fuel[OF valid] binary_lexes[OF valid])
qed

definition printed_arguments_tokens where
  "printed_arguments_tokens fs = join_tokens (ty_sym '','') (map argument_tokens fs)"

definition printed_arguments_text where
  "printed_arguments_text fs = parens (comma_join (map argument_text fs))"

definition printed_arguments_steps where
  "printed_arguments_steps fs = comma_list_steps argument_steps fs + 2"

lemma read_printed_arguments:
  assumes valid: "list_all (printed_argument_valid tab) fs"
    and fuel: "4 * weight (printed_arguments_tokens fs) + 2 \<le> n"
  shows "whole (delimited_list (Suc (length (printed_arguments_tokens fs))) (read_expr n tab True 0))
      (printed_arguments_tokens fs) = Some (map argument_ast fs)"
proof -
  have bound: "4 * weight (argument_tokens f) + 2 \<le> n" if member: "f \<in> set fs" for f
  proof -
    have "argument_tokens f \<in> set (map argument_tokens fs)" using member by simp
    from weight_join_contains[OF this, where sep="ty_sym '',''"]
    have "weight (argument_tokens f) \<le> weight (printed_arguments_tokens fs)"
      unfolding printed_arguments_tokens_def .
    with fuel show ?thesis by arith
  qed
  have reads: "parses_operand tab 0 (argument_tokens f) (argument_ast f)" if member: "f \<in> set fs" for f
    using valid member unfolding list_all_iff printed_argument_valid_def by blast
  have nonempty: "argument_tokens f \<noteq> []" if "f \<in> set fs" for f
    using valid that unfolding list_all_iff printed_argument_valid_def by blast
  show ?thesis
    using delimited_arguments_parse[where trailing=False and children=fs and ast=argument_ast, OF nonempty bound reads]
    unfolding printed_arguments_tokens_def by (simp add: delimited_expr_tokens_def)
qed

private lemma printed_argument_piece:
  assumes valid: "printed_argument_valid tab f"
  shows "piece_valid argument_steps argument_text argument_tokens f"
proof -
  have rendered: "scans_as (argument_steps f) (argument_text f) (argument_tokens f)" "argument_text f \<noteq> []"
    "\<not> lx_space (hd (argument_text f))" using valid unfolding printed_argument_valid_def by simp_all
  have boundary: "c = CHR '','' \<or> c = CHR '')'' \<Longrightarrow>
    c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '']''" for c by blast
  have lexed: "lexes_piece (argument_steps f) (argument_text f) (argument_tokens f)"
    unfolding lexes_piece_def by (intro allI impI; rule scans[OF rendered(1) boundary])
  show ?thesis using rendered(2,3) lexed by (cases "argument_text f"; simp add: piece_valid_def)
qed

lemma scan_printed_arguments:
  assumes valid: "list_all (printed_argument_valid tab) fs"
  shows "scans_closed_piece (printed_arguments_steps fs) (printed_arguments_text fs) [Group Round (printed_arguments_tokens fs)]"
  unfolding scans_closed_piece_def
proof (intro allI)
  fix n :: nat and c :: char and s :: string and a :: "lexeme list" and st :: "(delim \<times> lexeme list) list"
  let ?cost = "comma_list_steps argument_steps fs"
  let ?text = "comma_join (map argument_text fs)"
  let ?ts = "printed_arguments_tokens fs"
  let ?frame = "(Round,a) # st"
  have pieces: "list_all (piece_valid argument_steps argument_text argument_tokens) fs"
    using valid by (auto simp: list_all_iff intro: printed_argument_piece)
  have body: "lx_scan (?cost + Suc n) (?text @ CHR '')'' # c # s) [] ?frame =
      lx_scan (Suc n) (CHR '')'' # c # s) (rev ?ts) ?frame"
    using scan_comma_list[OF pieces, of "Suc n" "c # s" "[]" ?frame]
    unfolding printed_arguments_tokens_def by (simp only: append_Nil2)
  have cost: "?cost + 2 + n = Suc (?cost + Suc n)" by simp
  show "lx_scan (printed_arguments_steps fs + n) (printed_arguments_text fs @ c # s) a st =
      lx_scan n (c # s) (rev [Group Round ?ts] @ a) st"
    unfolding printed_arguments_steps_def printed_arguments_text_def cost parens_def enclosure_def
    by (simp only: append_Cons append_Nil append_assoc scan_open body scan_close rev.simps rev_rev_ident)
qed

lemma printed_arguments_width:
  assumes "list_all (printed_argument_valid tab) fs"
  shows "printed_arguments_steps fs \<le> length (printed_arguments_text fs)"
proof -
  have all: "list_all (\<lambda>f. argument_steps f \<le> length (argument_text f)) fs"
    using assms unfolding list_all_iff printed_argument_valid_def by blast
  show ?thesis using comma_list_fuel[OF all]
    unfolding printed_arguments_steps_def printed_arguments_text_def parens_def enclosure_def by simp
qed

lemma printed_arguments_names:
  assumes "list_all (\<lambda>f. printed_token_names_known tab (argument_tokens f)) fs"
  shows "printed_token_names_known tab (printed_arguments_tokens fs)"
  using assms unfolding printed_arguments_tokens_def
  by (induction fs; simp add: printed_token_names_known_def list_all_append ty_sym_def)

end

end
