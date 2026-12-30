theory Roundtrip_Expression_Path_Images
  imports Roundtrip_Expression_Suffixes Roundtrip_Source_Generic_Path_Values
begin

context begin

lemma path_expression_front:
  assumes p: "plain_path_valid tab p"
  shows "expression_front q e (plain_type_text p @ chars) (plain_type_tokens p @ tokens)"
proof (cases p)
  case (PlainRelative ns)
  obtain s i tail where ns: "ns = (s,i) # tail" using p unfolding PlainRelative by (cases ns; auto)
  have id: "printed_identifier s" "ty_ident s" using p unfolding PlainRelative ns
    by (simp_all add: written_path_names_def)
  obtain c cs where word: "s = c # cs" and safe: "c \<noteq> CHR ''=''" "c \<noteq> CHR ''>''" "c \<noteq> CHR ''&''"
    using id(1) by (cases s; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def)
  have s: "s \<noteq> ''mut''" "s \<noteq> ''if''" "s \<noteq> ''match''" "s \<noteq> ''while''" "s \<noteq> ''loop''"
    "s \<noteq> ''let''" "s \<noteq> ''return''" "s \<noteq> ''break''" "s \<noteq> ''continue''" "s \<noteq> ''fn''"
    using id(2) by (auto simp: ty_ident_def)
  show ?thesis using safe s unfolding PlainRelative ns
    by (cases tail; auto simp: word expression_front_def expression_tail_tokens_def token_name_def ty_sym_def)
next
  case (PlainAbsolute root ns)
  then show ?thesis by (simp add: expression_front_def expression_tail_tokens_def token_name_def ty_sym_def)
qed

lemma expression_image_generic_path:
  assumes p: "plain_path_valid tab p" and fs: "list_all (type_path_tree_valid tab) fs" "fs \<noteq> []"
    and m: "generic_path_member_valid tab m"
  shows "expression_image tab (generic_path_value_ast tab p fs m)"
proof -
  let ?ts = "generic_path_value_tokens p fs m"
  let ?e = "generic_path_value_ast tab p fs m"
  let ?xs = "generic_path_value_text p fs m"
  have scan: "scanned_expression tab ?xs ?ts"
    using generic_path_value_scans[OF p fs m] generic_path_value_width[OF p fs(1), of m]
      generic_path_value_starts[OF p, of fs m] generic_path_value_names[OF p fs(1) m]
      generic_path_value_no_semicolon[OF fs(2), of p m]
    unfolding scanned_expression_def by (cases ?xs; auto)
  have receiver: "receiver_scan ?xs ?ts"
    unfolding receiver_scan_def
    by (intro exI[of _ "generic_path_value_steps p fs m"] conjI allI impI;
      (rule generic_path_value_width[OF p fs(1)] | rule scan_generic_path_at[OF p fs m]; assumption))
  have arrow: "ty_sym ''=>'' \<notin> set ?ts" by (rule generic_path_value_no_marker[OF fs(2)]; simp)
  have front: "expression_front q ?e ?xs ?ts" for q
    unfolding generic_path_value_text_def generic_path_value_tokens_def append_assoc by (rule path_expression_front[OF p])
  have nonempty: "?ts \<noteq> []" using generic_path_value_token_head[OF p, of fs m] unfolding expression_tail_tokens_def by blast
  have read: "reads_to_suffix tab q ?ts ?e" for q
  proof (rule prefix_reads_to_suffix)
    fix k rest
    assume budget: "4 * weight ?ts \<le> k" and edge: "continuation_allowed q ?e rest"
    have positive: "0 < weight ?ts" using nonempty by (cases ?ts; simp; case_tac a; simp)
    obtain n where k: "k = Suc n" using budget positive by (cases k; auto)
    show "read_prefix k tab True (?ts @ rest) = Some (?e,rest)"
      unfolding k by (rule read_generic_path_value_at[OF p fs m expression_prefix_boundary_atomic[OF continuation_prefix_boundary[OF edge]]])
  qed
  show ?thesis unfolding expression_image_def generic_path_value_print[OF p fs m] expression_piece_def
    using scan front generic_path_argument_end[of p fs m] arrow receiver read by blast
qed

end

end
