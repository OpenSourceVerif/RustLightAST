theory Roundtrip_Declaration_Header
  imports Roundtrip_Function_Prefix Roundtrip_Bare_Generic_Lexer
begin

context begin

private lemma item_word_start:
  "printed_identifier s \<Longrightarrow> \<exists>c cs. s = c # cs \<and> \<not> lx_space c"
  by (cases s; auto simp: printed_identifier_def simple_identifier_def lx_name_start_def lx_space_def)

definition named_item_text where
  "named_item_text attrs v kw s = function_prefix_text attrs v @ kw @ '' '' @ s"

definition named_item_tokens where
  "named_item_tokens attrs v kw s = function_prefix_tokens attrs v @ [Atom NameTok kw,Atom NameTok s]"

lemma scan_named_item_at_type_separator:
  assumes attrs: "list_all attribute_valid attrs"
    and names: "printed_identifier kw" "printed_identifier s"
    and ending: "type_prefix_separator c"
  shows "lx_scan (function_prefix_steps attrs v + (3 + n)) (named_item_text attrs v kw s @ c # rest) a st =
    lx_scan n (c # rest) (rev (named_item_tokens attrs v kw s) @ a) st"
proof -
  obtain x xs where kw: "kw = x # xs" and x: "\<not> lx_space x" using item_word_start[OF names(1)] by blast
  obtain y ys where name: "s = y # ys" and y: "\<not> lx_space y" using item_word_start[OF names(2)] by blast
  let ?right = "s @ c # rest"
  let ?acc = "rev (function_prefix_tokens attrs v) @ a"
  have prefix: "lx_scan (function_prefix_steps attrs v + (3 + n))
       (function_prefix_text attrs v @ kw @ '' '' @ ?right) a st =
       lx_scan (3 + n) (kw @ '' '' @ ?right) ?acc st"
    using scan_function_prefix[OF attrs x, of v "3+n" "xs @ '' '' @ ?right" a st]
    by (simp only: kw append_Cons append_assoc)
  have space: "CHR '' '' = CHR ''('' \<or> CHR '' '' = CHR '' '' \<or> CHR '' '' = CHR '')'' \<or>
      CHR '' '' = CHR '';'' \<or> CHR '' '' = CHR '','' \<or> CHR '' '' = CHR '':''" by simp
  have counts: "3 + n = Suc (Suc (Suc n))" by simp
  have keyword: "lx_scan (3 + n) (kw @ '' '' @ ?right) ?acc st =
      lx_scan (Suc (Suc n)) (CHR '' '' # ?right) (Atom NameTok kw # ?acc) st"
    using scan_printed_identifier[OF names(1) space, of "Suc (Suc n)" ?right ?acc st]
    by (simp only: counts append_Cons append_Nil)
  have gap: "lx_scan (Suc (Suc n)) (CHR '' '' # ?right) (Atom NameTok kw # ?acc) st =
        lx_scan (Suc n) ?right (Atom NameTok kw # ?acc) st"
    unfolding name by (simp only: append_Cons scan_space[OF y])
  show ?thesis using trans[OF prefix trans[OF keyword trans[OF gap scan_identifier_at_type_separator[OF names(2) ending]]]]
    by (simp only: named_item_text_def named_item_tokens_def append_assoc rev_append rev.simps append_Cons append_Nil)
qed

lemma scan_named_item:
  assumes attrs: "list_all attribute_valid attrs"
    and names: "printed_identifier kw" "printed_identifier s"
    and ending: "c = CHR ''('' \<or> c = CHR '' '' \<or> c = CHR '')'' \<or> c = CHR '';'' \<or> c = CHR '','' \<or> c = CHR '':''"
  shows "lx_scan (function_prefix_steps attrs v + (3 + n)) (named_item_text attrs v kw s @ c # rest) a st =
    lx_scan n (c # rest) (rev (named_item_tokens attrs v kw s) @ a) st"
  by (rule scan_named_item_at_type_separator[OF attrs names]; use ending in \<open>auto simp: type_prefix_separator_def\<close>)

lemma scan_named_generic_item:
  assumes attrs: "list_all attribute_valid attrs"
    and names: "printed_identifier kw" "printed_identifier s"
    and generics: "list_all (bare_generic_valid tab) gs"
    and boundary: "type_prefix_separator c" "c \<noteq> CHR ''>''"
  shows "lx_scan (function_prefix_steps attrs v + (3 + (bare_generic_header_steps gs + n)))
      (named_item_text attrs v kw s @ (bare_generic_header_text gs @ c # rest)) a st =
    lx_scan n (c # rest)
      (rev (bare_generic_header_tokens gs) @ rev (named_item_tokens attrs v kw s) @ a) st"
proof -
  let ?input = "bare_generic_header_text gs @ c # rest"
  let ?acc = "rev (named_item_tokens attrs v kw s) @ a"
  obtain first more where start: "?input = first # more" and edge: "type_prefix_separator first"
    using boundary(1) by (cases gs; auto simp: bare_generic_header_text_def angles_def enclosure_def type_prefix_separator_def)
  have head: "lx_scan (function_prefix_steps attrs v + (3 + (bare_generic_header_steps gs + n)))
      (named_item_text attrs v kw s @ ?input) a st =
      lx_scan (bare_generic_header_steps gs + n) ?input ?acc st"
    unfolding start by (rule scan_named_item_at_type_separator[OF attrs names edge])
  show ?thesis by (rule trans[OF head scan_bare_generic_header[OF generics boundary]])
qed

end

end
