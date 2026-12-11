theory Subtraction_Roundtrip
  imports Subtraction_Lexer_Proof RustLight_Syntax.Parser RustLight_Syntax.Printer
begin

text \<open>Depth counts the subtraction nodes on the longest path to a digit.\<close>
fun subtraction_trees :: "nat \<Rightarrow> fragment list" where
  "subtraction_trees 0 = [ZeroDigit, OneDigit]"
| "subtraction_trees (Suc n) = (let ts = subtraction_trees n in
     [ZeroDigit, OneDigit] @ concat (map (\<lambda>l. map (Difference l) ts) ts))"

theorem subtraction_roundtrip_depth_two:
  assumes tree: "q \<in> set (subtraction_trees 2)"
      and tokens: "lex_text (source_chars src) = Some (function_tokens q)"
      and parsed: "parse_module initial_symtab src = Some (tab, m)"
  shows "\<exists>tab'. parse_module tab (print_module tab m) = Some (tab', m)"
proof -
  let ?works = "\<lambda>q. case parse_module initial_symtab (file_bytes q) of
     None \<Rightarrow> False | Some (t, md) \<Rightarrow>
       map_option snd (parse_module t (print_module t md)) = Some md"
  have all: "list_all ?works (subtraction_trees 2)" by eval
  have same: "parse_module initial_symtab (file_bytes q) = Some (tab, m)"
    using parsed by (simp add: parse_module_def parse_text_def lex_file_bytes tokens)
  have "?works q" using all tree by (simp add: list_all_iff)
  then show ?thesis using same
    by (cases "parse_module tab (print_module tab m)") auto
qed

end
