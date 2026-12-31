theory TV_Static
  imports TV_Links
begin

ML \<open>
structure TV_Static =
struct
val inspect = @{code tv_inspect_file}
val check = @{computation_check terms: "0 :: integer" int_of_integer integer_of_int Code_Numeral.Pos Code_Numeral.Neg Trueprop tv_links build_genv
   "word_of_int :: int \<Rightarrow> 8 word" "word_of_int :: int \<Rightarrow> 64 word"
   "0 :: int" "1 :: int" "2 :: int" "3 :: int" "-1 :: int" "-2 :: int"
   "0 :: nat" "1 :: nat" "2 :: nat" "3 :: nat" Suc
   datatypes: "num"
   "char list list \<times> ast_index list \<times> ast_index list \<times> (ast_index \<times> ty) list \<times> (pat \<times> ty) list \<times> blk"
   "(char list list \<times>  ast_index list \<times>  ast_index list \<times>  (ast_index \<times> ty) list \<times>  (pat \<times> ty) list \<times> blk) list"
   "lint_settings list"
   "item list option"
   "use_tree list"
   "fn_sig list"
   "(ast_index \<times> RL_Syntax.fields) list"
   "(vis \<times> ast_index \<times> ty) list"
   "(vis \<times> ty) list"
   "delim"
   "lex_kind"
   "lexeme list"
   "macro_item"
   "arm list"
   "(pat option \<times> expr) list"
   "(pat \<times> ty option) list"
   "macro_string_literal option"
   "bop"
   "uop"
   "member"
   "(ast_index \<times> expr) list"
   "expr list"
   "ekind"
   "expr option"
   "stmt list"
   "lt list"
   "wpred list"
   "range_k"
   "lit option"
   "(ast_index \<times> pat) list"
   "pat list option"
   "int_ty option"
   "RL_Ident.ident"
   "container_kind"
   "ast_index list option"
   "path_ref"
   "mut"
   "lt option"
   "ty list"
   "bound list"
   "gparam list"
   "byte list option"
   "bool"
   "lint_path list"
   "derive list"
   "attr list"
   "fn_decl"
   "module list"
   "byte list list"
   "symtab"
   "crate"}
end
\<close>

end
