theory Rust_Import
  imports Parser Printer
  keywords "rust_import" :: thy_decl
begin

text \<open>
  Import a module or the modules of a Rust source directory as a named
  \<^typ>\<open>crate\<close> value. The command evaluates the executable RustLight
  parser and fails if any source module is outside its grammar.
\<close>

text \<open>Compile the parser once and pass source octets directly to it. This
  avoids compiling a new HOL list literal for every byte in a crate.\<close>

definition import_octets :: "integer list \<Rightarrow> byte list" where
  "import_octets xs = map (\<lambda>i. Byte (word_of_int (int_of_integer i))) xs"

definition import_term :: "(integer list list \<times> integer list) list \<Rightarrow> Code_Evaluation.term option" where
  "import_term sources = map_option Code_Evaluation.term_of (parse_crate
     (map (map_prod (map import_octets) import_octets) sources))"

ML_file "rust_import.ML"

end
