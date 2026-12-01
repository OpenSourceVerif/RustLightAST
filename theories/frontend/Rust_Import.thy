theory Rust_Import
  imports Parser Printer
  keywords "rust_import" :: thy_decl
begin

text \<open>
  Import a module or the modules of a Rust source directory as a named
  \<^typ>\<open>crate\<close> value. The command evaluates the executable RustLight
  parser and fails if any source module is outside its grammar.
\<close>

ML_file "rust_import.ML"

end
