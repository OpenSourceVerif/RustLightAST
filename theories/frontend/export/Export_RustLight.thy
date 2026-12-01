theory Export_RustLight
  imports "RustLight_Syntax.Parser" "RustLight_Syntax.Printer" Rust_Bytes
begin

definition frontend_byte :: "nat \<Rightarrow> byte" where
  "frontend_byte = word_of_nat"

definition frontend_byte_value :: "byte \<Rightarrow> nat" where
  "frontend_byte_value = unat"

export_code initial_symtab parse_text parse_module parse_crate print_module print_crate
  free_vars map_expr fold_expr wf_mono_crate
  frontend_byte frontend_byte_value spelling SYM_CLONE
  in Rust module_name RustLight

end
