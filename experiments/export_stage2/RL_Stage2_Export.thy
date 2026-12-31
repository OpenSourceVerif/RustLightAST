theory RL_Stage2_Export
  imports "RustLight_Syntax_Tests.RL_Syntax_Test" "RustLight_Export_Common.RustLight_Export_Setup"
begin

definition syntax_gate_holds :: bool where
  "syntax_gate_holds =
    (wf_mono_crate max_u32_crate \<and> wf_mono_crate flag_crate \<and>
     \<not> wf_mono_crate (sample_body (bare (ELoop (Body [] None)))))"

definition traversal_holds :: bool where
  "traversal_holds =
    (let e = bare (EBlock (Body [SLet (binding 6) None (Some (var 7))]
                           (Some (bare (EBoxNew None (var 6))))));
         rewritten = map_expr id e
     in free_vars rewritten = [Raw 7] \<and>
        fold_expr (\<lambda>_ ns. Suc (sum_list ns)) rewritten = 4)"

code_printing code_module RustLight_Assertions \<rightharpoonup> (Rust) \<open>
#[cfg(test)]
mod tests {
    use crate::RustLight::{syntax_gate_holds, traversal_holds};

    #[test]
    fn syntax_gate_accepts_examples_and_rejects_a_loop() {
        assert!(syntax_gate_holds());
    }

    #[test]
    fn traversal_respects_the_scope_of_a_local_binding() {
        assert!(traversal_holds());
    }
}
\<close>

export_code wf_mono_crate map_expr fold_expr free_vars intern lookup_symbol spelling
  syntax_gate_holds traversal_holds in Rust module_name RustLight

end
