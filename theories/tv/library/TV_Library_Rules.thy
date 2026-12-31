theory TV_Library_Rules
  imports "../../../tools/tv/goals/P4_Boundary" RustLight_TV_Numeric.TV_Numeric_Expr
begin

text \<open>The entry collections decompose the original judgments. The
  other collections contain supporting rules with explicit premises.
  None depends on a corpus entry or a proof about a particular library.\<close>

named_theorems tv_refinement_rules
named_theorems tv_target_rules
named_theorems tv_source_rules
named_theorems tv_representation_rules
named_theorems tv_datatype_rules
named_theorems tv_memory_rules
named_theorems tv_ownership_rules
named_theorems tv_arithmetic_rules
named_theorems tv_induction_rules
named_theorems tv_call_rules
named_theorems tv_family_rules
named_theorems tv_coverage_rules

end
