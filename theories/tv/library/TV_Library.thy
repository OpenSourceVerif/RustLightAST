theory TV_Library
  imports TV_Structural TV_Families RustLight_TV.TV_Call_Rules RustLight_TV.TV_Operations
begin

text \<open>Reuse previously checked facts in the same collections as
  the rules for the two public interface forms. No global simp changes.\<close>

lemmas [tv_memory_rules] = wf_frame wf_rel_facts resource_frame resource_join
  cleanup_keeps_resource return_resources
lemmas [tv_ownership_rules] = resume_owner rejoin_caller release_shared take_box
  transfer_param clone_box_with
lemmas [tv_representation_rules] = peano_layout.rep_wf peano_layout.rep_exact peano_layout.rep_frame
lemmas [tv_ownership_rules] = peano_layout.release_exact peano_layout.drop_exact peano_layout.clone_exact
lemmas [tv_call_rules] = exec_bind exec_shift tv_direct_call tv_direct_spec

end
