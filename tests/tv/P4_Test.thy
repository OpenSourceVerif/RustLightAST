theory P4_Test
  imports "../../tools/tv/goals/P4_Contract"
begin

text \<open>Reject out-of-range machine payloads without narrowing the HOL domain.\<close>
lemma machine_overflow:
  "\<not> p4_machine U128 s F (VInt U128 (high_int U128 + 1))"
  by (simp add: p4_machine_def p4_atom_def)

lemma full_domain:
  "fn_domain (p4_spec ds ins result out) (Suc (2^128) :: nat)"
  by (simp add: p4_spec_def interface_def)

lemma wrapped_nat:
  "\<not> p4_big True s {} (VBigInt (-1))"
  "p4_big False s {} (VBigInt (-1))"
  by (simp_all add: p4_big_def p4_atom_def)

lemma stack_leak:
  "\<not> p4_frame W empty_memory H (empty_memory\<lparr>stack_slots := [StackValue VUnit]\<rparr>)"
proof -
  have "[StackValue VUnit] \<noteq> replicate n StackDead" for n by (cases n) auto
  then show ?thesis by (simp add: p4_frame_def empty_memory_def)
qed

lemma heap_leak:
  "\<not> p4_frame W empty_memory {} (empty_memory\<lparr>heap_cells := [BoxValue VUnit]\<rparr>)"
  by (auto simp: p4_frame_def empty_memory_def)

lemma shared_loans:
  "compatible (shared_places {p}) (shared_places {p})"
  "\<not> compatible (own_places {p}) (shared_places {p})"
  by (simp_all add: compatible_def exclusive_def dependencies_def separated_def)

lemma no_shared_write:
  assumes "p4_frame W s H t" "p \<in> shared W"
  shows "observes t p = observes s p"
  using assms by (auto simp: p4_frame_def agrees_on_def)

lemma shared_argument:
  assumes "observes s p = ResVal (VBool True)"
  shows "p4_arg True p4_bool s (VRef Shared p) (shared_places {p})"
    "\<not> p4_arg True p4_bool s (VRef Mut p) W"
  using assms by (auto simp: p4_arg_def p4_bool_def p4_atom_def separated_def)

lemma nullary_scope:
  "p4_calls [] [] s" "\<not> p4_calls [] [v] s"
  by (simp_all add: p4_calls_def resource_ok_def exclusive_def dependencies_def separated_def)

end
