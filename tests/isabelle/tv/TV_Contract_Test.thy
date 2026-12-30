theory TV_Contract_Test
  imports TV_Write_Test "RustLight_TV.TV_Operations" "RustLight_TV.TV_Resources"
begin

text \<open>Use the three concrete theorems to obtain explicit, quantifier-free
  observations under numeric and memory assumptions only.\<close>

lemma inc_concrete:
  assumes "0 \<le> a" "a < high_int U32"
  obtains t where
    "exec (\<lambda>k. eval_call k entry_env [entry_id ''inc''] [VInt U32 a]) s (VInt U32 (a + 1)) t"
    "heap_cells t = heap_cells s" "stack_agrees_on {..<length (stack_slots s)} s t"
proof -
  have ref: "fn_refinement entry_env [entry_id ''inc''] successor (value_spec succ_domain)"
    using inc_validated unfolding validates_entry_def by blast
  have pre: "fn_pre (value_spec succ_domain) a [VInt U32 a] s"
    using assms by (simp add: fn_pre_def value_spec_def)
  from fn_refinementD[OF ref pre] that show thesis
    unfolding reaches_def fn_post_def value_spec_def successor_def caller_frame_def by auto
qed

lemma bump_concrete:
  assumes "0 \<le> a" "a < high_int U32" "i < length (stack_slots s)" "stack_slots s ! i = StackValue (VInt U32 a)"
  obtains t where
    "exec (\<lambda>k. eval_call k entry_env [entry_id ''bump''] [VRef Mut (Place (StackSlot i) [])]) s VUnit t"
    "stack_slots t ! i = StackValue (VInt U32 (a+1))" "i < length (stack_slots t)"
    "heap_cells t = heap_cells s" "stack_agrees_on ({..<length (stack_slots s)} - {i}) s t"
proof -
  have ref: "fn_refinement entry_env [entry_id ''bump''] successor (stack_spec succ_domain)"
    using bump_validated unfolding validates_entry_def by blast
  have pre: "fn_pre (stack_spec succ_domain) a [VRef Mut (Place (StackSlot i) [])] s"
    using assms by (simp add: fn_pre_def stack_spec_def observes_slot)
  from fn_refinementD[OF ref pre] that show thesis
    unfolding reaches_def fn_post_def stack_spec_def successor_def caller_frame_def
    by (auto simp: observes_slot)
qed

lemma count_concrete:
  assumes "0 \<le> a" "a \<le> high_int U32"
  obtains t where
    "exec (\<lambda>k. eval_call k entry_env [entry_id ''count''] [VInt U32 a]) s (VInt U32 1) t"
    "heap_cells t = heap_cells s" "stack_agrees_on {..<length (stack_slots s)} s t"
proof -
  have ref: "fn_refinement entry_env [entry_id ''count''] (\<lambda>_. 1) (value_spec u32_domain)"
    using count_validated unfolding validates_entry_def by blast
  have pre: "fn_pre (value_spec u32_domain) a [VInt U32 a] s"
    using assms by (simp add: fn_pre_def value_spec_def)
  from fn_refinementD[OF ref pre] that show thesis
    unfolding reaches_def fn_post_def value_spec_def caller_frame_def by auto
qed

text \<open>Independent checks on the quantification of the public interface.\<close>

lemma conditional_rule_vacuous:
  "fn_refinement ge p f ((value_spec succ_domain)\<lparr>input_rel := (\<lambda>_ _ _. False)\<rparr>)"
  by (simp add: fn_refinement_def fn_pre_def)

lemma both_empty_pass:
  "validates_entry ge p (\<lambda>_ _. False) f ((value_spec succ_domain)\<lparr>input_rel := (\<lambda>_ _ _. False)\<rparr>)"
  by (simp add: validates_entry_def target_covered_def conditional_rule_vacuous)

definition unchecked_output where
  "unchecked_output = (value_spec succ_domain)\<lparr>output_rel := (\<lambda>_ _ _ _ _. True)\<rparr>"

lemma erased_post_still_covers:
  "target_covered (value_calls succ_domain) unchecked_output"
  "source_covered (value_calls succ_domain) unchecked_output"
  using value_coverage[of succ_domain]
  by (simp_all add: unchecked_output_def target_covered_def source_covered_def fn_pre_def)

lemma erased_post_allows_wrong_function:
  "validates_entry entry_env [entry_id ''inc''] (value_calls succ_domain) id unchecked_output"
proof (rule validates_entryI[OF erased_post_still_covers(1)], rule fn_refinementI)
  fix a vs s
  assume "fn_domain unchecked_output a" and "input_rel unchecked_output a vs s"
  then have pre: "fn_pre (value_spec succ_domain) a vs s" by (simp add: fn_pre_def unchecked_output_def)
  have ref: "fn_refinement entry_env [entry_id ''inc''] successor (value_spec succ_domain)"
    using inc_validated unfolding validates_entry_def by blast
  show "tv_call_at entry_env [entry_id ''inc''] vs s (fn_post unchecked_output a (id a) vs s)"
    by (rule reaches_weaken[OF fn_refinementD[OF ref pre]]) (simp add: unchecked_output_def fn_post_def)
qed

text \<open>The stack-only proof does not cover heap-resident references.\<close>
lemma heap_out_of_scope:
  "\<not> stack_calls succ_domain [VRef Mut (Place (HeapCell 0) [])]
       (empty_memory\<lparr>heap_cells := [BoxValue (VInt U32 7)]\<rparr>)"
  by (simp add: stack_calls_def)

section \<open>An auxiliary relation must imply the fixed observation\<close>

lemma reject_erased_certificate:
  "\<not> implements_spec g unchecked_output successor (value_spec succ_domain)"
proof
  assume link: "implements_spec g unchecked_output successor (value_spec succ_domain)"
  have pre: "fn_pre (value_spec succ_domain) 0 [uint 0] empty_memory"
    by (simp add: fn_pre_def value_spec_def high_int_def low_int_def signed_ty_def)
  obtain y where post: "\<And>v t. fn_post unchecked_output y (g y) [uint 0] empty_memory v t \<Longrightarrow>
        fn_post (value_spec succ_domain) 0 (successor 0) [uint 0] empty_memory v t"
    using link pre unfolding implements_spec_def by blast
  from post[of VUnit empty_memory] show False
    by (simp add: fn_post_def unchecked_output_def value_spec_def caller_frame_def)
qed

lemma reject_vacuous_certificate:
  "\<not> implements_spec g ((value_spec succ_domain)\<lparr>input_rel := (\<lambda>_ _ _. False)\<rparr>)
       successor (value_spec succ_domain)"
  unfolding implements_spec_def
  apply (rule notI, drule spec[where x=0], drule spec[where x="[uint 0]"], drule spec[where x=empty_memory])
  by (simp add: fn_pre_def value_spec_def high_int_def low_int_def signed_ty_def)

lemma certify_alternative_successor:
  "implements_spec (\<lambda>n. 1+n) (value_spec succ_domain) successor (value_spec succ_domain)"
  unfolding implements_spec_def successor_def
  apply (intro allI impI)
  subgoal for x vs s by (rule exI[of _ x]) (simp add: add.commute)
  done

section \<open>Non-vacuous place, sharing, and allocation checks\<close>

lemma stack_is_strictly_smaller:
  "place_calls succ_domain [VRef Mut (heap_root 0)]
       (empty_memory\<lparr>heap_cells := [BoxValue (uint 7)]\<rparr>)"
  by (auto simp: place_calls_iff observes_read[symmetric] observes_heap_root strong_count_def
       high_int_def low_int_def signed_ty_def)

lemma heap_unchanged_is_insufficient:
  defines "s \<equiv> empty_memory\<lparr>stack_slots := [StackValue (VBool True)]\<rparr>"
    and "t \<equiv> empty_memory\<lparr>stack_slots := [StackValue (VBool False)]\<rparr>"
  shows "heap_cells t = heap_cells s \<and> mem_extends s t \<and>
    rel_shared_ref rel_bool s {slot 0} (VRef Shared (slot 0)) True \<and>
    \<not> rel_shared_ref rel_bool t {slot 0} (VRef Shared (slot 0)) True"
  by (simp add: s_def t_def mem_extends_def ref_iff observed_value)

lemma heap_kind_matters:
  defines "s \<equiv> empty_memory\<lparr>heap_cells := [BoxValue VUnit, RcValue 1 VUnit]\<rparr>"
  shows "rel_box rel_unit s {heap_root 0} (VBox 0) ()"
    "\<not> rel_rc rel_unit s {heap_root 0} (VRc 0) ()"
    "rel_rc rel_unit s {heap_root 1} (VRc 1) ()"
    "\<not> rel_box rel_unit s {heap_root 1} (VBox 1) ()"
  by (auto simp: s_def box_iff rc_iff rel_scalar_def observes_heap_root strong_count_def)

lemma shared_clone_not_fresh:
  assumes "observes s (heap_root h) = ResVal (VBool b)"
  shows "\<not> fresh_clone s {heap_root h} {heap_root h}"
  using valid_heap_place[OF assms] by (auto simp: fresh_clone_def fresh_heap_def)

lemma shared_resource_pair:
  assumes "observes s p = ResVal (VBool b)"
  shows "represented (rel_pair (rel_shared_ref rel_bool) (rel_shared_ref rel_bool))
    (resource_pair (\<lambda>_ W _ _. W = shared_places {p}) (\<lambda>_ W _ _. W = shared_places {p}))
    s (join_resources (shared_places {p}) (shared_places {p}))
    (VTuple [VRef Shared p,VRef Shared p]) (b,b)"
  by (rule represented_pair[OF _ _ sharing_is_allowed])
     (simp_all add: represented_def resource_ok_def dependencies_def exclusive_def
        separated_def ref_iff assms)

lemma field_call:
  assumes "observes s p = ResVal (uint x)" "succ_domain x"
    "\<not> overlaps p q" "observes s q = ResVal w" "writable s p"
  obtains t where "exec (\<lambda>k. eval_call k entry_env [entry_id ''bump''] [VRef Mut p]) s VUnit t"
    "observes t p = ResVal (uint (x+1))" "observes t q = ResVal w"
proof -
  have ref: "fn_refinement entry_env [entry_id ''bump''] successor (place_spec succ_domain)"
    using bump_places_validated unfolding validates_entry_def by blast
  have call: "place_calls succ_domain [VRef Mut p] s"
    using assms(1,2,5) by (auto simp: place_calls_def observes_read[symmetric])
  have pre: "fn_pre (place_spec succ_domain) x [VRef Mut p] s"
    using call assms by (auto simp: place_calls_def fn_pre_def place_spec_def)
  obtain v t where run: "exec (\<lambda>k. eval_call k entry_env [entry_id ''bump''] [VRef Mut p]) s v t"
    and post: "fn_post (place_spec succ_domain) x (successor x) [VRef Mut p] s v t"
    using fn_refinementD[OF ref pre] unfolding reaches_def by blast
  have out: "v = VUnit" "observes t p = ResVal (uint (x+1))" "writes_only p s t"
    using post by (simp_all add: fn_post_def place_spec_def successor_def)
  have "observes t q = observes s q" using out(3) assms(3,4) unfolding writes_only_def by blast
  then have "observes t q = ResVal w" by (simp add: assms(4))
  then show thesis by (rule that[OF run[unfolded out(1)] out(2)])
qed

end
