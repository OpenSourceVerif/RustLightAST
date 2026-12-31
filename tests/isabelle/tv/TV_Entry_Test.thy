theory TV_Entry_Test
  imports TV_Recursive_Test "RustLight_TV.TV_List_Rep"
begin

section \<open>Concrete Rust text and the boundary of executable checking\<close>

text \<open>The symbolic proofs above are parameterised by the function lookup
  and type equations. As in TV_F1_Test, only the concrete frontend facts
  below use the evaluation oracle.\<close>

definition entry_source where
  "entry_source = ''fn bump(x: &mut u32) { *x += 1; }
fn count(x: u32) -> u32 { if x == 0 { 1 } else { count(x - 1) } }
fn inc(x: u32) -> u32 { x + 1 }''"

definition entry_program where
  "entry_program = (do {
    c \<leftarrow> parse_crate [([], source_bytes entry_source)];
    let ge = build_genv c;
    r \<leftarrow> resolve_crate ge c;
    t \<leftarrow> elaborate_crate ge r;
    Some (linked_genv t) })"

definition entry_env where "entry_env = the entry_program"
definition entry_id where
  "entry_id n = the (lookup_symbol (symbols entry_env) (source_bytes n))"

lemma entry_facts:
  "entry_program = Some entry_env \<and>
   decl_type entry_env [] uty = Some uty \<and>
   decl_type entry_env [] mty = Some mty \<and>
   linked_context entry_env [entry_id ''inc''] =
     Some (entry_env,[],inc_decl (entry_id ''inc'') (entry_id ''x'') (AstIndex 2)) \<and>
   linked_context entry_env [entry_id ''bump''] =
     Some (entry_env,[],bump_decl (entry_id ''bump'') (entry_id ''x'') (AstIndex 0)) \<and>
   linked_context entry_env [entry_id ''count''] =
     Some (entry_env,[],countdown_decl (entry_id ''count'') (entry_id ''x'') (AstIndex 1))"
  by eval

lemmas fixture = entry_facts[THEN conjunct2, THEN conjunct2, THEN conjunct2]

theorem inc_validated:
  "validates_entry entry_env [entry_id ''inc''] (value_calls succ_domain)
    successor (value_spec succ_domain)"
  by (rule by_value_correct[OF fixture[THEN conjunct1]]) (simp add: entry_facts[THEN conjunct2, THEN conjunct1])

theorem bump_validated:
  "validates_entry entry_env [entry_id ''bump''] (stack_calls succ_domain)
    successor (stack_spec succ_domain)"
  by (rule by_mut_ref_correct[OF fixture[THEN conjunct2, THEN conjunct1]])
     (rule entry_facts[THEN conjunct2, THEN conjunct2, THEN conjunct1])

theorem count_validated:
  "validates_entry entry_env [entry_id ''count''] (value_calls u32_domain)
    (\<lambda>_. 1) (value_spec u32_domain)"
  by (rule countdown_correct[OF fixture[THEN conjunct2, THEN conjunct2]])
     (rule entry_facts[THEN conjunct2, THEN conjunct1])

section \<open>Regressions against overclaiming\<close>

lemma rejects_empty_input:
  "\<not> validates_entry ge p (value_calls succ_domain) f
     ((value_spec succ_domain)\<lparr>input_rel := (\<lambda>_ _ _. False)\<rparr>)"
  apply (rule uncovered_call[where vs="[uint 0]" and s=empty_memory])
   apply (simp add: value_calls_def high_int_def low_int_def signed_ty_def)
  by (simp add: fn_pre_def)

lemma rejects_wrong_result:
  "\<not> validates_entry entry_env [entry_id ''inc''] (value_calls succ_domain)
       id (value_spec succ_domain)"
proof
  let ?p = "[entry_id ''inc'']"
  let ?S = "value_spec succ_domain"
  assume wrong: "validates_entry entry_env ?p (value_calls succ_domain) id ?S"
  have pre: "fn_pre ?S 0 [uint 0] empty_memory"
    by (simp add: fn_pre_def value_spec_def high_int_def low_int_def signed_ty_def)
  have ref: "fn_refinement entry_env ?p successor ?S"
    using inc_validated unfolding validates_entry_def by blast
  have bad: "fn_refinement entry_env ?p id ?S"
    using wrong unfolding validates_entry_def by blast
  obtain k v t where run: "run (eval_call k entry_env ?p [uint 0]) empty_memory = (ResVal v,t)"
    and post: "fn_post ?S 0 0 [uint 0] empty_memory v t"
    using fn_refinementD[OF bad pre] unfolding reaches_def by (auto dest: execE)
  from fn_refinement_observation[OF ref pre run] post show False
    by (simp add: fn_post_def value_spec_def successor_def)
qed

lemma inc_domain_cannot_include_max:
  "\<not> validates_entry entry_env [entry_id ''inc''] (value_calls u32_domain)
    successor (value_spec u32_domain)"
  by (rule rejects_overflow[OF fixture[THEN conjunct1]])
     (rule entry_facts[THEN conjunct2, THEN conjunct1])

text \<open>Keep the symbolic TV theorems independent of the executable fixture.\<close>
ML \<open>
  val _ =
    if null (Thm_Deps.all_oracles @{thms
        validated_call fn_refinement_observation fn_refinement_partial
        wf_rel_list unique_rel_list value_coverage stack_coverage
        by_value_correct by_mut_ref_correct countdown_correct
        rejects_empty_input rejects_overflow rejects_wrong_calling_convention})
    then writeln "Symbolic TV checks passed without oracle dependencies"
    else error "Unexpected oracle dependency in a symbolic TV theorem"
\<close>

end
