theory TV_Mutant_Test
  imports TV_Entry_Test
begin

definition changed where
  \<open>changed = ''fn bump(x: &mut u32) { *x += 0; }
fn count(x: u32) -> u32 { if x == 0 { 0 } else { count(x - 1) } }
fn inc(x: u32) -> u32 { x + 2 }
fn fail(x: u32) -> u32 { panic!("failed") }''\<close>

definition changed_program where
  "changed_program = (do {
    c \<leftarrow> parse_crate [([], source_bytes changed)];
    let ge = build_genv c;
    r \<leftarrow> resolve_crate ge c;
    t \<leftarrow> elaborate_crate ge r;
    Some (linked_genv t) })"

definition env_m where "env_m = the changed_program"
definition entry_m where
  "entry_m n = [the (lookup_symbol (symbols env_m) (source_bytes n))]"
abbreviation outcome_m where
  "outcome_m n vs s \<equiv> execute (eval_call 64 env_m (entry_m n) vs) s"

abbreviation arg where "arg a \<equiv> [VInt U32 a]"
abbreviation arg_mut where "arg_mut \<equiv> [VRef Mut (Place (StackSlot 1) [])]"
definition mem41 where "mem41 = empty_memory\<lparr>stack_slots :=
  [StackValue (VInt U32 23), StackValue (VInt U32 41), StackValue (VInt U32 29)]\<rparr>"

lemma checked_mutants:
  "changed_program = Some env_m \<and>
   list_all (\<lambda>n. lookup_symbol (symbols env_m) (source_bytes n) \<noteq> None)
     [''inc'', ''count'', ''bump'', ''fail''] \<and>
   fst (outcome_m ''inc'' (arg 7) empty_memory) = ResVal (VInt U32 9) \<and>
   fst (outcome_m ''count'' (arg 3) empty_memory) = ResVal (VInt U32 0) \<and>
   fst (outcome_m ''fail'' (arg 7) empty_memory) = ResPanic \<and>
   fst (outcome_m ''bump'' arg_mut mem41) = ResVal VUnit \<and>
   observes (snd (outcome_m ''bump'' arg_mut mem41)) (Place (StackSlot 1) [])
     = ResVal (VInt U32 41)"
  by eval

lemma terminal_observation:
  assumes v: "validates_entry ge p C f S"
    and pre: "fn_pre S a xs s"
    and obs: "fst (execute (eval_call k ge p xs) s) = r" and end_r: "r \<noteq> ResTimeout"
  shows "\<exists>w. r = ResVal w \<and> fn_post S a (f a) xs s w (snd (execute (eval_call k ge p xs) s))"
proof -
  have ref: "fn_refinement ge p f S" using v unfolding validates_entry_def by blast
  have o1: "execute (eval_call k ge p xs) s = (r, snd (execute (eval_call k ge p xs) s))"
    by (rule prod_eqI) (simp_all add: obs)
  show ?thesis by (rule fn_refinement_observation[OF ref pre o1 end_r])
qed

lemmas result_m = checked_mutants[THEN conjunct2, THEN conjunct2]

lemma pre7: "fn_pre (value_spec succ_domain) 7 (arg 7) empty_memory"
  by (simp add: fn_pre_def value_spec_def high_int_def low_int_def signed_ty_def)

lemma rejects_plus_two:
  "\<not> validates_entry env_m (entry_m ''inc'') (value_calls succ_domain) successor (value_spec succ_domain)"
proof
  assume ok: "validates_entry env_m (entry_m ''inc'') (value_calls succ_domain) successor (value_spec succ_domain)"
  from terminal_observation[OF ok pre7 result_m[THEN conjunct1]]
  show False by (simp add: fn_post_def value_spec_def successor_def)
qed

lemma rejects_panic:
  "\<not> validates_entry env_m (entry_m ''fail'') (value_calls succ_domain) successor (value_spec succ_domain)"
proof
  assume ok: "validates_entry env_m (entry_m ''fail'') (value_calls succ_domain) successor (value_spec succ_domain)"
  from terminal_observation[OF ok pre7 result_m[THEN conjunct2, THEN conjunct2, THEN conjunct1]]
  show False by simp
qed

lemma rejects_bad_base:
  "\<not> validates_entry env_m (entry_m ''count'') (value_calls u32_domain) (\<lambda>_. 1) (value_spec u32_domain)"
proof
  assume ok: "validates_entry env_m (entry_m ''count'') (value_calls u32_domain) (\<lambda>_. 1) (value_spec u32_domain)"
  have pre: "fn_pre (value_spec u32_domain) 3 (arg 3) empty_memory"
    by (simp add: fn_pre_def value_spec_def high_int_def low_int_def signed_ty_def)
  from terminal_observation[OF ok pre result_m[THEN conjunct2, THEN conjunct1]]
  show False by (simp add: fn_post_def value_spec_def)
qed

lemma rejects_no_write:
  "\<not> validates_entry env_m (entry_m ''bump'') (stack_calls succ_domain) successor (stack_spec succ_domain)"
proof
  assume ok: "validates_entry env_m (entry_m ''bump'') (stack_calls succ_domain) successor (stack_spec succ_domain)"
  have pre: "fn_pre (stack_spec succ_domain) 41 arg_mut mem41"
    by (simp add: fn_pre_def stack_spec_def mem41_def observes_slot high_int_def low_int_def signed_ty_def)
  note bump = result_m[THEN conjunct2, THEN conjunct2, THEN conjunct2]
  from terminal_observation[OF ok pre bump[THEN conjunct1]] bump[THEN conjunct2]
  show False by (simp add: fn_post_def stack_spec_def successor_def)
qed

end
