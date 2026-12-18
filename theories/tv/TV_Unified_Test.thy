theory TV_Unified_Test
  imports TV_Execute_Props
begin

text \<open>Exercise the actual frontend boundaries. Comparing full memories
  detects even an extra dead slot for a statically named callee.\<close>

definition direct_observations where
  "direct_observations k = (do {
    c \<leftarrow> parse_crate [([],source_bytes ''fn f()->bool { true } fn g()->bool { f() }'')];
    let ge = build_genv c;
    p \<leftarrow> lookup_symbol (symbols ge) (source_bytes ''g'');
    r \<leftarrow> resolve_crate ge c;
    t \<leftarrow> elaborate_crate ge r;
    Some (execute (eval_call_with_types k ge [p] [] []) empty_memory,
          execute (eval_call k (linked_genv t) [p] []) empty_memory) })"

lemma named_call_no_temporary:
  "direct_observations 40 =
    Some ((ResVal (VBool True), empty_memory), (ResVal (VBool True), empty_memory))"
  by eval

text \<open>Keep type arguments in the call projection. A missing type argument
  must fail preparation, even though the body itself would return its input.\<close>

definition instance_observations where
  "instance_observations k = (do {
    c \<leftarrow> parse_crate [([],source_bytes ''fn id<A>(x:A)->A { x }'')];
    let ge = build_genv c;
    p \<leftarrow> lookup_symbol (symbols ge) (source_bytes ''id'');
    let call = (\<lambda>ts. execute (eval_call_with_types k ge [p] ts [VBool True]) empty_memory);
    Some (call [TyBool], call []) })"

lemma named_generic_instance:
  "instance_observations 40 =
    Some ((ResVal (VBool True), empty_memory\<lparr>stack_slots := [StackDead, StackDead]\<rparr>),
          (ResStuck, empty_memory))"
  by eval

end
