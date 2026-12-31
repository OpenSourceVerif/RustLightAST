theory TV_Lifetime_Test
  imports "RustLight_TV.TV_Place_Rel"
begin

section \<open>Stack lifetimes across function calls\<close>

definition lifetime_src where
  "lifetime_src = ''pub fn bump(x: &mut u32) { *x += 1; }
pub fn keep(x: &u32) -> &u32 { x }
pub fn outer(x: u32) -> u32 { let mut y = x; bump(&mut y); return y; }''"

text \<open>The second source deliberately violates Rust's lifetime requirements.
  Used solely to test a value that must fail the return relation.\<close>
definition leaking_src where
  "leaking_src = ''pub fn leak(x: &u32) -> &u32 { let tmp = *x; &tmp }''"

definition lifetime_run where
  "lifetime_run src name args s = (do {
    c \<leftarrow> parse_crate [([], source_bytes src)];
    let ge = build_genv c;
    r \<leftarrow> resolve_crate ge c;
    t \<leftarrow> elaborate_crate ge r;
    let typed = linked_genv t;
    n \<leftarrow> lookup_symbol (symbols typed) (source_bytes name);
    Some (run (eval_call 64 typed [n] args) s) })"

abbreviation caller_loc where "caller_loc \<equiv> Place (StackSlot 0) []"
definition lifetime_initial where
  "lifetime_initial = empty_memory\<lparr>stack_slots := [StackValue (VInt U32 8)]\<rparr>"

lemma bump_actual:
  "lifetime_run lifetime_src ''bump'' [VRef Mut caller_loc] lifetime_initial =
    Some (ResVal VUnit,empty_memory\<lparr>stack_slots := [StackValue (VInt U32 9),StackDead,StackDead]\<rparr>)"
  by eval

lemma keep_actual:
  "lifetime_run lifetime_src ''keep'' [VRef Shared caller_loc] lifetime_initial =
    Some (ResVal (VRef Shared caller_loc),empty_memory\<lparr>stack_slots := [StackValue (VInt U32 8),StackDead,StackDead]\<rparr>)"
  by eval

lemma nested_actual:
  "(case lifetime_run lifetime_src ''outer'' [VInt U32 8] empty_memory of
    Some (ResVal (VInt U32 x),t) \<Rightarrow> x = 9 \<and> length (stack_slots t) \<ge> 4 \<and>
      list_all (\<lambda>slot. slot = StackDead) (stack_slots t) | _ \<Rightarrow> False)"
  by eval

lemma leak_actual:
  "(case lifetime_run leaking_src ''leak'' [VRef Shared caller_loc] lifetime_initial of
    Some (ResVal (VRef Shared q),t) \<Rightarrow> q \<noteq> caller_loc \<and>
        (case q of Place (StackSlot i) [] \<Rightarrow> at_nat (stack_slots t) i = Some StackDead
         | _ \<Rightarrow> False) \<and>
        fst (run (read_place q) t) = ResStuck \<and>
        fst (run (write_place q (VInt U32 0)) t) = ResStuck
      | _ \<Rightarrow> False)"
  by eval

end
