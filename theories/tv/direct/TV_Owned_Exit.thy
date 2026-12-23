theory TV_Owned_Exit
imports TV_Forward_Owned
begin

context peano_layout
begin

definition owned_input where
 "owned_input n vs s \<longleftrightarrow> (\<exists>x F. vs = [x] \<and> rep s F x n)"
definition owned_output where
 "owned_output m vs s v t \<longleftrightarrow> (\<exists>H. rep t H v m)"
definition transferred_chain where
 "transferred_chain F n s v t \<longleftrightarrow>
   stack_slots t = stack_slots s @ [StackDead,StackDead,StackDead] \<and>
   (\<exists>m H reuse. rep t H v m \<and>
      (if reuse then F \<subseteq> H \<and> H \<subseteq> F \<union> fresh_heap s else H \<subseteq> fresh_heap s) \<and>
      length (heap_cells t) + (if reuse then n else 0) = length (heap_cells s) + m \<and>
      (\<forall>j<length (heap_cells s). at_nat (heap_cells t) j =
       (if \<not>reuse \<and> heap_root j \<in> F then Some HeapDead else at_nat (heap_cells s) j)))"
definition owned_effect where
 "owned_effect n vs s v t \<longleftrightarrow>
    (\<forall>x F. vs = [x] \<longrightarrow> rep s F x n \<longrightarrow> transferred_chain F n s v t)"
abbreviation owned_spec where "owned_spec \<equiv> interface calls owned_input owned_output owned_effect"

lemma owned_cover: "calls vs s \<Longrightarrow> \<exists>x. owned_input x vs s"
 by (auto simp: calls_def legal_iff owned_input_def)
lemma owned_nonempty: "calls [VCtor adt z []] s"
 by (simp add: calls_def legal_nat.zero)

lemma retire_owned:
 assumes r: "rep s F x n" and out: "rep u H v m"
   and f: "flow s x F n reuse [StackValue (VFunction p)] m H u"
 defines "b \<equiv> cleanup_from (length (stack_slots s) + 2) u"
 defines "t \<equiv> cleanup_from (length (stack_slots s)) b"
 shows "owned_output m [x] s v t \<and> owned_effect n [x] s v t"
proof -
 obtain cs where heap: "heap_cells u = heap_cells s @ cs"
   and size: "m = (if reuse then n else 0) + length cs" using f unfolding flow_def by blast
 have stack: "stack_slots u = stack_slots s @ [StackMoved,
    if reuse then StackMoved else StackValue x, StackValue (VFunction p)]"
   using f unfolding flow_def by simp
 have sb: "stack_slots b = stack_slots s @ [StackMoved, if reuse then StackMoved else StackValue x,StackDead]"
    and hb: "heap_cells b = heap_cells u"
   by (simp_all add: b_def cleanup_from_def retire_from_def stack)
 have st: "stack_slots t = stack_slots s @ [StackDead,StackDead,StackDead]"
    and ht: "heap_cells t = (if reuse then heap_cells b else heap_cells (drop_value x b))"
   by (cases reuse; simp add: t_def cleanup_from_def retire_from_def sb numeral_eq_Suc)+
 have old: "at_nat (heap_cells b) j = at_nat (heap_cells s) j"
   if "j < length (heap_cells s)" for j using that by (simp add: hb heap nth_append)
 have bound: "j < length (heap_cells s)" if "heap_root j \<in> F" for j
   using member_rank[OF r that] by (auto split: if_splits)
 have before: "rep b F x n" by (rule rep_frame[OF r]) (blast intro: old bound)
 have killed: "at_nat (heap_cells t) j =
    (if \<not>reuse \<and> heap_root j \<in> F then Some HeapDead else at_nat (heap_cells b) j)" for j
   by (cases reuse; simp only: ht drop_exact[OF before] simp_thms if_True if_False)
 have after: "rep t H v m"
 proof (rule rep_frame[OF out])
   fix j assume j: "heap_root j \<in> H"
   have safe: "\<not>reuse \<Longrightarrow> heap_root j \<notin> F"
   proof -
     assume "\<not>reuse"
     then have "H \<subseteq> fresh_heap s" using f unfolding flow_def by simp
     then show "heap_root j \<notin> F" using bound[of j] j by (auto simp: fresh_heap_def)
   qed
   show "at_nat (heap_cells t) j = at_nat (heap_cells u) j" using safe
     by (cases reuse; simp only: killed hb simp_thms if_False)
 qed
 have eff: "transferred_chain F n s v t"
   unfolding transferred_chain_def
   apply (rule conjI[OF st], rule exI[of _ m], rule exI[of _ H], rule exI[of _ reuse])
   apply (intro conjI, rule after)
     using f apply (simp add: flow_def)
    apply (cases reuse; simp add: ht hb heap size)
   by (intro allI impI, simp only: killed old)
 have unique: "\<And>G. rep s G x n \<Longrightarrow> F = G" using rep_exact[OF r] by blast
 show ?thesis unfolding owned_output_def owned_effect_def
   by (simp only: list.inject simp_thms) (metis after unique eff)
qed

lemma unary_entry:
 assumes body: "\<And>s x F n. rep s F x n \<Longrightarrow>
   tv_call_at g path [x] s (\<lambda>v t. owned_output (f n) [x] s v t \<and> owned_effect n [x] s v t)"
 shows "validates_entry g path calls f owned_spec"
 apply (rule forward_interface, rule owned_cover, assumption)
 unfolding rel_hoare_def
 apply (intro allI impI, elim conjE, unfold owned_input_def, elim exE conjE, hypsubst)
 by (rule body[unfolded reaches_def], assumption)

lemma unary_call:
 assumes ctx: "prepare_call ge path [] = Some (g,m,[],[(PVar mode (Local name uid),nt)],
    Body [] (Some e))"
   and input: "rep s F x n"
   and a: "owned g (parameter_frame m uid s) (parameter_memory g nt x s)
     e rep s x F n reuse [StackValue (VFunction p)] 0 y"
 shows "tv_call_at ge path [x] s (\<lambda>v t. owned_output y [x] s v t \<and> owned_effect n [x] s v t)"
proof -
 have ok: "intact x" by (rule wf_intact[OF rep_wf input])
 have len: "length (stack_slots (parameter_memory g nt x s)) = length (stack_slots s) + 2"
   by (simp add: parameter_memory_def)
 show ?thesis
  apply (rule tv_prepared_one[OF ctx ok])
  unfolding eval_block_def
  apply (simp only: enter_block.simps list.map concat.simps Let_def if_True simp_thms)
  apply (rule tv_block_nil, rule reaches_weaken[OF a[unfolded owned_iff]])
  unfolding payload_def apply (simp only: len add_0_right)
  by (elim exE conjE, rule retire_owned[OF input], assumption+)
qed

lemma owned_convert:
 "owned g fr u e R s x F n reuse ts extra m \<Longrightarrow> m = m' \<Longrightarrow>
  owned g fr u e R s x F n reuse ts extra m'"
 by simp
end
end
