theory TV_Next
  imports TV_Peano
begin

section \<open>A tuple variant in callee position\<close>

abbreviation callee_memory where
  "callee_memory s p \<equiv> s\<lparr>stack_slots := stack_slots s @ [StackValue (VFunction p)]\<rparr>"

lemma ctor_path_call:
  assumes nofn: "function_context ge p = None" and prep: "prepare_call ge p [] = None"
    and nc: "map_of (const_table ge) p = None"
    and ctor: "map_of (ctor_table ge) p = Some (adt,FTuple [field])"
    and arg: "tv_expr_at ge fr e (callee_memory s p) (\<lambda>x t. Q (VCtor adt (last p) [x]) t)"
  shows "tv_expr_at ge fr (Expr (ECall (Expr (EPath (PathRef raw (Some p)) [])
          (Some ft)) [] [e]) (Some ty)) s Q"
proof -
  let ?j = "Place (StackSlot (length (stack_slots s))) []"
  let ?u = "callee_memory s p"
  have ptr: "tv_place_at ge fr (Expr (EPath (PathRef raw (Some p)) []) (Some ft)) s
    (\<lambda>q t. q = ?j \<and> t = ?u)"
    by (rule tv_place_rvalue, simp, rule expr_stepI)
       (simp add: Let_def eval_expr_step_def eval_path_def nofn nc ctor)
  have get: "runs (\<lambda>k. callable_place k ?j) ?u (?j,VFunction p) ?u"
    by (rule runs_shift) (simp add: runs_def read_place_def bind_v_def emit_def pure_v_def)
  have result: "tv_call_at ge p [x] t Q" if q: "Q (VCtor adt (last p) [x]) t" for x t
    by (rule call_stepI) (simp add: eval_call_step_def prep nofn ctor q)
  show ?thesis
    apply (rule expr_stepI, simp add: Let_def eval_expr_step_def nofn tv_selectors del: callable_place.simps operands.simps)
    apply (rule reaches_bind, rule reaches_weaken[OF ptr], elim conjE, hypsubst)
    apply (rule reaches_bind, rule reaches_from_run[OF get])
    apply (simp only: prod.case apply_value_def rval.case eval_call_def[symmetric])
    apply (rule reaches_bind, simp only: reaches_operands)
    apply (rule tv_list_cons, rule reaches_weaken[OF arg], rule tv_list_nil)
    by (simp only: apply_value_def rval.case eval_call_def[symmetric] result)
qed

context peano_layout
begin

definition calls :: call_scope where
  "calls vs s \<longleftrightarrow> (\<exists>x. vs = [x] \<and> legal_nat s x)"

definition chain_effect where
  "chain_effect F n s v t \<longleftrightarrow>
   (\<exists>m H. rep t H v m \<and> H \<subseteq> fresh_heap s) \<and>
   stack_slots t = stack_slots s @ [StackDead,StackDead,StackDead] \<and>
   length (heap_cells t) = length (heap_cells s) + Suc n \<and>
   (\<forall>j<length (heap_cells s). at_nat (heap_cells t) j =
       (if heap_root j \<in> F then Some HeapDead else at_nat (heap_cells s) j))"

definition contract :: "(nat,nat) fn_spec" where
  "contract = \<lparr>fn_domain = (\<lambda>_. True),
     input_rel = (\<lambda>n vs s. \<exists>v F. vs = [v] \<and> rep s F v n),
     output_rel = (\<lambda>m _ _ v t. \<exists>H. rep t H v m),
     effects = (\<lambda>n vs s v t. \<forall>x F. vs = [x] \<longrightarrow> rep s F x n \<longrightarrow> chain_effect F n s v t)\<rparr>"

lemma target_total: "target_covered calls contract"
  by (auto simp: target_covered_def calls_def legal_iff fn_pre_def contract_def)

lemma source_total: "source_covered calls contract"
  unfolding source_covered_def calls_def legal_iff contract_def
  by (simp only: fn_spec.select_convs) (metis all_inputs)

abbreviation next_block where
  "next_block r ft bt nt boxpath pname uid \<equiv>
    Body [] (Some (Expr (ECall (Expr (EPath r []) (Some ft)) []
      [Expr (EBoxNew boxpath
        (Expr (EMethod (Expr (EVar (Local pname uid)) (Some nt))
          SYM_CLONE [] [] (Some [SYM_CLONE])) (Some nt))) (Some bt)])
      (Some nt)))"


lemma finish_chain:
  assumes r: "rep s F x n" and result: "rep u H v (Suc n)" and fresh: "H \<subseteq> fresh_heap s"
    and stack: "stack_slots u = stack_slots s @ [StackMoved,StackValue x,StackValue (VFunction p)]"
    and heap: "heap_cells u = heap_cells s @ cs" and size: "length cs = Suc n"
  defines "b \<equiv> cleanup_from (length (stack_slots s) + 2) u"
  defines "t \<equiv> cleanup_from (length (stack_slots s)) b"
  shows "fn_post contract n (Suc n) [x] s v t"
proof -
  have sb: "stack_slots b = stack_slots s @ [StackMoved,StackValue x,StackDead]"
    and hb: "heap_cells b = heap_cells u"
    by (simp_all add: b_def cleanup_from_def retire_from_def stack)
  have st: "stack_slots t = stack_slots s @ [StackDead,StackDead,StackDead]"
    and ht: "heap_cells t = heap_cells (drop_value x b)"
    by (simp_all add: t_def cleanup_from_def retire_from_def sb numeral_eq_Suc)
  have old: "at_nat (heap_cells b) j = at_nat (heap_cells s) j"
    if "j < length (heap_cells s)" for j using that by (simp add: hb heap nth_append)
  have bound: "j < length (heap_cells s)" if "heap_root j \<in> F" for j
    using member_rank[OF r that] by (auto split: if_splits)
  have before: "rep b F x n" by (rule rep_frame[OF r]) (blast intro: old bound)
  have killed: "at_nat (heap_cells t) j =
    (if heap_root j \<in> F then Some HeapDead else at_nat (heap_cells b) j)" for j
    by (simp only: ht drop_exact[OF before])
  have out: "rep t H v (Suc n)"
  proof (rule rep_frame[OF result])
    fix j assume "heap_root j \<in> H"
    then have "heap_root j \<in> fresh_heap s" using fresh by blast
    then have "heap_root j \<notin> F" using bound[of j] by (auto simp: fresh_heap_def)
    then show "at_nat (heap_cells t) j = at_nat (heap_cells u) j" by (simp only: killed hb if_False)
  qed
  have eff: "chain_effect F n s v t"
    unfolding chain_effect_def
    apply (intro conjI)
       apply (rule exI, rule exI, rule conjI[OF out fresh])
      apply (rule st)
     apply (simp add: ht hb heap size)
    by (intro allI impI) (simp only: killed old)
  have exact: "\<And>G. rep s G x n \<Longrightarrow> F = G" using rep_exact[OF r] by blast
  show ?thesis unfolding fn_post_def contract_def
    apply (simp only: fn_spec.select_convs list.inject simp_thms)
    apply (rule conjI, rule exI, rule out)
    by (metis eff exact)
qed

lemma next_run:
  assumes a: "rep s F x n"
    and ctx: "prepare_call ge path [] = Some (ge,m,[],[(PVar mode (Local pname uid),nt)],
       next_block (PathRef raw (Some (adt @ [suc]))) ft bt nt boxpath pname uid)"
    and move: "\<not> copies_value ge nt x"
    and nofn: "function_context ge (adt @ [suc]) = None"
    and prep: "prepare_call ge (adt @ [suc]) [] = None"
    and nc: "map_of (const_table ge) (adt @ [suc]) = None"
    and ctor: "map_of (ctor_table ge) (adt @ [suc]) = Some (adt,FTuple [field])"
  shows "tv_call_at ge path [x] s (fn_post contract n (Suc n) [x] s)"
proof -
  let ?s = "parameter_memory ge nt x s"
  let ?u = "callee_memory ?s (adt @ [suc])"
  let ?p = "Place (StackSlot (Suc (length (stack_slots s)))) []"
  have ok: "intact x" by (rule wf_intact[OF rep_wf a])
  have rel: "rep ?u F x n" by (rule rep_frame[OF a]) (simp add: parameter_memory_def)
  have rd: "execute (read_place ?p) ?u = (ResVal x,?u)"
    using ok by (simp add: parameter_memory_def read_place_def nth_append
      bind_v_def pure_v_def emit_def)
  obtain w t G cs where run: "runs (\<lambda>k. clone_val k x) ?u w t" and out: "rep t G w n"
    and f: "G \<subseteq> fresh_heap ?u" "stack_slots t = stack_slots ?u"
      "heap_cells t = heap_cells ?u @ cs" "length cs = n"
    using clone_exact[OF rel] by blast
  have len: "length (stack_slots ?s) = length (stack_slots s) + 2" by (simp add: parameter_memory_def)
  show ?thesis
    apply (rule tv_prepared_one[OF ctx ok])
    unfolding eval_block_def
    apply (simp only: enter_block.simps list.map concat.simps Let_def if_True simp_thms)
    apply (rule tv_block_nil)
    apply (rule ctor_path_call[OF nofn prep nc ctor])
    apply (rule tv_box_new)
    apply (rule tv_clone_var_exact[OF _ rd])
     apply (simp add: parameter_frame_def)
    apply (rule reaches_from_run[OF run])
    apply (simp only: last_snoc)
    apply (subst len)
    apply (rule finish_chain[OF a add_successor[OF out], where cs="cs @ [BoxValue w]" and p="adt @ [suc]"])
    using f by (auto simp: fresh_heap_def parameter_memory_def move)
qed

theorem next_correct:
  assumes ctx: "prepare_call ge path [] = Some (ge,m,[],[(PVar mode (Local pname uid),nt)],
       next_block (PathRef raw (Some (adt @ [suc]))) ft bt nt boxpath pname uid)"
    and move: "\<And>x. \<not> copies_value ge nt x"
    and nofn: "function_context ge (adt @ [suc]) = None"
    and prep: "prepare_call ge (adt @ [suc]) [] = None"
    and nc: "map_of (const_table ge) (adt @ [suc]) = None"
    and ctor: "map_of (ctor_table ge) (adt @ [suc]) = Some (adt,FTuple [field])"
  shows "validates_entry ge path calls Suc contract"
  apply (rule validates_entryI[OF target_total], rule fn_refinementI)
  subgoal for n vs s
    apply (simp only: contract_def fn_spec.select_convs, elim exE conjE, hypsubst)
    unfolding contract_def[symmetric]
    by (rule next_run[OF _ ctx move nofn prep nc ctor], assumption)
  done


corollary chain_result:
  assumes verified: "validates_entry ge path calls f contract"
    and legal: "legal_nat s x"
  obtains v t where "\<exists>n F. rep s F x n"
    "runs (\<lambda>k. eval_call k ge path [x]) s v t"
    "\<And>n F. rep s F x n \<Longrightarrow> (\<exists>H. rep t H v (f n) \<and> H \<subseteq> fresh_heap s) \<and> chain_effect F n s v t"
proof -
  have c: "calls [x] s" by (simp add: calls_def legal)
  show thesis
  proof (rule validated_all_interpretations[OF verified c])
    fix v t
    assume "\<exists>x'. fn_pre contract x' [x] s" and run: "runs (\<lambda>k. eval_call k ge path [x]) s v t"
      and post: "\<And>n. fn_pre contract n [x] s \<Longrightarrow>
        output_rel contract (f n) [x] s v t \<and> effects contract n [x] s v t"
    show thesis
    proof (rule that[OF legal[unfolded legal_iff] run])
      fix n F assume a: "rep s F x n"
      have pre: "fn_pre contract n [x] s" using a by (auto simp: fn_pre_def contract_def)
      obtain K where out: "rep t K v (f n)" using post[OF pre] by (auto simp: contract_def)
      have eff: "chain_effect F n s v t" using post[OF pre] a by (auto simp: contract_def)
      obtain m H where h: "rep t H v m" "H \<subseteq> fresh_heap s"
        using eff unfolding chain_effect_def by blast
      show "(\<exists>H. rep t H v (f n) \<and> H \<subseteq> fresh_heap s) \<and> chain_effect F n s v t"
        using rep_exact[OF out h(1)] h eff by blast
    qed
  qed
qed

end
end
