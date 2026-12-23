theory TV_Forward_Owned
imports "RustLight_TV_Rel.TV_Relational"
begin

text \<open>With reuse the input chain moves into the result. Otherwise a
  distinct copy escapes and the input remains live until the call retires it.
  Accounting uses total result cells, including a still unwrapped Box.\<close>

definition flow where
 "flow s x F n reuse temps j H t \<longleftrightarrow>
   stack_slots t = stack_slots s @ [StackMoved, if reuse then StackMoved else StackValue x] @ temps \<and>
   (\<exists>cs. heap_cells t = heap_cells s @ cs \<and> j = (if reuse then n else 0) + length cs) \<and>
   (if reuse then F \<subseteq> H \<and> H \<subseteq> F \<union> fresh_heap s else H \<subseteq> fresh_heap s)"

lemma flow_alloc:
 assumes a: "flow s x F n reuse temps j H t"
 shows "flow s x F n reuse temps (Suc j) (insert (heap_root (length (heap_cells t))) H)
     (t\<lparr>heap_cells := heap_cells t @ [BoxValue v]\<rparr>)"
proof -
 obtain cs where c: "heap_cells t = heap_cells s @ cs" "j = (if reuse then n else 0) + length cs"
   using a unfolding flow_def by blast
 have h: "heap_root (length (heap_cells t)) \<in> fresh_heap s" by (simp add: c fresh_heap_def)
 show ?thesis unfolding flow_def
  apply (intro conjI)
    using a apply (simp add: flow_def)
   apply (rule exI[of _ "cs @ [BoxValue v]"], simp add: c)
  using a h unfolding flow_def by (cases reuse; auto)
qed

context peano_layout
begin

definition payload where
 "payload R s x F n reuse temps extra m v t \<longleftrightarrow>
    (\<exists>H. R t H v m \<and> flow s x F n reuse temps (m + extra) H t)"

definition owned where
 "owned g fr u e R s x F n reuse temps extra m \<longleftrightarrow>
    rel_hoare ((=) u) m (\<lambda>k. eval_expr k g fr e)
       (\<lambda>_. payload R s x F n reuse temps extra)"

lemma owned_iff:
 "owned g fr u e R s x F n reuse temps extra m \<longleftrightarrow>
   tv_expr_at g fr e u (payload R s x F n reuse temps extra m)"
 by (simp only: owned_def forward_at)

lemma n_clone:
 assumes a: "rep s F x n" and move: "\<not> copies_value g nt x"
 shows "owned g (parameter_frame m uid s) (callee_memory (parameter_memory g nt x s) p)
     (Expr (EMethod (Expr (EVar (Local name uid)) (Some nt))
       SYM_CLONE [] [] (Some [SYM_CLONE])) (Some nt))
     rep s x F n False [StackValue (VFunction p)] 0 n"
proof -
 let ?u = "callee_memory (parameter_memory g nt x s) p"
 let ?p = "Place (StackSlot (Suc (length (stack_slots s)))) []"
 have ok: "intact x" by (rule wf_intact[OF rep_wf a])
 have rel: "rep ?u F x n" by (rule rep_frame[OF a]) (simp add: parameter_memory_def)
 have rd: "run (read_place ?p) ?u = (ResVal x,?u)"
   using ok by (simp add: parameter_memory_def read_place_def nth_append bind_v_def pure_v_def emit_def)
 obtain w t H cs where k: "exec (\<lambda>k. clone_val k x) ?u w t" and r: "rep t H w n"
    and f: "H \<subseteq> fresh_heap ?u" "stack_slots t = stack_slots ?u"
     "heap_cells t = heap_cells ?u @ cs" "length cs = n"
   using clone_exact[OF rel] by blast
 show ?thesis unfolding owned_iff
   apply (rule tv_clone_var_exact[OF _ rd], simp add: parameter_frame_def)
   apply (rule reaches_from_exec[OF k])
   unfolding payload_def apply (rule exI, rule conjI[OF r])
   using f by (auto simp: flow_def fresh_heap_def parameter_memory_def move)
qed

lemma n_move:
 assumes a: "rep s F x n" and move: "moves_by_type g nt" and nc: "\<not> copies_value g nt x"
 shows "owned g (parameter_frame m uid s) (callee_memory (parameter_memory g nt x s) p)
    (Expr (EVar (Local name uid)) (Some nt)) rep s x F n True [StackValue (VFunction p)] 0 n"
proof -
 let ?u = "callee_memory (parameter_memory g nt x s) p"
 let ?t = "s\<lparr>stack_slots := stack_slots s @ [StackMoved,StackMoved,StackValue (VFunction p)]\<rparr>"
 let ?p = "Place (StackSlot (Suc (length (stack_slots s)))) []"
 have ok: "intact x" by (rule wf_intact[OF rep_wf a])
 have rd: "run (move_place ?p) ?u = (ResVal x,?t)"
   using ok by (simp add: parameter_memory_def nc move_place_def read_place_def nth_append
     list_update_append bind_v_def pure_v_def emit_def)
 have rel: "rep ?t F x n" by (rule rep_frame[OF a]) simp
 show ?thesis unfolding owned_iff
   apply (rule tv_var_move[OF _ move rd], simp add: parameter_frame_def)
   unfolding payload_def apply (rule exI, rule conjI[OF rel])
   by (simp add: flow_def)
qed

lemma n_box:
 assumes a: "owned g fr u e rep s x F n reuse ts 0 m"
 shows "owned g fr u (Expr (EBoxNew bp e) (Some bt)) (rel_box rep) s x F n reuse ts 1 m"
 unfolding owned_iff
 apply (rule tv_box_new, rule reaches_weaken[OF a[unfolded owned_iff]])
 unfolding payload_def
 apply (elim exE conjE)
 subgoal premises r for v t H
   apply (rule exI, rule conjI[OF box_new_footprint(1)[OF rep_wf r(1)]])
   using flow_alloc[OF r(2), where v=v] by simp
 done

lemma n_ctor:
 assumes nofn: "function_context g (adt @ [suc]) = None"
   and prep: "prepare_call g (adt @ [suc]) [] = None"
   and nc: "map_of (const_table g) (adt @ [suc]) = None"
   and ctor: "map_of (ctor_table g) (adt @ [suc]) = Some (adt,FTuple [field])"
   and a: "owned g fr (callee_memory u (adt @ [suc])) e (rel_box rep) s x F n reuse ts 1 m"
 shows "owned g fr u (Expr (ECall (Expr (EPath (PathRef raw (Some (adt @ [suc]))) [])
     (Some ft)) [] [e]) (Some nt)) rep s x F n reuse ts 0 (Suc m)"
 unfolding owned_iff
 apply (rule ctor_path_call[OF nofn prep nc ctor], rule reaches_weaken[OF a[unfolded owned_iff]])
 unfolding payload_def
 by (auto simp: rep_suc_iff)

end
end
