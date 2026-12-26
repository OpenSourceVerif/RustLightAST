theory TV_Domain_Entry
imports TV_Returned_Function TV_Instance_Value
begin

lemma domain_entry:
 assumes prep: "prepare_call ge p ts = Some (env,m,theta,ps,body)"
     and step: "\<And>x vs s. C vs s \<Longrightarrow> I x vs s \<Longrightarrow>
        reaches (\<lambda>k. finish_call (run_body k (eval_fuel k) env m theta ps body vs)) s
          (\<lambda>v t. R (f x) vs s v t \<and> E x vs s v t)"
 shows "instance_refinement ge p ts f (interface C I R E)"
 unfolding instance_refinement_def
 apply (intro allI impI, rule reaches_shift)
 unfolding eval_call_with_types_prepared[OF prep] interface_def fn_pre_def fn_post_def
 by (simp only: fn_spec.select_convs simp_thms, elim conjE, rule step, assumption+)

lemma domain_intact: "exclusive_shape (R x) \<Longrightarrow> R x s F v \<Longrightarrow> intact v"
 by (rule box_facts(1))
lemma settled_quiet: "quiet s t \<Longrightarrow> settled s {} t {}"
 by (auto simp: settled_def quiet_def box_effect_def)


section \<open>Transferring a representation with an empty footprint\<close>
definition heapless where
 "heapless R a \<longleftrightarrow> (\<forall>x s F v. R x s F v \<longleftrightarrow> F={} \<and> v=a x)"
definition heapless_args where
 "heapless_args R a \<longleftrightarrow> (\<forall>x s F vs. unique_fields (R x) s F vs \<longleftrightarrow> F={} \<and> vs=a x)"
lemma bit_heapless: "heapless bit_shape VBool"
 by (simp add: heapless_def shape_of_def rel_scalar_def)
lemma last_heapless:
 "heapless R a \<Longrightarrow> heapless_args (final_rep R) (\<lambda>x. [a x])"
 by (auto simp: heapless_def heapless_args_def final_rep_def unique_cons_def)
lemma cons_heapless:
 "heapless R a \<Longrightarrow> heapless_args Q b \<Longrightarrow>
  heapless_args (more_reps R Q) (\<lambda>z. a (fst z) # b (snd z))"
 unfolding heapless_def heapless_args_def more_reps_def
 by (auto simp: unique_cons_def)
lemma pair_heapless:
 "heapless R a \<Longrightarrow> heapless Q b \<Longrightarrow>
  heapless (\<lambda>z. unique_tuple [R (fst z),Q (snd z)]) (product_encode a b)"
 by (auto simp: heapless_def product_encode_def unique_tuple_def unique_cons_def)
lemma heapless_call:
 assumes inputs: "heapless_args R a" and out_rep: "heapless B b"
 and refined: "instance_refinement ge p ts f (pure_values (\<lambda>vs. \<exists>x. vs=a x) a b)"
 shows "instance_refinement ge p ts f (owned_values D R B)"
proof -
 have exec: "\<And>x s. \<exists>k v t. run (eval_call_with_types k ge p ts (a x)) s = (ResVal v,t) \<and>
   v=b (f x) \<and> quiet s t"
   using refined unfolding instance_execution pure_values_def interface_def fn_pre_def fn_post_def value_scope_def
   by (simp, blast)
 show ?thesis
   unfolding instance_execution owned_values_def interface_def fn_pre_def fn_post_def owned_inputs_def
   apply (intro allI impI)
   subgoal for x vs s
    using exec[of x s] inputs out_rep
    apply (simp add: heapless_args_def heapless_def)
    by (metis settled_quiet)
   done
qed
ML \<open>
structure TV_Domain_Entry =
struct
fun enter typed prep shapes ctxt =
 let
  val rule = resolve_tac ctxt
  val layout = put_simpset HOL_basic_ss ctxt addsimps
     @{thms list.size zip_Cons_Cons zip_Nil concat.simps append.simps enter_block.simps}
  val input = layout addsimps @{thms owned_inputs_def final_rep_def more_reps_def
      unique_fields.simps unique_cons_def TV_Shape_Witness.ref_input_def
      binary_inputs_def mixed_inputs_def mixed_fields.simps argument_shape_def comp_apply nat.case if_True if_False}
  val intact = SOLVED' (rule @{thms domain_intact} THEN' rule shapes THEN' assume_tac ctxt)
      ORELSE' SOLVED' (simp_tac ctxt)
  val bind = rule @{thms resource_var} THEN' intact
 in
  (if typed then K all_tac else rule [@{thm instance_empty} RS @{thm iffD1}]) THEN'
  simp_tac (put_simpset HOL_basic_ss ctxt addsimps @{thms owned_values_def mixed_values_def}) THEN'
  rule [@{thm domain_entry} OF [prep]] THEN'
  full_simp_tac input THEN'
  (REPEAT_DETERM o eresolve_tac ctxt @{thms exE conjE}) THEN'
  (TRY o hyp_subst_tac ctxt) THEN'
  rule @{thms resource_normal_body} THEN' SOLVED' (simp_tac layout) THEN'
  simp_tac layout THEN' (REPEAT_DETERM o bind) THEN' rule @{thms tv_list_nil} THEN'
  simp_tac layout
 end
fun prove mode exits typed prep equations links shapes ctxt =
 let
   val rule = resolve_tac ctxt
   val derive = SOLVED' (REPEAT_ALL_NEW
     (rule (@{thms cons_heapless last_heapless pair_heapless bit_heapless} @ shapes)))
   val flat = (if typed then K all_tac else rule [@{thm instance_empty} RS @{thm iffD1}]) THEN'
     rule @{thms heapless_call} THEN' derive THEN' derive THEN'
     TV_Instance_Value.walk mode prep equations links ctxt
   val general = enter typed prep shapes ctxt THEN'
     (TRY o TV_Resource_Entry.block ctxt)
 in if exits then flat ORELSE' general else general end

end
\<close>
end
