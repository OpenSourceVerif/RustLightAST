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

section \<open>Pure values read through a shared place\<close>

definition shared_scope where
 "shared_scope P vs s \<longleftrightarrow> (\<exists>r ps v. vs=[VRef Shared (Place r ps)] \<and>
    Option.bind (root_value s r) (project_value ps) = Some v \<and> P v)"
definition shared_input where
 "shared_input a x vs s \<longleftrightarrow> (\<exists>r ps. vs=[VRef Shared (Place r ps)] \<and>
    Option.bind (root_value s r) (project_value ps) = Some (a x))"
definition shared_values where
 "shared_values P a b = interface (shared_scope P) (shared_input a)
   (\<lambda>y _ _ v _. v = b y) (\<lambda>x vs s _ t. quiet s t \<and> shared_input a x vs t)"

lemma shared_source:
 assumes "codec P a"
 shows "source_covered (shared_scope P) (shared_values P a b)"
proof -
 have witness: "\<exists>vs s. shared_scope P vs s \<and> shared_input a x vs s" for x
 proof -
  let ?s = "(undefined::memory)\<lparr>stack_slots := [StackValue (a x)]\<rparr>"
  let ?vs = "[VRef Shared (Place (StackSlot 0) [])]"
  have "P (a x)" using assms unfolding codec_def by blast
  then have "shared_scope P ?vs ?s \<and> shared_input a x ?vs ?s"
    by (simp add: shared_scope_def shared_input_def)
  then show ?thesis by (rule exI[of _ ?vs, OF exI[of _ ?s]])
 qed
 show ?thesis using witness by (simp add: source_covered_def shared_values_def interface_def)
qed
lemma shared_target:
 "codec P a \<Longrightarrow> target_covered (shared_scope P) (shared_values P a b)"
 unfolding target_covered_def shared_values_def interface_def fn_pre_def
 apply (simp only: fn_spec.select_convs simp_thms)
 apply (intro allI impI)
 subgoal for vs s
  unfolding shared_scope_def shared_input_def
  apply (elim exE conjE)
  subgoal for r ps v
   apply (subgoal_tac "\<exists>x. v=a x")
    apply (elim exE)
    apply (rule exI, rule conjI)
     apply (intro exI conjI, assumption, assumption, assumption)
    apply (intro exI conjI, assumption, simp_all)
   by (simp add: codec_def)
  done
 done

lemma quiet_shared:
 assumes "shared_input a x vs s" "quiet s t"
 shows "shared_input a x vs t"
proof -
 obtain k where t: "t = s\<lparr>stack_slots := stack_slots s @ replicate k StackDead\<rparr>"
   using assms(2) unfolding quiet_def by (cases s, cases t) auto
 obtain r ps where vs: "vs=[VRef Shared (Place r ps)]" and read:
   "Option.bind (root_value s r) (project_value ps) = Some (a x)"
   using assms(1) unfolding shared_input_def by blast
 show ?thesis unfolding t shared_input_def
   by (rule exI[of _ r], rule exI[of _ ps], rule conjI[OF vs dispatch_read_append[OF read]])
qed

lemma shared_entry:
 assumes prep: "prepare_call ge p ts = Some (env,m,theta,ps,body)"
    and step: "\<And>x s r path. Option.bind (root_value s r) (project_value path) = Some (a x) \<Longrightarrow>
      reaches (\<lambda>k. finish_call (run_body k (eval_fuel k) env m theta ps body [VRef Shared (Place r path)])) s
        (\<lambda>v t. v = b (f x) \<and> quiet s t)"
 shows "instance_refinement ge p ts f (shared_values P a b)"
proof (unfold shared_values_def, rule domain_entry[OF prep])
 fix x vs s
 assume "shared_scope P vs s" and inp: "shared_input a x vs s"
 obtain r path where vs: "vs = [VRef Shared (Place r path)]" and read:
   "Option.bind (root_value s r) (project_value path) = Some (a x)"
   using inp unfolding shared_input_def by blast
 show "reaches (\<lambda>k. finish_call (run_body k (eval_fuel k) env m theta ps body vs)) s
   (\<lambda>v t. v=b (f x) \<and> quiet s t \<and> shared_input a x vs t)"
   apply (rule reaches_weaken[where P="\<lambda>v t. v=b (f x) \<and> quiet s t"])
    apply (subst vs, rule step[OF read])
   using quiet_shared[OF inp] by blast
qed

lemma clone_shared_var:
 assumes lookup: "map_of (variables fr) uid = Some p"
  and read: "run (read_place p) s = (ResVal (VRef Shared q),s)"
  and field: "run (read_place q) s = (ResVal v,s)"
  and clone: "reaches (\<lambda>k. clone_val k v) s Q"
 shows "tv_expr_at ge fr
   (Expr (EMethod (Expr (EUnOp OpDeref (Expr (EVar (Local n uid)) ann)) (Some ty))
                 SYM_CLONE [] [] (Some [SYM_CLONE])) (Some ty)) s Q"
proof -
 have same: "clone_receiver k ty ty x = clone_val k x" for k x by (cases k) simp_all
 show ?thesis
   apply (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors same)
   apply (rule reaches_bind, rule reaches_bind, rule tv_place_deref, rule tv_place_var[OF lookup])
   apply (intro exI conjI, rule read, rule pointer_place.simps)
   by (rule reaches_const[OF field], simp add: same clone)
qed

section \<open>Other resource domains\<close>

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
val project = Attrib.setup_config_bool \<^binding>\<open>tv_shared_project\<close> (K true)
fun shared mode prep equations ctxt =
 let
   fun resume ({context,prems,...}: Subgoal.focus) =
     let
       val extended = TV_Fields.derive @{thm dispatch_read_append} prems
       val paths = if Config.get context project then TV_Fields.derive @{thm project_more} extended else []
       val simp = extended @ paths @ @{thms product_encode_def}
       val clones = @{thms clone_shared_var[unfolded SYM_CLONE_def zero_ast_index_def]}
     in TV_Instance_Value.body mode prep equations []
          {shared=true,extra=simp,loads=clones} context 1 end
 in resolve_tac ctxt [@{thm shared_entry} OF [prep]] THEN'
    TV_Instance_Value.decompose ctxt THEN' Subgoal.FOCUS_PREMS resume ctxt end

fun enter_with entry typed prep shapes ctxt =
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
  rule [entry OF [prep]] THEN'
  full_simp_tac input THEN'
  (REPEAT_DETERM o eresolve_tac ctxt @{thms exE conjE}) THEN'
  (TRY o hyp_subst_tac ctxt) THEN'
  rule @{thms resource_normal_body} THEN' SOLVED' (simp_tac layout) THEN'
  simp_tac layout THEN' (REPEAT_DETERM o bind) THEN' rule @{thms tv_list_nil} THEN'
  simp_tac layout
 end
val enter = enter_with @{thm domain_entry}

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
