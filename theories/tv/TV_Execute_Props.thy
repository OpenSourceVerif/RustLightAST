theory TV_Execute_Props
  imports TV_Refine RustLight_Semantics.RL_Execute
begin

section \<open>Fuel-independent observations for checked instances\<close>

lemma callable_step:
  "callable_place (Suc k) p = (do { v \<leftarrow> read_place p;
     case pointer_place v of None \<Rightarrow> pure_v (p,v) | Some q \<Rightarrow> callable_place k q })"
  by (subst callable_place.simps) simp

lemma callable_mono[tv_struct]:
  "k \<le> l \<Longrightarrow> action_mono (callable_place k p) (callable_place l p)"
  apply (induction k l arbitrary: p rule: fuel_pair_induct)
   apply (simp add: timeout_mono)
  unfolding callable_step by action_structure

lemma loop_mono[tv_struct]:
  "action_mono a b \<Longrightarrow> action_mono c d \<Longrightarrow> action_mono (run_loop_body a c) (run_loop_body b d)"
  unfolding action_mono_def run_loop_body_def
  by (fastforce split: prod.splits outcome.splits rval.splits)

lemma conditions_mono[tv_struct]:
  assumes fuel: "k \<le> l" and ev: "evaluator_mono a b"
  shows "action_mono (run_conditions k a ge fr cs) (run_conditions l b ge fr cs)"
proof (induction cs arbitrary: fr)
  case Nil show ?case by (simp add: action_mono_refl)
next
  case (Cons x cs)
  show ?case using Cons.IH fuel ev
    by (cases x, simp only: run_conditions.simps, action_structure)
qed

lemma args_mono[tv_struct]:
  "k \<le> l \<Longrightarrow> action_mono (bind_args k ge ps xs) (bind_args l ge ps xs)"
  unfolding bind_args_def case_prod_beta by action_structure

lemma body_mono[tv_struct]:
  "k \<le> l \<Longrightarrow> evaluator_mono a b \<Longrightarrow>
   action_mono (run_body k a ge m theta body xs) (run_body l b ge m theta body xs)"
  unfolding run_body_def case_prod_beta Let_def by action_structure

lemma invoke_mono[tv_struct]:
  "k \<le> l \<Longrightarrow> evaluator_mono a b \<Longrightarrow>
   action_mono (invoke k a ge p ts xs) (invoke l b ge p ts xs)"
  unfolding invoke_def case_prod_beta by action_structure

lemma base_mono[tv_struct]:
  "k \<le> l \<Longrightarrow> evaluator_mono a b \<Longrightarrow>
   action_mono (eval_expr_step k a ge fr e) (eval_expr_step l b ge fr e)"
  unfolding eval_expr_step_def Let_def case_prod_beta by action_structure

lemma statement_mono[tv_struct]:
  "k \<le> l \<Longrightarrow> evaluator_mono a b \<Longrightarrow>
   action_mono (eval_stmt_step k a ge fr e) (eval_stmt_step l b ge fr e)"
  unfolding eval_stmt_step_def Let_def case_prod_beta by action_structure

lemma runtime_mono:
  "k \<le> l \<Longrightarrow> evaluator_mono (runtime_fuel k) (runtime_fuel l)"
proof (induction k l rule: fuel_pair_induct)
  case (zero l) show ?case by (simp add: evaluator_mono_def timeout_mono)
next
  case (step k l)
  show ?case
    unfolding runtime_fuel.simps(2) evaluator_mono_def
    apply (intro conjI allI)
    unfolding runtime_step_def evaluator.select_convs runtime_expr_def runtime_place_def
      eval_place_step_def eval_block_step_def runtime_stmt_def eval_arms_step_def
      runtime_path_def checked_index_place_def apply_value_def invoke_method_def
    apply (simp_all only: Let_def case_prod_beta)
    using step by action_structure
qed

theorem execute_mono:
  "k \<le> l \<Longrightarrow> action_mono (execute k ge p ts xs) (execute l ge p ts xs)"
  by (induction k l rule: fuel_pair_induct)
     (simp_all add: execute_def timeout_mono invoke_mono runtime_mono)

theorem execute_determinate:
  assumes "run_action (execute k ge p ts xs) s = (a,t)"
      and "run_action (execute l ge p ts xs) s = (b,u)"
      and "a \<noteq> ResTimeout" "b \<noteq> ResTimeout"
  shows "a = b \<and> t = u"
  using assms execute_mono[of k l ge p ts xs] execute_mono[of l k ge p ts xs]
  unfolding action_mono_def by (cases "k \<le> l") auto


section \<open>Allocation and non-revival invariants\<close>

context evaluator_invariant
begin

lemma preserve_transfer[tv_struct]: "preserves M (transfer ge t p)"
  by (cases t) (simp only: transfer.simps move_place_def; action_structure)+

lemma preserve_capture[tv_struct]: "preserves M (closure_value ge fr mv args rt body)"
  unfolding closure_value_def Let_def case_prod_beta by action_structure

lemma preserve_call_place[tv_struct]: "preserves M (callable_place k p)"
  apply (induction k arbitrary: p)
   apply (simp add: primitives)
  unfolding callable_step by action_structure

lemma preserve_loop[tv_struct]:
  assumes "preserves M body" "preserves M again"
  shows "preserves M (run_loop_body body again)"
proof (unfold preserves_def, intro allI)
  fix s
  obtain r t where eq: "run_action body s = (r,t)" by fastforce
  have st: "M s t" using assms(1)[unfolded preserves_def, rule_format, of s] by (simp add: eq)
  have step: "M s (snd (run_action again t))"
    by (rule trans[OF st]) (use assms(2) in \<open>simp add: preserves_def\<close>)
  show "M s (snd (run_action (run_loop_body body again) s))"
    by (cases r) (auto simp: run_loop_body_def eq st step split: rval.splits)
qed

lemma preserve_conditions[tv_struct]:
  assumes ev: "evaluator_preserves M a"
  shows "preserves M (run_conditions k a ge fr cs)"
proof (induction cs arbitrary: fr)
  case Nil show ?case by (simp add: primitives)
next
  case (Cons x cs)
  show ?case using Cons.IH ev
    by (cases x, simp only: run_conditions.simps, action_structure)
qed

lemma preserve_args[tv_struct]: "preserves M (bind_args k ge ps xs)"
  unfolding bind_args_def case_prod_beta by action_structure

lemma preserve_body[tv_struct]:
  "evaluator_preserves M a \<Longrightarrow> preserves M (run_body k a ge m theta body xs)"
  unfolding run_body_def case_prod_beta Let_def by action_structure

lemma preserve_invoke[tv_struct]:
  "evaluator_preserves M a \<Longrightarrow> preserves M (invoke k a ge p ts xs)"
  unfolding invoke_def case_prod_beta by action_structure

lemma preserve_base[tv_struct]:
  "evaluator_preserves M a \<Longrightarrow> preserves M (eval_expr_step k a ge fr e)"
  unfolding eval_expr_step_def Let_def case_prod_beta by action_structure

lemma preserve_statement[tv_struct]:
  "evaluator_preserves M a \<Longrightarrow> preserves M (eval_stmt_step k a ge fr e)"
  unfolding eval_stmt_step_def Let_def case_prod_beta by action_structure

lemma runtime_preserves: "evaluator_preserves M (runtime_fuel k)"
proof (induction k)
  case 0 show ?case by (simp add: evaluator_preserves_def primitives)
next
  case (Suc k)
  show ?case
    unfolding runtime_fuel.simps(2) evaluator_preserves_def
    apply (intro conjI allI)
    unfolding runtime_step_def evaluator.select_convs runtime_expr_def runtime_place_def
      eval_place_step_def eval_block_step_def runtime_stmt_def eval_arms_step_def
      runtime_path_def checked_index_place_def apply_value_def invoke_method_def
    apply (simp_all only: Let_def case_prod_beta)
    using Suc by action_structure
qed

theorem execute_preserves: "preserves M (execute k ge p ts xs)"
  by (cases k) (simp_all add: execute_def primitives preserve_invoke runtime_preserves)
end

lemmas execute_grows = growth.execute_preserves
lemmas execute_keeps_dead = retirement.execute_preserves
lemmas execute_keeps_heap_dead = heap_retirement.execute_preserves

section \<open>Connection to the existing stable-witness judgment\<close>

abbreviation tv_instance_at where
  "tv_instance_at ge p ts xs \<equiv> reaches (\<lambda>k. execute k ge p ts xs)"

lemma instance_reaches_iff:
  "tv_instance_at ge p ts xs s Q \<longleftrightarrow>
   (\<exists>k v t. run_action (execute k ge p ts xs) s = (ResVal v,t) \<and> Q v t)"
proof
  assume "tv_instance_at ge p ts xs s Q"
  then show "\<exists>k v t. run_action (execute k ge p ts xs) s = (ResVal v,t) \<and> Q v t"
    unfolding reaches_def runs_def by (metis order_refl)
next
  assume "\<exists>k v t. run_action (execute k ge p ts xs) s = (ResVal v,t) \<and> Q v t"
  then obtain k v t where step: "run_action (execute k ge p ts xs) s = (ResVal v,t)"
    and post: "Q v t" by blast
  show "tv_instance_at ge p ts xs s Q"
    by (rule reaches_from_run[where v=v and t=t], rule runs_monoI[where n=k], rule step, erule execute_mono, rule post)
qed

lemma instance_new_slots_dead:
  assumes link: "function_context ge p \<noteq> None"
    and ok: "run_action (execute k ge p ts xs) s = (ResVal v,t)"
    and start: "length (stack_slots s) \<le> i" and end_slot: "i < length (stack_slots t)"
  shows "at_nat (stack_slots t) i = Some Dead"
proof -
  have "\<exists>u. t = cleanup_from (length (stack_slots s)) u"
    using ok link
    by (cases k; cases "prepare_instance ge p ts";
        auto simp: execute_def invoke_def run_body_def bind_v_def pure_v_def emit_def
             split: prod.splits option.splits dest: finish_callE)
  then obtain u where t: "t = retire_from (length (stack_slots s)) u"
    unfolding cleanup_from_def by blast
  have "i < length (stack_slots u)" using end_slot t by (simp add: retire_shape)
  then show ?thesis unfolding t by (rule retire_after[OF start])
qed

end
