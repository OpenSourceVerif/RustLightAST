theory TV_Execute_Props
  imports TV_Refine
begin

section \<open>Fuel-independent observations for checked instances\<close>

theorem eval_call_with_types_mono:
  "k \<le> l \<Longrightarrow> action_mono (eval_call_with_types k ge p ts xs) (eval_call_with_types l ge p ts xs)"
  unfolding eval_call_with_types_def by (rule evaluator_mono_call[OF eval_fuel_mono])

theorem eval_call_with_types_determinate:
  assumes "execute (eval_call_with_types k ge p ts xs) s = (a,t)"
      and "execute (eval_call_with_types l ge p ts xs) s = (b,u)"
      and "a \<noteq> ResTimeout" "b \<noteq> ResTimeout"
  shows "a = b \<and> t = u"
  using assms eval_call_with_types_mono[of k l ge p ts xs] eval_call_with_types_mono[of l k ge p ts xs]
  unfolding action_mono_def by (cases "k \<le> l") auto


section \<open>Allocation and non-revival invariants\<close>

context evaluator_invariant
begin

theorem eval_call_with_types_preserves: "preserves M (eval_call_with_types k ge p ts xs)"
  unfolding eval_call_with_types_def by (rule extends_call_at[OF eval_fuel_preserves])
end

lemmas eval_call_with_types_grows = growth.eval_call_with_types_preserves
lemmas eval_call_with_types_keeps_dead = retirement.eval_call_with_types_preserves
lemmas eval_call_with_types_keeps_heap_dead = heap_retirement.eval_call_with_types_preserves

section \<open>Connection to the stable-witness judgment\<close>

abbreviation tv_instance_at where
  "tv_instance_at ge p ts xs \<equiv> reaches (\<lambda>k. eval_call_with_types k ge p ts xs)"

lemma instance_no_types: "tv_instance_at ge p [] xs = tv_call_at ge p xs"
  by (simp only: eval_call_with_types_no_types)

text \<open>After successful preparation, the type arguments have done
  their work. Both frontend paths, and every instantiation, use this same
  call rule with the defining scope, substitution and block.\<close>
lemma eval_call_with_types_prepared:
  assumes "prepare_call ge p ts = Some (scope,m,theta,params,b)"
  shows "eval_call_with_types (Suc k) ge p ts xs =
    finish_call (run_body k (eval_fuel k) scope m theta params b xs)"
  by (simp add: eval_call_with_types_def eval_step_def eval_call_step_def assms)

lemma instance_bodyI:
  assumes prepared: "prepare_call ge p ts = Some (scope,m,theta,params,b)"
      and body: "reaches (\<lambda>k. run_body k (eval_fuel k) scope m theta params b xs) s
        (\<lambda>v t. Q v (cleanup_from (length (stack_slots s)) t))"
  shows "tv_instance_at ge p ts xs s Q"
  apply (rule reaches_shift)
  unfolding eval_call_with_types_prepared[OF prepared]
  by (rule reaches_finish_call[OF body])

lemma instance_reaches_iff:
  "tv_instance_at ge p ts xs s Q \<longleftrightarrow>
   (\<exists>k v t. execute (eval_call_with_types k ge p ts xs) s = (ResVal v,t) \<and> Q v t)"
proof
  assume "tv_instance_at ge p ts xs s Q"
  then show "\<exists>k v t. execute (eval_call_with_types k ge p ts xs) s = (ResVal v,t) \<and> Q v t"
    unfolding reaches_def runs_def by (metis order_refl)
next
  assume "\<exists>k v t. execute (eval_call_with_types k ge p ts xs) s = (ResVal v,t) \<and> Q v t"
  then obtain k v t where step: "execute (eval_call_with_types k ge p ts xs) s = (ResVal v,t)"
    and post: "Q v t" by blast
  show "tv_instance_at ge p ts xs s Q"
    by (rule reaches_from_run[where v=v and t=t], rule runs_monoI[where n=k], rule step, erule eval_call_with_types_mono, rule post)
qed

lemma instance_new_slots_dead:
  assumes ok: "execute (eval_call_with_types k ge p ts xs) s = (ResVal v,t)"
    and start: "length (stack_slots s) \<le> i" and end_slot: "i < length (stack_slots t)"
  shows "at_nat (stack_slots t) i = Some StackDead"
proof -
  have "\<exists>u. t = cleanup_from (length (stack_slots s)) u"
    using ok by (cases k) (auto simp: eval_call_with_types_def timeout_evaluator_def eval_step_def emit_def dest: finish_callE)
  then obtain u where t: "t = retire_from (length (stack_slots s)) u"
    unfolding cleanup_from_def by blast
  have "i < length (stack_slots u)" using end_slot t by (simp add: retire_shape)
  then show ?thesis unfolding t by (rule retire_after[OF start])
qed

end
