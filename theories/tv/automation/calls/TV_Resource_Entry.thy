theory TV_Resource_Entry
  imports "RustLight_TV_Direct.TV_Forward"
begin

section \<open>Opening a fixed entry without choosing a new contract\<close>

lemma resource_exec_Suc:
  "exec A s v t \<longleftrightarrow> exec (\<lambda>k. A (Suc k)) s v t"
  apply (intro iffI)
   subgoal unfolding exec_def by (meson le_SucI)
  by (rule exec_shift)

lemma resource_prepared_exec:
  assumes prep: "prepare_call ge p [] = Some (env,m,theta,ps,b)"
  shows "exec (\<lambda>k. eval_call k ge p vs) s v t \<longleftrightarrow>
    exec (\<lambda>k. finish_call (run_body k (eval_fuel k) env m theta ps b vs)) s v t"
proof -
  have step: "eval_call (Suc k) ge p vs =
    finish_call (run_body k (eval_fuel k) env m theta ps b vs)" for k
    by (simp only: eval_call_def eval_fuel.simps eval_step_def evaluator.select_convs
        eval_call_step_def prep option.case prod.case)
  show ?thesis using resource_exec_Suc[of "\<lambda>k. eval_call k ge p vs" s v t]
    by (simp only: step)
qed

text \<open>An execution refinement quantifies over related input pairs.
  Opening a prepared call preserves that quantification. In particular the
  proof below needs neither direction of input coverage.\<close>
lemma resource_refinement_iff:
  assumes prep: "prepare_call ge p [] = Some (env,m,theta,ps,b)"
  shows "fn_refinement ge p f (interface C I Out E) \<longleftrightarrow>
    (\<forall>x vs. rel_hoare (\<lambda>s. C vs s \<and> I x vs s) (f x)
       (\<lambda>k. finish_call (run_body k (eval_fuel k) env m theta ps b vs))
       (\<lambda>s y v t. Out y vs s v t \<and> E x vs s v t))"
  unfolding rel_api rel_hoare_def resource_prepared_exec[OF prep, symmetric]
  by (simp only: fn_pre_def fn_post_def interface_def fn_spec.select_convs simp_thms)

lemma resource_entry_iff:
  assumes prep: "prepare_call ge p [] = Some (env,m,theta,ps,b)"
    and cover: "\<forall>vs s. C vs s \<longrightarrow> (\<exists>x. I x vs s)"
  shows "validates_entry ge p C f (interface C I Out E) \<longleftrightarrow>
    (\<forall>x vs. rel_hoare (\<lambda>s. C vs s \<and> I x vs s) (f x)
       (\<lambda>k. finish_call (run_body k (eval_fuel k) env m theta ps b vs))
       (\<lambda>s y v t. Out y vs s v t \<and> E x vs s v t))"
  unfolding validates_entry_def resource_refinement_iff[OF prep]
  using cover by (auto simp: target_covered_def fn_pre_def interface_def)

text \<open>The next rule is sufficient for bodies that complete normally.
  Early returns can instead be handled directly under run_body in the equivalence.\<close>

abbreviation resource_parameters where
  "resource_parameters k env \<equiv>
    (\<lambda>((pat,t),x). do {p \<leftarrow> alloc_slot (StackValue x); bind_value k env pat t p})"

lemma resource_normal_body:
  assumes arity: "length ps = length vs"
    and body: "reaches (\<lambda>k. list_v (resource_parameters k env) (zip ps vs)) s
      (\<lambda>groups u. tv_body_at (enter_block env m b)
        \<lparr>variables=concat groups, lexical_module=m, tenv=theta\<rparr> b u
        (\<lambda>v z. R v (cleanup_from (length (stack_slots s)) z)))"
  shows "reaches (\<lambda>k. finish_call (run_body k (eval_fuel k) env m theta ps b vs)) s R"
  apply (rule reaches_finish_call)
  unfolding run_body_def Let_def bind_args_def
  apply (simp only: arity HOL.simp_thms if_False)
  apply (rule reaches_catch, rule reaches_bind, rule reaches_bind)
  using body by simp

lemma resource_var_step:
  assumes "intact x"
  shows "exec (\<lambda>k. resource_parameters k ge ((PVar mode (Local n uid),t),x)) s
    [(uid,Place (StackSlot (Suc (length (stack_slots s)))) [])] (parameter_memory ge t x s)"
  apply (rule exec_shift)
  using assms by (cases t; simp add: exec_def bind_value_def commit_bindings_def read_or_move_def
    move_place_def read_place_def alloc_slot_def bind_v_def pure_v_def emit_def parameter_memory_def
    list_update_append split: if_splits)

lemma resource_var:
  "intact x \<Longrightarrow>
   reaches (\<lambda>k. list_v (resource_parameters k env) rest) (parameter_memory env t x s)
     (\<lambda>groups. Q ([(uid,Place (StackSlot (Suc (length (stack_slots s)))) [])] # groups)) \<Longrightarrow>
   reaches (\<lambda>k. list_v (resource_parameters k env) (((PVar mode (Local n uid),t),x)#rest)) s Q"
  by (rule tv_list_cons, rule reaches_from_exec, rule resource_var_step, assumption+)

lemma resource_pointwise:
  "(\<And>s. C s \<Longrightarrow> I s \<Longrightarrow> reaches A s (Q s e)) \<Longrightarrow>
   rel_hoare (\<lambda>s. C s \<and> I s) e A Q"
  unfolding rel_hoare_def reaches_def by blast

text \<open>Both alternatives of ECall matter here. In particular, a constructor
  can be invoked through a path with no function_context entry.\<close>
lemma resource_call:
  "item_callee ge f \<Longrightarrow>
   tv_expr_at ge fr f s (\<lambda>v t. tv_args_at ge fr es t (\<lambda>xs u.
     reaches (\<lambda>k. case v of VFunction p \<Rightarrow> eval_call_at (eval_fuel k) ge p [] xs
       | VInstance p ts \<Rightarrow> eval_call_at (eval_fuel k) ge p ts xs | _ \<Rightarrow> emit ResStuck) u Q)) \<Longrightarrow>
   tv_expr_at ge fr (Expr (ECall f [] es) (Some ty)) s Q"
  apply (rule expr_stepI)
  apply (simp add: Let_def eval_expr_step_def tv_selectors)
  apply (rule reaches_bind)
  apply (erule reaches_weaken)
  apply (rule reaches_bind)
  by (simp only: reaches_operands)

lemma resource_value_call:
  "\<not> item_callee ge f \<Longrightarrow>
   tv_place_at ge fr f s (\<lambda>a t. reaches (\<lambda>k. callable_place k a) t
      (\<lambda>pv u. case pv of (p,v) \<Rightarrow> tv_args_at ge fr es u (\<lambda>xs w.
       reaches (\<lambda>k. apply_value k (eval_fuel k) ge p v xs) w Q))) \<Longrightarrow>
   tv_expr_at ge fr (Expr (ECall f [] es) (Some ty)) s Q"
  apply (rule expr_stepI)
  apply (simp add: Let_def eval_expr_step_def tv_selectors)
  apply (rule reaches_bind, erule reaches_weaken, rule reaches_bind, erule reaches_weaken)
  subgoal for a t pv u by (cases pv, simp, rule reaches_bind, simp)
  done

lemma resource_let:
  "typeof_expr e = Some ty \<Longrightarrow>
   tv_place_at ge fr e s (\<lambda>p u. reaches (\<lambda>k. bind_value k ge pat ty p) u
      (\<lambda>bs z. Q (enter_scope fr bs) (end_let (extends_borrow e) (length (stack_slots s)) (length bs) z))) \<Longrightarrow>
   tv_stmt_at ge fr (SLet pat ann (Some e)) s Q"
  by (cases ann; rule stmt_stepI; simp add: eval_stmt_step_def tv_selectors;
      rule reaches_bind; rule reaches_scope; rule reaches_bind; erule reaches_weaken; erule reaches_weaken; simp)

text \<open>Register facts with the interface that owns them. No body theorem
  or result of validating an entry is required. The caller supplies any
  additional static link facts explicitly. The combined method requires an explicit classification of a direct
  outer call. Use resource_entry or resource_bind separately to stop earlier.\<close>
named_theorems tv_entry_cover and tv_entry_input and tv_entry_intact

ML \<open>
structure TV_Resource_Entry =
struct
fun validated_entry (prep, rules) ctxt =
  resolve_tac ctxt [@{thm resource_entry_iff} OF [prep] RS @{thm iffD2}]
  THEN' (REPEAT_DETERM o resolve_tac ctxt @{thms allI impI})
  THEN' SOLVED' (resolve_tac ctxt rules THEN_ALL_NEW assume_tac ctxt)
  THEN' (REPEAT_DETERM o resolve_tac ctxt @{thms allI})

fun refinement prep ctxt =
  resolve_tac ctxt [@{thm resource_refinement_iff} OF [prep] RS @{thm iffD2}]
  THEN' (REPEAT_DETERM o resolve_tac ctxt @{thms allI})

fun entry (prep, rules) ctxt =
  refinement prep ctxt ORELSE' validated_entry (prep, rules) ctxt

fun bind (input, facts) ctxt =
 let
   val layout = put_simpset HOL_basic_ss ctxt addsimps
     @{thms list.size zip_Cons_Cons zip_Nil concat.simps append.simps}
   val check = ctxt addsimps facts
   val single = resolve_tac ctxt @{thms resource_var} THEN' SOLVED' (asm_full_simp_tac check)
 in
   resolve_tac ctxt @{thms resource_pointwise} THEN'
   dresolve_tac ctxt [input RS @{thm iffD1}] THEN'
   (REPEAT_DETERM o eresolve_tac ctxt @{thms exE conjE}) THEN'
   hyp_subst_tac ctxt THEN'
   resolve_tac ctxt @{thms resource_normal_body} THEN'
   SOLVED' (simp_tac layout) THEN' simp_tac layout THEN'
   (REPEAT_DETERM o single) THEN' resolve_tac ctxt @{thms tv_list_nil} THEN'
   simp_tac layout
 end

val heads = @{thms tv_match_arm tv_if tv_box_new tv_ctor tv_block
    tv_tuple tv_short_and tv_short_or tv_stmt_let_var resource_let tv_stmt_expr}
fun block ctxt = resolve_tac ctxt @{thms tv_block_nil(1) tv_block_cons}
fun step ctxt = resolve_tac ctxt (@{thms resource_call resource_value_call} @ heads)
fun start (prep, links) ctxt =
 let
   val covers = Named_Theorems.get ctxt \<^named_theorems>\<open>tv_entry_cover\<close>
   val inputs = Named_Theorems.get ctxt \<^named_theorems>\<open>tv_entry_input\<close>
   val facts = Named_Theorems.get ctxt \<^named_theorems>\<open>tv_entry_intact\<close>
   val local_var = resolve_tac ctxt @{thms tv_place_var} THEN'
     SOLVED' (simp_tac ctxt THEN_ALL_NEW resolve_tac ctxt @{thms refl})
   val side = SOLVED' (resolve_tac ctxt @{thms typeof_expr.simps})
   val call = resolve_tac ctxt @{thms resource_call resource_value_call} THEN'
     SOLVED' (resolve_tac ctxt links)
 in
   entry (prep,covers) ctxt THEN' FIRST' (map (fn th => bind (th,facts) ctxt) inputs) THEN'
   block ctxt THEN' (call ORELSE' (resolve_tac ctxt heads THEN_ALL_NEW (TRY o (side ORELSE' local_var))))
 end
end
\<close>

method_setup resource_entry = \<open>TV_Forward.parser >>
  (fn args => fn ctxt => SIMPLE_METHOD' (TV_Resource_Entry.entry args ctxt))\<close>
method_setup resource_bind = \<open>TV_Forward.parser >>
  (fn args => fn ctxt => SIMPLE_METHOD' (TV_Resource_Entry.bind args ctxt))\<close>
method_setup resource_start = \<open>TV_Forward.parser >>
  (fn args => fn ctxt => SIMPLE_METHOD' (TV_Resource_Entry.start args ctxt))\<close>

end
