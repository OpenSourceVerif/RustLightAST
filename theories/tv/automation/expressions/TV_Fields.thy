theory TV_Fields imports TV_Predicate
begin
section \<open>Constructor fields after a guard\<close>

text \<open>Check a tuple constructor in callee position, with its actual type
  arguments and field count. Its temporary callable value remains on the
  stack during evaluation of the operands.\<close>

abbreviation ctor_value where
 "ctor_value p ts \<equiv> (if ts=[] then VFunction p else VInstance p ts)"
abbreviation ctor_state where
 "ctor_state s p ts \<equiv> s\<lparr>stack_slots:=stack_slots s @ [StackValue (ctor_value p ts)]\<rparr>"

lemma instance_fields:
  assumes nofn: "function_context ge p = None" and prep: "prepare_call ge p ts = None"
    and nc: "map_of (const_table ge) p = None"
    and ctor: "map_of (ctor_table ge) p = Some (adt,FTuple fs)"
    and args: "tv_args_at ge fr es (ctor_state s p ts) (\<lambda>vs t. length vs = length fs \<and> Q (VCtor adt (last p) vs) t)"
  shows "tv_expr_at ge fr (Expr (ECall (Expr (EPath (PathRef raw (Some p)) ts)
          (Some ft)) [] es) (Some ty)) s Q"
proof -
  let ?j = "Place (StackSlot (length (stack_slots s))) []"
  let ?u = "ctor_state s p ts"
  have ptr: "tv_place_at ge fr (Expr (EPath (PathRef raw (Some p)) ts) (Some ft)) s
    (\<lambda>q t. q = ?j \<and> t = ?u)"
    by (rule tv_place_rvalue, simp, rule expr_stepI)
       (simp add: Let_def eval_expr_step_def eval_path_def nofn nc ctor)
  have get: "exec (\<lambda>k. callable_place k ?j) ?u (?j,ctor_value p ts) ?u"
    by (rule exec_shift) (simp add: exec_def read_place_def bind_v_def emit_def pure_v_def split: if_splits)
  have result: "reaches (\<lambda>k. apply_value k (eval_fuel k) ge ?j (ctor_value p ts) xs) t Q"
    if q: "length xs = length fs \<and> Q (VCtor adt (last p) xs) t" for xs t
  proof -
    have e: "reaches (\<lambda>k. eval_call_at (eval_fuel k) ge p ts xs) t Q"
      apply (rule reaches_shift)
      apply (simp only: eval_fuel.simps eval_step_def evaluator.select_convs, rule reaches_finish_call)
      by (simp add: eval_call_step_def prep nofn ctor q)
    then show ?thesis by (cases ts) (simp_all add: apply_value_def)
  qed
  show ?thesis
    apply (rule expr_stepI, simp add: Let_def eval_expr_step_def nofn tv_selectors del: callable_place.simps operands.simps)
    apply (rule reaches_bind, rule reaches_weaken[OF ptr], elim conjE, hypsubst)
    apply (rule reaches_bind, rule reaches_from_exec[OF get])
    apply (simp only: prod.case)
    apply (rule reaches_bind, simp only: reaches_operands)
    by (rule reaches_weaken[OF args], rule result, assumption)
qed

lemma guard_clean:
 assumes st: "stack_slots t=stack_slots s @ replicate k StackDead"
 shows "cleanup_from (length (stack_slots s)) t=t"
 using st by (cases t) (auto simp: cleanup_from_def retire_from_def retire_dead_power)

lemma guard_memory:
 assumes "guard_result s b t" "stack_slots t=stack_slots s @ replicate k StackDead" "heap_cells t=heap_cells s"
 shows "t=s\<lparr>stack_slots:=stack_slots s @ replicate k StackDead\<rparr>"
 using assms by (cases s, cases t) auto

lemma allocated_args:
 assumes ret: "fresh_result P p t v" and eff: "box_effect p {} t" and law: "exclusive_shape P"
 and post: "\<And>z. fresh_result (unique_box P) p z (VBox (length (heap_cells t))) \<Longrightarrow>
          box_effect p {} z \<Longrightarrow> tv_args_at ge fr es z Q"
 shows "tv_args_at ge fr es (t\<lparr>heap_cells:=heap_cells t @ [BoxValue v]\<rparr>) Q"
 by (rule post[OF box_result_alloc(2)[OF law eff ret] box_result_alloc(1)[OF law eff ret]])

lemma fresh_last:
 "fresh_result P s t v \<Longrightarrow> \<exists>F. unique_fields [P] t F [v] \<and> F \<subseteq> fresh_heap s"
 unfolding fresh_result_def by (auto simp: unique_cons_def)
lemma fresh_push:
 "P t {} v \<Longrightarrow> (\<exists>F. unique_fields Ps t F vs \<and> F \<subseteq> fresh_heap s) \<Longrightarrow>
   \<exists>F. unique_fields (P#Ps) t F (v#vs) \<and> F \<subseteq> fresh_heap s"
 by (simp only: unique_fields.simps unique_cons_def, blast)
lemma fresh_build:
 "P=unique_ctor c n Ps \<Longrightarrow> (\<exists>F. unique_fields Ps t F vs \<and> F \<subseteq> fresh_heap s) \<Longrightarrow>
    fresh_result P s t (VCtor c n vs)"
 by (simp add: fresh_result_def unique_ctor_def)
lemma bare_bit: "bit_shape b t {} (VBool b)"
 by (simp add: shape_of_def rel_scalar_def)
lemma bare_ctor:
 "unique_fields Ps t {} vs \<Longrightarrow> unique_ctor c n Ps t {} (VCtor c n vs)"
 by (simp add: unique_ctor_def)
lemma bare_cons:
 "P t {} v \<Longrightarrow> unique_fields Ps t {} vs \<Longrightarrow> unique_fields (P#Ps) t {} (v#vs)"
 by (auto simp: unique_cons_def)
lemma bare_nil: "unique_fields [] t {} []" by simp

ML \<open>
structure TV_Fields =
struct
fun derive r xs = map_filter (fn x => try (fn () => r OF [x]) ()) xs
fun unwrap ctxt =
 let
  fun block ({context,prems,...}:Subgoal.focus) =
   let
    fun next r = derive r prems
    val clean = next @{thm guard_clean}
    val value = maps next (maps next (next @{thm guard_memory}))
    val eq = put_simpset HOL_basic_ss context
    val first = simp_tac (eq addsimps clean)
    val second = simp_tac (eq addsimps value)
    val body = eq addsimps @{thms eval_block_def enter_block.simps stmt.case append.simps list.map concat.simps Let_def if_True simp_thms}
    val rules = resolve_tac context
   in (first THEN' second THEN' (TRY o rules @{thms tv_block}) THEN' simp_tac body THEN' rules @{thms tv_block_nil(1)}) 1 end
 in Subgoal.FOCUS block ctxt end

fun load pats ctxt =
 let
  fun fields ({context,prems,...}:Subgoal.focus) =
   let
    val rule = resolve_tac context
    val layout = maps TV_Match_Dispatch.pieces pats
    val app = derive @{thm dispatch_read_append} prems
    val reads = map (fn th => @{thm project_more} OF [th]) app
    val ss = (context delsimps @{thms builtin_copy.simps}) addsimps (layout @ app @ reads @
       @{thms read_place_def bind_v_def pure_v_def emit_def nth_append Let_def positional_def
         checked_index_def at_index_def index_value_def dispatch_idx shared_copy})
    val solve = SOLVED' (simp_tac ss THEN_ALL_NEW rule @{thms refl})
    fun scalar i st = (rule @{thms same_bit_clone same_nil_clone} ORELSE'
          (rule @{thms same_ctor_clone same_fields_clone} THEN_ALL_NEW scalar)) i st
    val clone = rule @{thms tv_clone_var_exact[unfolded SYM_CLONE_def zero_ast_index_def]} THEN'
        solve THEN' solve THEN' rule @{thms same_clone} THEN' scalar
    val copy = rule @{thms tv_var_copy} THEN' solve THEN' solve THEN' solve
    val deref = rule @{thms predicate_deref} THEN' solve THEN' solve THEN' solve THEN' solve
   in (clone ORELSE' deref ORELSE' copy) 1 end
 in Subgoal.FOCUS fields ctxt end

fun prepare (pats,links) ctxt =
 let
  val rule = resolve_tac ctxt
  val item = rule links
  val ctor = rule @{thms instance_fields} THEN' item THEN' item THEN' item THEN' item
  val field = rule @{thms tv_list_cons} THEN' load pats ctxt
  val tail = rule @{thms tv_list_cons} THEN' rule @{thms tv_box_new}
 in ctor THEN' (REPEAT_DETERM o field) THEN' tail end

fun allocated law ctxt =
 let
  val rule = resolve_tac ctxt
  val frame = eresolve_tac ctxt @{thms allocated_args} THEN' assume_tac ctxt THEN' rule [law]
 in frame THEN' rule @{thms tv_list_nil} THEN' rule @{thms conjI} THEN' SOLVED' (simp_tac ctxt) end



fun finish defs law exact shapes ctxt =
 let
  fun close ({context,prems,concl,...}:Subgoal.focus) =
   let
    val ps = filter (fn th => Thm.nprems_of th=0 andalso can HOLogic.dest_Trueprop (Thm.concl_of th)) prems
    val prop = TV_Forward.conclusion o Thm.prop_of
    fun named h = filter (fn th => TV_Forward.head (prop th) = h) ps
    fun one [a] = a | one _ = raise Option
    val truths = map (fn h => Simplifier.simplify context h RS @{thm guard_equality}) (named "guard_truth")
    val cx = (context delsimps @{thms at_nat.simps}) addsimps truths
    val fresh = one (named "fresh_result")
    val at = TV_Forward.at
    val u = at 2 (prop fresh)
    val run = one (filter (fn h => at 2 (prop h) aconv u) (named "box_effect"))
    (* Rebuild the shape at the actual source result. The final exit step
       still has to discharge the full public postcondition. *)
    val first = at 0 (TV_Forward.conclusion (Thm.term_of concl))
    val shape = fst (Term.dest_comb (at 0 (prop law))) $ at 0 first
    val target = HOLogic.mk_Trueprop (list_comb (@{term fresh_result},[shape,at 1 (prop fresh),u,at 3 first]))
    val norm = Simplifier.simplify cx
    val got = norm fresh
    val rule = resolve_tac cx
    fun build i st = (rule [got] ORELSE' (rule @{thms fresh_last fresh_push bare_bit bare_ctor bare_cons bare_nil} THEN_ALL_NEW build)) i st
    val prove = rule [got] ORELSE' (rule @{thms fresh_build} THEN' rule shapes THEN' (TRY o simp_tac (put_simpset HOL_basic_ss cx addsimps shapes)) THEN' build)
    val goal = Goal.init (Thm.cterm_of context target)
    fun apply_tac tac st = fst (the (Seq.pull (tac st)))
    val shape_goal = apply_tac (simp_tac cx 1) goal
    val result = apply_tac (SOLVED' prove 1) shape_goal
    val ret = norm (Goal.finish context result)
   in simp_tac cx 1 THEN TV_Consume.retire defs law exact law (norm run) ret context ps end
   handle Option => no_tac | THM _ => no_tac | TYPE _ => no_tac | TERM _ => no_tac | Subscript => no_tac
 in Subgoal.FOCUS close ctxt end

fun prove (arg as (_,pats,links,items,defs,legal,law),exact,specs,shapes) ctxt =
 let
   val cx = ctxt |> Splitter.del_split @{thm if_split}
   val rec_call = TV_Recursive_Operands.unary items defs legal law cx
   val close = SOLVED' (finish defs law exact shapes cx)
   val leave = (TRY o allocated law cx) THEN' (TRY o close)
   val more = (TRY o prepare (pats,links) cx) THEN' (TRY o (rec_call THEN' leave))
   val block = unwrap cx THEN' more
 in TV_Guard.prove (arg,exact,specs) ctxt THEN_ALL_NEW (TRY o block) end
end
\<close>

method_setup tv_fields = \<open>
 let val group = Scan.lift (Args.$$$ ":") |-- Attrib.thms
 in Attrib.thm -- Attrib.thm -- Attrib.thm -- Attrib.thm -- group -- group -- group -- group -- group -- group >>
   (fn (((((((((prep,legal),laws),exact),patterns),links),items),defs),specs),shapes) => fn ctxt =>
    SIMPLE_METHOD' (TV_Fields.prove ((prep,patterns,links,items,defs,legal,laws),exact,specs,shapes) ctxt))
 end\<close>
end
