theory TV_Guard imports TV_Destructure
begin

section \<open>Boolean callees in guards and short-circuit operands\<close>

text \<open>Discharge a clone of an immutable constructor tree structurally.
  Every field must support exact cloning in the same memory.\<close>

lemma same_bit_clone: "exec (\<lambda>k. clone_val k (VBool b)) s (VBool b) s"
 by (rule exec_shift, simp add: pure_v_def emit_def)
lemma same_nil_clone: "exec (\<lambda>k. list_v (clone_val k) []) s [] s"
 by (simp add: pure_v_def emit_def)
lemma same_fields_clone:
 "exec (\<lambda>k. clone_val k a) s a s \<Longrightarrow> exec (\<lambda>k. list_v (clone_val k) xs) s xs s \<Longrightarrow>
  exec (\<lambda>k. list_v (clone_val k) (a#xs)) s (a#xs) s"
 by (rule exec_list_cons)
lemma same_ctor_clone:
 "exec (\<lambda>k. list_v (clone_val k) xs) s xs s \<Longrightarrow>
  exec (\<lambda>k. clone_val k (VCtor p n xs)) s (VCtor p n xs) s"
 by (rule exec_shift, simp only: clone_val.simps rval.case, rule exec_bind, assumption, rule exec_pure)
lemma same_clone:
 "exec (\<lambda>k. clone_val k v) s v s \<Longrightarrow> Q v s \<Longrightarrow> reaches (\<lambda>k. clone_val k v) s Q"
 by (rule reaches_from_exec)
lemma bit_fresh:
 "fresh_result (bit_shape b) s t v \<longleftrightarrow> v=VBool b"
 by (simp add: fresh_result_def shape_of_def rel_scalar_def)

text \<open>The helper can leave arbitrarily many dead slots. Its Boolean
  observation and unchanged heap are required on both paths.\<close>

definition guard_result where
 "guard_result s b t \<longleftrightarrow> box_effect s {} t \<and> fresh_result (bit_shape b) s t (VBool b)"
lemma guard_after:
 assumes "guard_result s b t" "box_effect t {} u" "fresh_result (bit_shape x) t u v"
 shows "box_effect s {} u \<and> fresh_result (bit_shape x) s u v"
 using assms by (auto simp: guard_result_def bit_fresh intro: transfer_fresh)
definition guard_truth where "guard_truth b a \<longleftrightarrow> (b=a)"
lemma guard_equality: "guard_truth b a \<Longrightarrow> b=a" by (simp add: guard_truth_def)

lemma guard_split:
 assumes call: "tv_call_at ge p vs s (\<lambda>v t. v=VBool b \<and>
       (\<exists>k. stack_slots t=stack_slots s @ replicate k StackDead) \<and> heap_cells t=heap_cells s)"
 and yes: "\<And>t k. guard_truth b True \<Longrightarrow> guard_result s True t \<Longrightarrow>
             stack_slots t=stack_slots s @ replicate k StackDead \<Longrightarrow> heap_cells t=heap_cells s \<Longrightarrow> Q (VBool True) t"
 and no: "\<And>t k. guard_truth b False \<Longrightarrow> guard_result s False t \<Longrightarrow>
             stack_slots t=stack_slots s @ replicate k StackDead \<Longrightarrow> heap_cells t=heap_cells s \<Longrightarrow> Q (VBool False) t"
 shows "tv_call_at ge p vs s Q"
proof (rule reaches_weaken[OF call])
 fix v and t :: memory assume "v=VBool b \<and> (\<exists>k. stack_slots t=stack_slots s @ replicate k StackDead) \<and> heap_cells t=heap_cells s"
 then obtain k where a: "v=VBool b" "stack_slots t=stack_slots s @ replicate k StackDead" "heap_cells t=heap_cells s" by blast
 have e: "guard_result s c t" for c using a by (auto simp: guard_result_def bit_fresh box_effect_def)
 show "Q v t" unfolding a(1) by (cases b) (auto intro: yes[OF _ e a(2,3)] no[OF _ e a(2,3)] simp: guard_truth_def)
qed
lemma guard_read:
 assumes "Option.bind (root_value s r) (project_value ps) = Some x"
   "stack_slots t=stack_slots s @ us" "heap_cells t=heap_cells s @ cs"
 shows "Option.bind (root_value (t\<lparr>stack_slots:=stack_slots t @ slots\<rparr>) r) (project_value ps) = Some x"
 by (rule dispatch_read_append) (use assms in \<open>cases r, auto simp: nth_append split: if_splits\<close>)
ML \<open>
structure TV_Guard =
struct
fun select ctxt =
 let val rule = resolve_tac ctxt
 in rule @{thms tv_if tv_short_or tv_short_and} end

fun argument items ctxt =
 let
  fun enter ({context,prems,...}: Subgoal.focus) =
   let
    val rule = resolve_tac context
    val ss = context addsimps (filter (fn h => Thm.nprems_of h = 0) prems @
       @{thms read_place_def bind_v_def pure_v_def emit_def nth_append parameter_memory_def list_update_append Let_def})
    val solve = SOLVED' (simp_tac ss THEN_ALL_NEW rule @{thms refl})
    fun scalar i st = (rule @{thms same_bit_clone same_nil_clone} ORELSE'
           (rule @{thms same_ctor_clone same_fields_clone} THEN_ALL_NEW scalar)) i st
    val clone = rule @{thms tv_clone_var_exact[unfolded SYM_CLONE_def zero_ast_index_def]} THEN'
        solve THEN' solve THEN' rule @{thms same_clone} THEN' scalar
    val copy = rule @{thms tv_var_copy} THEN' solve THEN' solve THEN' solve
   in (rule @{thms item_operands} THEN' rule items THEN' rule @{thms singleton_operand} THEN'
      (clone ORELSE' copy)) 1 end
 in Subgoal.FOCUS enter ctxt end

fun invoke specs ctxt =
 let
  fun enter ({context,prems,...}:Subgoal.focus) =
   let
    val ps = filter (fn h => Thm.nprems_of h=0 andalso TV_Forward.head (TV_Forward.conclusion (Thm.prop_of h)) = "eq") prems
    fun derive rule = map_filter (fn h => try (fn () => rule OF [h]) ()) ps
    val append = derive @{thm dispatch_read_append}
    val ext = maps derive (maps derive (map (fn a => @{thm guard_read} OF [a]) append))
    val reads = maps (fn h => the_list (try (fn () => @{thm project_more} OF [h]) ()))
      (append @ ext)
    val ss = context addsimps (reads @ @{thms positional_def index_value_def checked_index_def at_index_def dispatch_idx})
    val rule = resolve_tac context
    val solve = SOLVED' (simp_tac ss THEN_ALL_NEW rule @{thms refl})
    fun use_call th = rule [th RS @{thm guard_split}] THEN'
        (fn i => EVERY (replicate (Thm.nprems_of th) (solve i)))
   in FIRST' (map use_call specs) 1 end
 in Subgoal.FOCUS enter ctxt end

fun branch ctxt =
 let
  val rule = resolve_tac ctxt
  val ss = put_simpset HOL_basic_ss ctxt addsimps @{thms Let_def option.case}
  fun take r = rule [r] THEN' rule @{thms conjI} THEN' rule @{thms refl}
 in simp_tac ss THEN' (take @{thm disjI1} ORELSE' take @{thm disjI2}) end

fun step items specs ctxt =
 select ctxt THEN' argument items ctxt THEN' invoke specs ctxt THEN_ALL_NEW branch ctxt

fun finish defs law exact ctxt =
 let
  fun close ({context,prems,...}:Subgoal.focus) =
   let
    val ps = filter (fn th => Thm.nprems_of th=0 andalso can HOLogic.dest_Trueprop (Thm.concl_of th)) prems
    fun named h = filter (fn th => TV_Forward.head (TV_Forward.conclusion (Thm.prop_of th)) = h) ps
    fun one [x] = x | one _ = raise Option
    val guard = one (named "guard_result")
    val summary =
       (case named "box_effect" of
           [] => Local_Defs.unfold context @{thms guard_result_def} guard
         | [e] => @{thm guard_after} OF [guard,e,one (named "fresh_result")]
         | _ => raise Option)
    val eff = summary RS @{thm conjunct1}
    val result = summary RS @{thm conjunct2}
    val same = result RS (@{thm bit_fresh} RS @{thm iffD1})
    val rule = resolve_tac context
    val bool = TRY (rule @{thms exI} 1 THEN rule @{thms conjI} 1 THEN rule [same] 1)
    (* Keep the source decision opaque until the return. In particular a
       false disjunction must not rewrite the original input fields. *)
    val facts = map (fn h => Simplifier.simplify context h RS @{thm guard_equality}) (named "guard_truth")
    val ss = context delsimps @{thms disj_assoc conj_assoc at_nat.simps}
    val clean = ss addsimps (facts @ @{thms disj_assoc[symmetric] conj_assoc[symmetric]})
   in bool THEN simp_tac clean 1 THEN TV_Consume.retire defs law exact @{thm bit_exclusive} eff result context ps end
   handle Option => no_tac | THM _ => no_tac
 in Subgoal.FOCUS close ctxt end

fun prove (arg as (_,_,_,items,defs,legal,law),exact,specs) ctxt =
 let
   val cx = ctxt |> Splitter.del_split @{thm if_split}
   val rec_call = TV_Recursive_Operands.unary items defs legal law cx
   val close = SOLVED' (finish defs law exact cx)
   val continue = (TRY o rec_call) THEN' (TRY o close)
   val advance = step items specs cx THEN_ALL_NEW continue
 in TV_Destructure.prove arg cx THEN_ALL_NEW (TRY o advance) end
end
\<close>
method_setup tv_guard = \<open>
 let val group = Scan.lift (Args.$$$ ":") |-- Attrib.thms
 in Attrib.thm -- Attrib.thm -- Attrib.thm -- Attrib.thm -- group -- group -- group -- group -- group >>
   (fn ((((((((prep,legal),laws),exact),patterns),links),items),defs),specs) => fn ctxt =>
    SIMPLE_METHOD' (TV_Guard.prove ((prep,patterns,links,items,defs,legal,laws),exact,specs) ctxt))
 end\<close>
end
