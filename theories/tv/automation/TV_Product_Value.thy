theory TV_Product_Value imports TV_Fields
begin
section \<open>Owned tuple operands after a recursive call\<close>


lemma heap_append_shape:
 assumes law: "exclusive_shape P" and r: "P s F x" and extra: "heap_cells t = heap_cells s @ cs"
 shows "P t F x"
 apply (rule box_facts(3)[OF law r])
 by (simp add: extra cells_prefix in_range[OF law r] del: at_nat.simps)
lemma clone_operand:
 assumes law: "exclusive_shape P" and r: "P s F x"
 and post: "\<And>w H cs. P (s\<lparr>heap_cells:=heap_cells s @ cs\<rparr>) H w \<Longrightarrow>
           H \<subseteq> fresh_heap s \<Longrightarrow> Q w (s\<lparr>heap_cells:=heap_cells s @ cs\<rparr>)"
 shows "reaches (\<lambda>k. clone_val k x) s Q"
proof -
 obtain t G w where a: "exec (\<lambda>k. clone_val k x) s w t" "P t G w" "G \<subseteq> fresh_heap s" "appended s t"
  using box_facts(4)[OF law r] by blast
 obtain cs where eq: "t=s\<lparr>heap_cells:=heap_cells s @ cs\<rparr>"
   using a(4) unfolding appended_def by (cases s, cases t) auto
 show ?thesis by (rule reaches_from_exec[OF a(1)]) (subst eq, rule post[OF a(2)[unfolded eq] a(3)])
qed

ML \<open>
structure TV_Product_Value =
struct
fun known prems = filter (fn th => Thm.nprems_of th=0 andalso can HOLogic.dest_Trueprop (Thm.concl_of th)) prems
fun prop h = TV_Forward.conclusion (Thm.prop_of h)
fun named ps h = filter (fn th => TV_Forward.head (prop th) = h) ps

fun construct (pats,items) ctxt =
 let
  fun use_tables ({context,prems,...}: Subgoal.focus) =
   let
    val eqs = named (known prems) "eq"
    fun derive r = TV_Fields.derive r eqs
    val first = derive @{thm dispatch_read_append}
    val ext = maps derive (maps derive (map (fn h => @{thm guard_read} OF [h]) first))
    val read = map (fn h => @{thm project_more} OF [h]) ext
    val cx = context addsimps (eqs @ read @ map (Simplifier.simplify (context addsimps eqs)) read)
   in TV_Fields.prepare (pats,items) cx 1 end
 in Subgoal.FOCUS use_tables ctxt end

fun consume pats law ctxt =
 let
  fun apply_rule ({context,prems,...}: Subgoal.focus) =
   let
    val ps = known prems
    val rule = resolve_tac context
    val shape = TV_Forward.at 0 (prop law)
    val reps = filter (fn h => Term.head_of (prop h) aconv Term.head_of shape) ps
    val live = TV_Fields.derive (@{thm box_facts(1)} OF [law]) reps
    val ss = (context delsimps @{thms builtin_copy.simps}) addsimps (maps TV_Match_Dispatch.pieces pats @ live @
      @{thms read_place_def move_place_def nth_append list_update_append bind_v_def pure_v_def emit_def Let_def})
    val solve = SOLVED' (simp_tac ss THEN_ALL_NEW rule @{thms refl})
    val move = rule @{thms tv_var_move} THEN' solve THEN' solve THEN' solve
    val frame = rule [@{thm heap_append_shape} OF [law]] THEN' rule reps THEN'
       SOLVED' (simp_tac ss THEN_ALL_NEW rule @{thms refl})
    val clone = rule @{thms tv_clone_var_exact[unfolded SYM_CLONE_def zero_ast_index_def]} THEN'
        solve THEN' solve THEN' rule [@{thm clone_operand} OF [law]] THEN' frame
   in (move ORELSE' clone) 1 end
 in Subgoal.FOCUS apply_rule ctxt end
end
\<close>
end
