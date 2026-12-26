theory TV_Predicate imports TV_Guard
begin
section \<open>Short-circuit predicates over local bindings\<close>

text \<open>Each iteration consumes a real let statement. The value access
  rule checks the variable and the actual reference projection, if any.
  The short-circuit steps determine which tail expressions must run.\<close>

lemma bool_routes:
  assumes "d \<noteq> e" "b=d \<Longrightarrow> P" "b=e \<Longrightarrow> Q"
  shows "(VBool b=VBool d \<and> P) \<or> (VBool b=VBool e \<and> Q)"
  using assms by (cases d, cases b, auto)
lemma check_bit:
  "P \<Longrightarrow> \<exists>b. VBool x = VBool b \<and> P" by auto
lemma predicate_deref:
 assumes "copy_ty ge ty" "map_of (variables fr) uid = Some p"
   "run (read_place p) s = (ResVal (VRef Shared q),s)"
   "run (read_place q) s = (ResVal x,s)" "Q x s"
 shows "tv_expr_at ge fr (Expr (EUnOp OpDeref (Expr (EVar (Local name uid)) ann)) (Some ty)) s Q"
 apply (rule tv_deref_ref_copy[OF assms(1),where mode=Shared], rule tv_place_var[OF assms(2)])
 by (intro exI conjI, rule assms(3), rule assms(4), rule assms(5))

ML \<open>
structure TV_Predicate =
struct
fun prove (prep,layout) ctxt =
 let
  val head = resolve_tac ctxt [@{thm tv_prepared_one} OF [prep]] THEN' SOLVED' (simp_tac ctxt)
  val body = put_simpset HOL_basic_ss ctxt addsimps @{thms eval_block_def enter_block.simps
      stmt.case append.simps list.map concat.simps Let_def if_True simp_thms}
  fun handle_body ({context,prems,...}:Subgoal.focus) =
   let
    val rules = resolve_tac context
    fun derive r = map_filter (fn h => try (fn () => r OF [h]) ()) prems
    val read = derive @{thm dispatch_read_append}
    val items = read @ map (fn r => @{thm project_more} OF [r]) read @ maps TV_Match_Dispatch.pieces layout
    val calc = (context delsimps @{thms builtin_copy.simps}) addsimps (items @
       @{thms parameter_frame_def parameter_memory_def nth_append read_place_def read_or_move_def
          move_place_def bind_v_def pure_v_def emit_def index_value_def positional_def checked_index_def
          at_index_def dispatch_idx commit_bindings_def list_update_append alloc_slot_def end_let_def
          cleanup_scope_def let_temps_def cleanup_from_def retire_from_def Let_def shared_copy})
    fun solve ss = SOLVED' (simp_tac ss THEN_ALL_NEW rules @{thms refl})
    val side = solve calc
    val bind = rules @{thms tv_block_cons} THEN' rules @{thms tv_let_pattern} THEN'
       rules @{thms typeof_expr.simps} THEN' rules @{thms tv_place_var} THEN' side THEN'
       rules @{thms bind_pattern_hit} THEN' solve (calc delsimps @{thms ctor_for_mono}) THEN'
       rules @{thms reaches_const} THEN' solve (calc addsimps @{thms builtin_copy.simps})
    val clone = rules @{thms tv_clone_var_exact[unfolded SYM_CLONE_def zero_ast_index_def]} THEN'
       side THEN' side THEN' rules @{thms same_clone} THEN' rules @{thms same_bit_clone}
    val deref = rules @{thms predicate_deref} THEN' solve context THEN' side THEN' side THEN' side
    val copy = rules @{thms tv_var_copy} THEN' side THEN' solve context THEN' side
    val load = clone ORELSE' deref ORELSE' copy
    val close = SOLVED' (asm_full_simp_tac (calc addsimps
          @{thms retire_suffix numeral_eq_Suc reference_not_owner}))
    val pop = rules @{thms check_bit}
    fun expression i st =
      ((rules @{thms tv_short_or tv_short_and} THEN' load THEN' rules @{thms bool_routes} THEN'
         solve context THEN' close THEN' expression)
       ORELSE' (load THEN' (REPEAT_DETERM o pop) THEN' close)) i st
   in ((REPEAT_DETERM o bind) THEN' rules @{thms tv_block_nil(1)} THEN' expression) 1 end
 in head THEN' simp_tac body THEN' Subgoal.FOCUS handle_body ctxt end
end
\<close>

method_setup tv_predicate = \<open>Attrib.thm -- Attrib.thms >>
  (fn arg => fn ctxt => SIMPLE_METHOD' (TV_Predicate.prove arg ctxt))\<close>
end
