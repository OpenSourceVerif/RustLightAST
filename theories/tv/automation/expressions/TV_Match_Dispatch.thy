theory TV_Match_Dispatch
  imports "RustLight_TV_Automation.TV_Resource_Entry"
begin

section \<open>Verified dispatch from a represented input\<close>

text \<open>Fuel in the pattern test is independent of the branch expression.
  Even the skipped arms must be shown to return an actual miss.\<close>

lemma dispatch_test_from:
  assumes run: "\<And>k. run (match_pattern (d+k) ge pat ty p) s = (ResVal plan,s)"
  shows "exec (\<lambda>k. match_pattern k ge pat ty p) s plan s"
proof (unfold exec_def, rule exI[of _ d], intro allI impI)
  fix k assume "d \<le> k"
  then show "run (match_pattern k ge pat ty p) s = (ResVal plan,s)"
    using run[of "k-d"] by simp
qed
lemma dispatch_miss_from:
  assumes miss: "\<And>k. run (match_pattern (d+k) ge pat ty p) s = (ResVal None,s)"
      and rest: "tv_arms_at ge fr p ty arms s Q"
  shows "tv_arms_at ge fr p ty (Arm pat guard e # arms) s Q"
  by (rule tv_arm_miss, rule reaches_from_exec[OF dispatch_test_from[OF miss]], simp add: rest)

lemma dispatch_hit_from:
  assumes hit: "\<And>k. run (match_pattern (d+k) ge pat ty p) s = (ResVal (Some bs),s)"
      and body: "reaches (\<lambda>_. commit_bindings ge bs) s (\<lambda>owned u.
        tv_expr_at ge (enter_scope fr owned) e u
         (\<lambda>v z. Q v (cleanup_from (length (stack_slots s)) z)))"
  shows "tv_arms_at ge fr p ty (Arm pat None e # arms) s Q"
  apply (rule tv_arm_hit, rule reaches_from_exec[OF dispatch_test_from[OF hit]])
  by (rule exI[of _ bs], rule conjI[OF refl body])

text \<open>Preserve the small-pattern rules used by the dispatch method.\<close>
lemmas dispatch_test = dispatch_test_from[where d="Suc (Suc (Suc 0))", unfolded add_Suc add_0]
lemmas dispatch_miss = dispatch_miss_from[where d="Suc (Suc (Suc 0))", unfolded add_Suc add_0]
lemmas dispatch_hit = dispatch_hit_from[where d="Suc (Suc (Suc 0))", unfolded add_Suc add_0]

lemma dispatch_idx:
 "integer_of_nat 0 < 18446744073709551616"
 "integer_of_nat (Suc 0) < 18446744073709551616"
 "integer_of_nat (Suc (Suc 0)) < 18446744073709551616"
 by (simp_all add: integer_of_nat_eq_of_nat)

text \<open>Register a constructor elimination rule for each represented input
  with tv_match_cases. Tuple discriminants use those rules in argument order.
  A wrong elimination or an unsupported nested pattern cannot skip any arm.
  An explicit hit must include a concrete plan and a successful commit.\<close>

lemma dispatch_root_append:
  assumes "root_value s r = Some x"
  shows "root_value (s\<lparr>stack_slots := stack_slots s @ slots\<rparr>) r = Some x"
  using assms by (cases r) (auto simp: nth_append split: if_splits)

lemma dispatch_read_append:
  assumes "Option.bind (root_value s r) (project_value ps) = Some x"
  shows "Option.bind (root_value (s\<lparr>stack_slots := stack_slots s @ slots\<rparr>) r)
            (project_value ps) = Some x"
  using assms by (cases "root_value s r") (auto simp: dispatch_root_append)

named_theorems tv_match_cases

ML \<open>
structure TV_Match_Dispatch =
struct
fun normalize ctxt = simp_tac (put_simpset HOL_basic_ss ctxt addsimps
   @{thms enter_block.simps list.map concat.simps Let_def if_True HOL.simp_thms})
fun split ctxt =
 let val rules = Named_Theorems.get ctxt \<^named_theorems>\<open>tv_match_cases\<close>
 in eresolve_tac ctxt rules THEN_ALL_NEW
    (REPEAT_DETERM o hyp_subst_tac ctxt) end

fun pattern_test links ctxt =
 let
   val calc = (ctxt delsimps @{thms builtin_copy.simps ctor_for_mono}) addsimps (links @ @{thms parameter_memory_def nth_append at_nat.simps
       pure_v_def emit_def bind_v_def Let_def positional_def checked_index_def
       at_index_def index_value_def dispatch_idx literal_val_def read_place_def list_update_append})
   val solve = SOLVED' (simp_tac calc THEN_ALL_NEW resolve_tac ctxt @{thms refl})
 in solve end

fun dispatch_known links ctxt =
 let
   val solve = pattern_test links ctxt
   fun step i st = (((resolve_tac ctxt @{thms dispatch_hit} THEN' solve) ORELSE'
      (resolve_tac ctxt @{thms dispatch_miss} THEN' solve THEN' step)) i) st
 in step end

(* After a constructor split a shared argument may still refer to the
   caller's memory. Lift successful reads only within the current branch. *)
fun dispatch links ctxt =
 let
   fun extend th = try (fn h => @{thm dispatch_read_append} OF [h]) th
   fun retry ({context, prems, ...}: Subgoal.focus) =
     (case map_filter extend prems of
        [] => no_tac
      | reads => dispatch_known (links @ reads) context 1)
 in dispatch_known links ctxt ORELSE' Subgoal.FOCUS_PREMS retry ctxt end

fun commit links ctxt =
 let
   val calc = (ctxt delsimps @{thms builtin_copy.simps}) addsimps (links @
     Named_Theorems.get ctxt \<^named_theorems>\<open>tv_entry_intact\<close> @
     @{thms commit_bindings_def parameter_memory_def bind_v_def pure_v_def emit_def
       read_or_move_def move_place_def read_place_def alloc_slot_def at_nat.simps
       index_value_def at_index_def list_update_append nth_append})
 in
   resolve_tac ctxt @{thms reaches_const} THEN'
   SOLVED' (asm_full_simp_tac calc THEN_ALL_NEW resolve_tac ctxt @{thms refl})
 end

fun materialize links ctxt =
 let
   val lookup = SOLVED' (simp_tac ctxt THEN_ALL_NEW resolve_tac ctxt @{thms refl})
   val take_arg = resolve_tac ctxt @{thms tv_list_cons} THEN'
     resolve_tac ctxt @{thms tv_var_transfer} THEN' lookup THEN' commit links ctxt
 in
   resolve_tac ctxt @{thms tv_place_rvalue} THEN'
   SOLVED' (simp_tac ctxt) THEN' resolve_tac ctxt @{thms tv_tuple} THEN'
   (REPEAT_DETERM o take_arg) THEN' resolve_tac ctxt @{thms tv_list_nil} THEN'
   commit links ctxt
 end

(* Top-level tuple positions tested by a constructor or a literal. *)
fun split_subject ctxt = SUBGOAL (fn (goal,i) =>
 let
   open TV_Forward
   val action = Term.strip_abs_body (at 0 (conclusion goal))
   val _ = if head action = "eval_arms" then () else raise Match
   fun tested (k,t) = if member (op =) ["PCtor","PLit"] (head t) then [k] else []
   fun positions arm =
     let val pat = at 0 arm in
      if head pat = "PTuple" then maps tested (map_index I (HOLogic.dest_list (at 0 pat)))
      else tested (0,pat) end
   val indices = distinct (op =) (maps positions (HOLogic.dest_list (at 5 action)))
   fun cases 0 = K all_tac
     | cases n = split ctxt THEN_ALL_NEW cases (n-1)
 in if null indices then no_tac else cases (length indices) i end
 handle Match => no_tac | Subscript => no_tac | TERM _ => no_tac)

fun project ctxt =
 asm_simp_tac (put_simpset HOL_basic_ss ctxt addsimps @{thms prod.case case_prod_beta fst_conv snd_conv})

fun rewrite defs ctxt = simp_tac (put_simpset HOL_basic_ss ctxt addsimps defs)

fun pieces th =
 (case HOLogic.dest_Trueprop (Thm.concl_of th) of
   Const (@{const_name HOL.conj},_) $ _ $ _ =>
     pieces (th RS @{thm conjunct1}) @ pieces (th RS @{thm conjunct2})
 | _ => [th])

fun cases facts ctxt =
 let val links = maps pieces facts in
 normalize ctxt THEN' (TRY o materialize links ctxt) THEN'
 (split_subject ctxt THEN_ALL_NEW (dispatch links ctxt THEN' commit links ctxt THEN' project ctxt)) end
end
\<close>

method_setup tv_dispatch = \<open>Attrib.thms >> (fn links => fn ctxt =>
  SIMPLE_METHOD' (TV_Match_Dispatch.cases links ctxt))\<close>
end
