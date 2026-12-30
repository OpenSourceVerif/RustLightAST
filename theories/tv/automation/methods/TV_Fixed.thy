theory TV_Fixed
imports TV_Fixed_WP "RustLight_TV_Direct.TV_Certificate"
begin

ML \<open>
structure TV_Fixed =
struct
open TV_Forward
datatype step = Read | Clone | Literal | Block | Neg | Both | Either | Branch
fun key Read = "read" | key Clone = "clone" | key Literal = "lit" | key Block = "block"
  | key Neg = "not" | key Both = "and" | key Either = "or" | key Branch = "if"
fun leaf Read = true | leaf Clone = true | leaf _ = false
fun rule_for Read = (@{thm b_copy}, @{thm wp_read})
  | rule_for Clone = (@{thm b_clone[unfolded SYM_CLONE_def zero_ast_index_def]},
                      @{thm wp_duplicate[unfolded SYM_CLONE_def zero_ast_index_def]})
  | rule_for Literal = (@{thm b_lit}, @{thm wp_constant})
  | rule_for Block = (@{thm b_block}, @{thm wp_pure_block})
  | rule_for Neg = (@{thm b_not}, @{thm wp_complement})
  | rule_for Both = (@{thm b_and}, @{thm wp_both})
  | rule_for Either = (@{thm b_or}, @{thm wp_either})
  | rule_for Branch = (@{thm b_if}, @{thm wp_select})

fun plan d src expr =
 let
  val _ = if d > 120 then error "alignment depth" else ()
  val t = at 0 expr
  val k = head t
  fun pair n e = plan (d+1) (at n src) e
  fun body b = at 0 (at 1 b)
  fun binary h kind = if head (at 0 t) = h then
     kind :: (pair 0 (at 1 t) @ pair 1 (at 2 t))
    else error "binary alignment"
 in case (k,head src) of
    ("EVar",_) => [Read]
  | ("EMethod",_) => [Clone]
  | ("ELit",_) => [Literal]
  | ("EBlock",_) => Block :: plan (d+1) src (body (at 0 t))
  | ("EUnOp","Not") => Neg :: pair 0 (at 1 t)
  | ("EBinOp","conj") => binary "OpAnd" Both
  | ("EBinOp","disj") => binary "OpOr" Either
  | ("EIf","If") => Branch :: (pair 0 (at 0 t) @ pair 1 (body (at 1 t)) @ pair 2 (at 0 (at 2 t)))
  | _ => error ("alignment " ^ k ^ " with " ^ head src)
 end
fun fixed reverse (prep,defs) ctxt =
 let
  val base = put_simpset HOL_basic_ss ctxt addsimps (@{thms split_paired_all prod.case} @ defs)
  val calc = ctxt addsimps @{thms bind_args_def bind_value_def commit_bindings_def
      read_or_move_def move_place_def read_place_def alloc_slot_def bind_v_def pure_v_def
      emit_def nth_append list_update_append empty_frame_def}
  val clean = ctxt addsimps @{thms cleanup_from_def retire_from_def numeral_eq_Suc}
  fun rule th = resolve_tac ctxt [th]
  fun side i = SOLVED' (simp_tac calc) i
  val label = if reverse then "WP" else "Forward"
  (* Resolve in order. Pre-instantiating scalar_call with OF raises THM
     before the entry rule runs for a body with leading statements. *)
  fun phase name tac st =
    (case Seq.pull (tac st) of
       NONE => (if Method.detect_closure_state st then () else
                  writeln (space_implode "\t" ["TV_BLOCK",label,name]); Seq.empty)
     | SOME (first,rest) => Seq.cons first rest)
  val run = SUBGOAL (fn (goal,i) =>
   let
    val c = conclusion goal
    val steps = plan 0 (at 4 c) (at 3 c)
    fun node k st =
     let val pair = rule_for k
         val size = Term.size_of_term (Thm.term_of (Thm.cprem_of st i))
         val apply_rule = rule (if reverse then snd pair else fst pair) i
         val sides = if leaf k then side i THEN side i else all_tac
     in (apply_rule THEN sides) st |> Seq.map (fn res =>
       (writeln (space_implode "\t" ["NODE",label,key k,string_of_int size]); res)) end
    val begin_tac = if reverse then rule @{thm wp_start} i else all_tac
    val finish_tac = if reverse then rule @{thm refl} i else all_tac
    val fixed_body = begin_tac THEN EVERY (map node steps) THEN finish_tac
    val _ = writeln (space_implode "\t" ["PLAN",label,commas (map key steps)])
   in fn st =>
    let val t = Timing.start ()
        val res = Seq.pull (fixed_body st)
        val timing = Timing.result t
        val _ = writeln (space_implode "\t" ["BODY",label,
          LargeInt.toString (Time.toMicroseconds (#elapsed timing)),
          LargeInt.toString (Time.toMicroseconds (#cpu timing))])
    in case res of NONE => Seq.empty | SOME (a,_) => Seq.single a end
   end)
 in SIMPLE_METHOD' (measured label ctxt (fn i =>
    phase "scalar_entry" (rule @{thm scalar_entry} i) THEN simp_tac base i THEN
    phase "scalar_call" (rule @{thm scalar_call} i THEN rule prep i) THEN
    rule @{thm exec_shift} i THEN rule @{thm execI_all} i THEN side i THEN
    run i THEN SOLVED' (simp_tac clean) i)) end
end
\<close>
method_setup fixed_fwd = \<open>TV_Forward.parser >> TV_Fixed.fixed false\<close>
method_setup fixed_wp = \<open>TV_Forward.parser >> TV_Fixed.fixed true\<close>
ML \<open>TV_Certificate.symbolic @{thms wp_start wp_rep wp_read wp_duplicate wp_constant
  wp_complement wp_both wp_either wp_pure_block wp_select}\<close>
end
