theory TV_Consume imports TV_Retire
begin
lemma fresh_temp: "F \<subseteq> fresh_heap s \<Longrightarrow> F \<subseteq> fresh_heap (temporary_at s x)"
 by (simp add: fresh_heap_def)

text \<open>Use a checked transfer theorem at the actual callee. The
  caller supplies its representation law, its uniqueness theorem and
  the same interface definitions used for induction. The current
  result representation must have one registered Peano layout.\<close>

ML \<open>
structure TV_Consume =
struct

fun call specs ctxt =
 let
   fun use_spec th =
     let val n = Thm.nprems_of th
     in resolve_tac ctxt [th RS @{thm reaches_weaken}] THEN'
        (fn i => REPEAT_DETERM_N n (assume_tac ctxt i)) end
 in FIRST' (map use_spec specs) end

(* Shared by consuming transfers and scalar returns. Inspect the
   computed suffix and build the release proof in its actual order. *)
fun retire defs law exact out_law run fr context ps =
 let
    fun named h = filter (fn th => TV_Forward.head (TV_Forward.conclusion (Thm.prop_of th)) = h) ps
    val eqs = named "eq"
    fun tryof r facts = maps (fn h => the_list (try (fn () => r OF [h]) ())) facts
    val p = TV_Forward.at 0 (TV_Forward.conclusion (Thm.prop_of run))
    (* Compute the actual release sequence from the entry stack suffix. *)
    val st = Simplifier.rewrite context (Thm.cterm_of context (@{term "stack_slots :: memory \<Rightarrow> _"} $ p))
          |> (fn t => t RS @{thm meta_eq_to_obj_eq})
    val hp = Simplifier.simplify (context addsimps @{thms retire_dead_power}) (@{thm cleanup_heap} OF [st,run])
    val raw = @{thm suffix_exit} OF [run,fr,out_law,st,hp]
    val rule = resolve_tac context
    val live = tryof (@{thm release_live} OF [law]) ps |> map_filter (fn th => try (fn () => th OF [run]) ())
    val rs = tryof (@{thm box_facts(2)} OF [law]) ps
    val small = maps (TV_Match_Dispatch.pieces o Simplifier.simplify context) (named "conj")
    val lower = tryof @{thm known_cell} ps
    val protect = tryof @{thm outside_update} (small @ ps)
    val diff = tryof @{thm not_sym} small
    val side = (context |> Splitter.add_split @{thm if_split}) delsimps @{thms at_nat.simps} addsimps
       (diff @ (named "Not") @ small @ lower @ protect @ map (Local_Defs.unfold context @{thms roots_in_def}) rs @ @{thms roots_in_def})
    fun release i st =
      (rule @{thms release_empty} ORELSE'
       (rule [@{thm release_handle} OF [run]] THEN' release) ORELSE'
       (rule live THEN' release)) i st
    fun apply_tac tac st = fst (the (Seq.pull (tac st)))
    val used = apply_tac (release 1) raw
    val extra = (context |> Splitter.add_split @{thm if_split}) addsimps (diff @ (named "Not") @ small @ lower @ @{thms nth_list_update})
    val endstate = apply_tac (ALLGOALS (asm_full_simp_tac side) THEN ALLGOALS (asm_full_simp_tac extra)) used
    val _ = if Thm.nprems_of endstate=0 then () else raise Option
    val clean = (context delsimps @{thms at_nat.simps}) addsimps
       (eqs @ @{thms collapse_cleanup parameter_memory_def})
    val result = Simplifier.simplify clean endstate
    val open_api = simp_tac clean THEN' simp_tac (put_simpset HOL_basic_ss context addsimps defs)
    val shapes = Named_Theorems.get context \<^named_theorems>\<open>tv_exit_defs\<close>
    val constructors = map_filter (fn d => try (fn () => d RS @{thm iffD2}) ()) shapes
    val one = rule (ps @ @{thms exI conjI refl})
    val rebuild = rule constructors THEN' (REPEAT_DETERM o one)
    val owned = rule (tryof @{thm exit_owned} [result]) THEN' rebuild THEN'
       rule [exact RS @{thm conjunct2}] THEN' assume_tac context THEN' assume_tac context THEN'
       simp_tac (context addsimps @{thms insert_commute Un_commute Un_left_commute Un_assoc})
    val shared = rule (tryof @{thm exit_shared} [result]) THEN' rule eqs THEN' rule [law] THEN' rebuild
   in open_api 1 THEN (owned ORELSE' shared) 1 end

fun finish defs law exact ctxt =
 let
  fun single [x] = x | single _ = raise Option
  fun close ({context,prems,...}:Subgoal.focus) =
   let
    val layout = single (TV_Heap_Exit.layouts context)
    val out_law = @{thm peano_layout.rep_exclusive} OF [layout]
    val ps = filter (fn th => Thm.nprems_of th=0 andalso can HOLogic.dest_Trueprop (Thm.concl_of th)) prems
    fun named h = filter (fn th => TV_Forward.head (TV_Forward.conclusion (Thm.prop_of th)) = h) ps
    val eqs = named "eq"
    val eff = single (named "box_effect")
    val result = single (named "transfer_result")
    val vals = named "fresh_result"
    val bounds = named "less_eq"
    fun tryof r facts = maps (fn h => the_list (try (fn () => r OF [h]) ())) facts
    val young = bounds @ tryof @{thm fresh_temp} bounds
    (* The earlier recursive result is still live across the extension. *)
    val e1 = single (maps (fn st => tryof st eqs) (tryof @{thm prefix_keep} eqs))
    fun lift before_eff =
      get_first (fn f => try (fn () => @{thm transfer_prefix} OF [before_eff,f,result]) ()) young
    val full =
       (case try (fn () => @{thm transfer_fresh} OF [e1,eff]) () of
          SOME e => the (lift e)
        | NONE => let val last = the (lift eff)
                   in the (get_first (fn a => try (fn () =>
                      @{thm transfer_temporary} OF [a,e1,out_law,out_law,last]) ()) vals) end)
    val run = full RS @{thm conjunct1}
    val fr = full RS @{thm conjunct2}
   in retire defs law exact out_law run fr context ps end
   handle Option => no_tac | THM _ => no_tac
 in Subgoal.FOCUS close ctxt end

fun prove (arg as (_,_,_,_,defs,_,law),exact,specs) ctxt =
 TV_Recursive_Operands.prove arg ctxt THEN_ALL_NEW
   (TRY o (call specs ctxt THEN' (TRY o SOLVED' (finish defs law exact ctxt))))
end
\<close>

method_setup tv_recursive_return = \<open>
 let val group = Scan.lift (Args.$$$ ":") |-- Attrib.thms
 in Attrib.thm -- Attrib.thm -- Attrib.thm -- Attrib.thm -- group -- group -- group -- group -- group >>
   (fn ((((((((prep,legal),laws),exact),patterns),links),items),defs),specs) => fn ctxt =>
    SIMPLE_METHOD' (TV_Consume.prove ((prep,patterns,links,items,defs,legal,laws),exact,specs) ctxt))
 end\<close>
end
