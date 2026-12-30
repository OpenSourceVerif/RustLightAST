theory TV_Product_Exit imports TV_Product_Value
begin

section \<open>Product results across a nested scope\<close>

text \<open>Factor the suffix created after an effect-preserving call out
  of the enclosing scope. The recursive result, any clones and the
  surrounding constructor have distinct footprints. Only footprints
  fresh for the call may be cleared at this boundary.\<close>
lemma suffix_clear:
 fixes t :: memory
 assumes st: "stack_slots t = stack_slots u @ slots"
 and cl: "cleared t D (fold drop_slot (rev slots) t)"
 shows "cleared t D (cleanup_from (length (stack_slots u)) t)"
proof -
 have hp: "heap_cells (cleanup_from (length (stack_slots u)) t)=heap_cells (fold drop_slot (rev slots) t)"
   by (simp add: cleanup_from_def retire_from_def st)
 show ?thesis using cl unfolding cleared_def hp by assumption
qed
lemma clear_start: "cleared t {} t" by (simp add: cleared_def)
lemma clear_live:
 assumes law: "exclusive_shape P" and rep: "P s F v" and other: "cleared s D t" and sep: "F \<inter> D={}"
 shows "cleared s (F \<union> D) (drop_value v t)"
proof -
 have "P t F v" by (rule box_facts(3)[OF law rep]) (use other sep in \<open>unfold cleared_def, fastforce\<close>)
 then show ?thesis using release_more[OF other] box_drop[OF law] by blast
qed
lemma product_scope:
 assumes prior: "box_effect p {} u" and st: "stack_slots t=stack_slots u @ slots"
    and hp: "heap_cells t=heap_cells u @ cs"
    and law: "exclusive_shape R" and out: "R t H v" and young: "H \<subseteq> fresh_heap p"
    and cl: "cleared t D (cleanup_from (length (stack_slots u)) t)"
    and local_drops: "D \<subseteq> fresh_heap p" and sep: "H \<inter> D = {}"
 shows "box_effect p {} (cleanup_from (length (stack_slots u)) t) \<and>
   fresh_result R p (cleanup_from (length (stack_slots u)) t) v"
proof -
 let ?z = "cleanup_from (length (stack_slots u)) t"
 have a: "R ?z H v" by (rule box_facts(3)[OF law out]) (use cl sep in \<open>unfold cleared_def, fastforce\<close>)
 have b: "fresh_result R p ?z v" using a young unfolding fresh_result_def by blast
 obtain k ds where f: "stack_slots u=stack_slots p @ replicate k StackDead" "heap_cells u=heap_cells p @ ds"
   by (rule keep_suffix[OF prior])
 have c: "stack_slots ?z=stack_slots p @ replicate (k+length slots) StackDead"
   by (simp add: cleanup_from_def retire_from_def st f replicate_add)
 have len: "length (heap_cells ?z)=length (heap_cells t)"
   by (simp add: cleanup_from_def retire_from_def)
 have d: "at_nat (heap_cells ?z) i = at_nat (heap_cells p) i" if l: "i < length (heap_cells p)" for i
 proof -
   have "heap_root i \<notin> D" using local_drops l by (auto simp: fresh_heap_def)
   then have "at_nat (heap_cells ?z) i = at_nat (heap_cells t) i" using cl unfolding cleared_def by metis
   then show ?thesis by (simp only: hp f append_assoc cells_prefix[OF l])
 qed
 show ?thesis unfolding box_effect_def
   by (intro conjI, rule exI, rule c, simp add: len hp f, simp add: d del: at_nat.simps, rule b)
qed

lemma box_join:
 assumes law: "exclusive_shape P" and r: "P s F x"
   and cell: "at_nat (heap_cells t) h = Some (BoxValue x)"
   and hp: "heap_cells t=heap_cells s @ cs" and sep: "heap_root h \<notin> F"
 shows "unique_box P t (insert (heap_root h) F) (VBox h)"
 using heap_append_shape[OF law r hp] cell sep unfolding unique_box_def by blast
lemma one_field:
  "P t F v \<Longrightarrow> unique_fields [P] t F [v]"
 by (auto simp: unique_cons_def)
lemma field_front:
  "P t {} v \<Longrightarrow> unique_fields Ps t F vs \<Longrightarrow> unique_fields (P#Ps) t F (v#vs)"
 by (auto simp: unique_cons_def)
lemma rebuild_fields:
  "P=unique_ctor c i Ps \<Longrightarrow> unique_fields Ps t F vs \<Longrightarrow> P t F (VCtor c i vs)"
 by (simp add: unique_ctor_def)
lemma pair_value:
 "P t F v \<Longrightarrow> Q t G w \<Longrightarrow> F \<inter> G={} \<Longrightarrow>
  unique_tuple [P,Q] t (F \<union> G) (VTuple [v,w])"
 by (auto simp: unique_tuple_def unique_cons_def)
lemma pair_law:
 "exclusive_shape P \<Longrightarrow> exclusive_shape Q \<Longrightarrow> exclusive_shape (unique_tuple [P,Q])"
 by (rule tuple_exclusive, simp)
lemma heap_step:
 "F \<subseteq> fresh_heap s \<Longrightarrow> length (heap_cells p) \<le> length (heap_cells s) \<Longrightarrow> F \<subseteq> fresh_heap p"
 by (auto simp: fresh_heap_def)
lemma region_apart:
 fixes s :: memory
 shows "roots_in s F \<Longrightarrow> G \<subseteq> fresh_heap t \<Longrightarrow> length (heap_cells s) \<le> length (heap_cells t) \<Longrightarrow> F \<inter> G={}"
 by (rule roots_apart, assumption, rule heap_step, assumption, assumption)
lemma region_after:
 "roots_in s F \<Longrightarrow> length (heap_cells s) \<le> i \<Longrightarrow> heap_root i \<notin> F"
 by (auto simp: roots_in_def)
lemma region_before:
 "F \<subseteq> fresh_heap t \<Longrightarrow> i < length (heap_cells t) \<Longrightarrow> heap_root i \<notin> F"
 by (auto simp: fresh_heap_def)
lemma region_fresh:
 "length (heap_cells t) \<le> i \<Longrightarrow> heap_root i \<in> fresh_heap t"
 by (simp add: fresh_heap_def)
lemma region_members:
 "F \<union> G \<subseteq> fresh_heap t \<Longrightarrow> F \<subseteq> fresh_heap t \<and> G \<subseteq> fresh_heap t"
 by blast

ML \<open>
structure TV_Product_Exit =
struct
open TV_Product_Value
fun finish defs law exact shapes ctxt =
 let
  fun close ({context,prems,concl,...}:Subgoal.focus) =
   let
    val ps = known prems
    val eqs = named ps "eq"
    fun one [a] = a | one _ = raise Option
    val truths = map (fn h => Simplifier.simplify context h RS @{thm guard_equality}) (named ps "guard_truth")
    val cx = (context delsimps @{thms at_nat.simps}) addsimps (truths @ @{thms case_prod_beta retire_dead_power})
    val simp = Simplifier.simplify cx
    val ct = Thm.cterm_of context
    val at = TV_Forward.at
    fun norm t = Thm.term_of (Thm.rhs_of (Simplifier.rewrite cx (ct t)))
    fun equality t = (Simplifier.rewrite cx (ct t)) RS @{thm meta_eq_to_obj_eq}
    val first = at 0 (TV_Forward.conclusion (Thm.term_of concl))
    val src = norm (at 0 first)
    val v = norm (at 3 first)
    fun unroll z = if TV_Forward.head z = "cleanup_from" then unroll (at 1 z) else z
    val t = norm (unroll (at 4 first))
    val u_eff = one (maps (fn r => TV_Fields.derive r eqs) (TV_Fields.derive @{thm prefix_keep} eqs))
    val p = at 0 (prop u_eff)
    val st = equality (@{term "stack_slots :: memory \<Rightarrow> _"} $ t)
    val hp = equality (@{term "heap_cells :: memory \<Rightarrow> _"} $ t)
    val base = fst (Term.dest_comb (at 0 (prop law)))
    val reps = map simp (filter (fn th => Term.head_of (prop th) aconv Term.head_of base) ps)
    val roots = TV_Fields.derive (@{thm box_facts(2)} OF [law]) reps
    val bounds = named ps "less_eq"
    val young = bounds @ maps TV_Match_Dispatch.pieces (TV_Fields.derive @{thm region_members} bounds)
    val rule = resolve_tac cx
    fun task tac st = fst (the (Seq.pull (tac st)))
    fun solve ss th = try (fn () => task (SOLVED' (simp_tac ss) 1) th) ()
    (* Compare the end of each known allocation with the start of
       subsequent allocations. Keep only proved inequalities. *)
    val sizes = cx addsimps eqs
    val apart = TV_Fields.derive @{thm region_apart} roots
      |> maps (fn th => TV_Fields.derive th young) |> map_filter (solve sizes)
    val separated = apart @ filter (fn h => TV_Forward.head (at 0 (prop h)) = "inf") eqs
    val exclusions = TV_Fields.derive @{thm region_after} roots @ TV_Fields.derive @{thm region_before} young
    val sep = sizes addsimps (separated @ TV_Fields.derive @{thm exit_disjoint_sym} separated @
         exclusions @ @{thms Int_Un_distrib Int_Un_distrib2})
    val frames = TV_Fields.derive (@{thm heap_append_shape} OF [law]) reps
    val side = SOLVED' (simp_tac cx THEN_ALL_NEW rule @{thms refl})
    val frame = rule frames THEN' side
    val boxes = TV_Fields.derive (@{thm box_join} OF [law]) reps
    val cell = SOLVED' (simp_tac (context addsimps @{thms nth_append}) THEN_ALL_NEW rule @{thms refl})
    val box = FIRST' (map (fn r => rule [r] THEN' cell THEN' side THEN' SOLVED' (simp_tac sep)) boxes)
    fun build i st = (box ORELSE' frame ORELSE'
        (rule @{thms one_field field_front bare_bit bare_ctor bare_cons bare_nil} THEN_ALL_NEW build)) i st
    val fields = rule @{thms rebuild_fields} THEN' rule shapes THEN'
         (TRY o simp_tac (put_simpset HOL_basic_ss cx addsimps shapes)) THEN' build
    fun component i = (frame ORELSE' fields) i
    val a = base $ norm (HOLogic.mk_fst src)
    val b = base $ norm (HOLogic.mk_snd src)
    val shape = @{term unique_tuple} $ HOLogic.mk_list (fastype_of a) [a,b]
    val H = Var (("H",0),@{typ footprint})
    val goal = Goal.init (ct (HOLogic.mk_Trueprop (list_comb (shape,[t,H,v]))))
    val pair = task (rule @{thms pair_value} 1) goal
    val left = task (component 1) pair
    val right = task (component 1) left
    val output = Goal.finish cx (task (SOLVED' (simp_tac sep) 1) right)

    val out_law = @{thm pair_law} OF [law,law]
    (* Fix the product representation before applying the shape theorem. *)
    val intro = Drule.infer_instantiate cx [(("R",0),ct shape)] @{thm product_scope}
    val raw = fold (fn th => fn r => th RS r) [u_eff,st,hp,out_law,output] intro
    val step = Drule.infer_instantiate cx [(("p",0),ct p)] @{thm heap_step}
    val aged = TV_Fields.derive step young |> map_filter (solve sizes)
    val bounds = cx addsimps (aged @ @{thms region_fresh})
    val partial = task (simp_tac (bounds addsimps eqs) 1) raw
    val cl = task (rule [@{thm suffix_clear} OF [st]] 1 THEN simp_tac cx 1) partial
    val live = rule [@{thm clear_live} OF [law]] THEN' frame
    fun release i st = (rule @{thms clear_start} ORELSE' (live THEN' release)) i st
    val dropped = task (release 1) cl
    val endstate = task (ALLGOALS (simp_tac (sep addsimps (aged @ @{thms region_fresh})))) dropped
    val _ = if Thm.nprems_of endstate=0 then () else raise Option
    val eff = endstate RS @{thm conjunct1}
    val result = endstate RS @{thm conjunct2}
   in simp_tac cx 1 THEN TV_Consume.retire (defs @ @{thms fst_conv snd_conv}) law exact out_law eff result context ps end
    handle Option => no_tac | THM _ => no_tac | TERM _ => no_tac | TYPE _ => no_tac | Subscript => no_tac
 in Subgoal.FOCUS close ctxt end

(* Traverse the actual tuple operands. Each may be an owned variable
   or a constructor with scalar fields and a final boxed operand. *)
fun prove (arg as (_,pats,links,_,defs,_,law),exact,specs,shapes) ctxt =
 let
   val cx = ctxt |> Splitter.del_split @{thm if_split}
   val rule = resolve_tac cx
   val take = consume pats law cx
   val seal = rule @{thms tv_list_nil} THEN' rule @{thms conjI} THEN' SOLVED' (simp_tac cx)
   val ctor = construct (pats,links) cx THEN' take THEN' seal
   val element = rule @{thms tv_list_cons} THEN' (take ORELSE' ctor)
   val body = rule @{thms tv_tuple} THEN' (REPEAT_DETERM o element) THEN' rule @{thms tv_list_nil}
   val close = SOLVED' (finish defs law exact shapes cx)
 in TV_Fields.prove (arg,exact,specs,shapes) ctxt THEN_ALL_NEW
    (TRY o (body THEN' (TRY o close))) end
end
\<close>

method_setup tv_product_exit = \<open>
 let val group = Scan.lift (Args.$$$ ":") |-- Attrib.thms
 in Attrib.thm -- Attrib.thm -- Attrib.thm -- Attrib.thm -- group -- group -- group -- group -- group -- group >>
   (fn (((((((((prep,legal),laws),exact),patterns),links),items),defs),specs),shapes) => fn ctxt =>
    SIMPLE_METHOD' (TV_Product_Exit.prove ((prep,patterns,links,items,defs,legal,laws),exact,specs,shapes) ctxt))
 end\<close>
end
