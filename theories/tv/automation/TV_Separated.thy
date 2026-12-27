theory TV_Separated imports TV_Task
begin

section \<open>Disjoint inputs in a common initial memory\<close>
text \<open>A single list of shapes suffices for every arity. The numeral in
  each representation comes from the public input predicate. The target
  direction specializes the call's separation hypotheses at those fields.\<close>
context peano_layout
begin
lemma realize_chain: "realizable (\<lambda>s F v. rep s F v n)"
proof (induct n)
 case 0
 show ?case unfolding realizable_def
  apply (intro conjI rep_exclusive allI)
  subgoal for s by (intro exI[of _ s] exI[of _ "VCtor adt z []"]) (auto simp: fresh_result_def rep_zero_iff box_effect_def)
  done
next
 case (Suc n)
 show ?case unfolding realizable_def
 proof (intro conjI rep_exclusive allI)
   fix s
   obtain t F v where e: "box_effect s {} t" and r: "rep t F v n" and f: "F \<subseteq> fresh_heap s"
      by (rule realizeE[OF Suc, of s])
   let ?u = "t\<lparr>heap_cells:=heap_cells t @ [BoxValue v]\<rparr>"
   have a: "box_effect s {} ?u"
     by (rule box_result_alloc(1)[OF rep_exclusive[of n] e, where v=v]) (use r f in \<open>auto simp: fresh_result_def\<close>)
   have b: "insert (heap_root (length (heap_cells t))) F \<subseteq> fresh_heap s"
     using f e by (auto simp: fresh_heap_def box_effect_def)
   show "\<exists>u w. box_effect s {} u \<and> fresh_result (\<lambda>s F v. rep s F v (Suc n)) s u w"
     unfolding fresh_result_def by (rule exI, rule exI, rule conjI, rule a, rule exI, rule conjI, rule add_successor[OF r], rule b)
 qed
qed

lemma pack_chains:
 "\<exists>s F vs. unique_fields (map (\<lambda>n s F v. rep s F v n) ns) s F vs"
proof -
 have a: "list_all realizable (map (\<lambda>n s F v. rep s F v n) ns)"
   by (induct ns) (auto simp: realize_chain)
 show ?thesis using realize_fields[OF a, of undefined] by blast
qed
end

lemma src_interface:
 "(\<And>a. \<exists>vs s. I a vs s) \<Longrightarrow> (\<And>a vs s. I a vs s \<Longrightarrow> C vs s) \<Longrightarrow>
  source_covered C (interface C I Out E)"
 unfolding source_covered_def interface_def by (simp only: fn_spec.select_convs simp_thms, blast)
lemma tgt_interface:
 "(\<And>vs s. C vs s \<Longrightarrow> \<exists>a. I a vs s) \<Longrightarrow> target_covered C (interface C I Out E)"
 unfolding target_covered_def interface_def fn_pre_def by (simp only: fn_spec.select_convs simp_thms, blast)

lemma apart_union:
 "(F \<inter> (G \<union> H) = {}) \<longleftrightarrow> F \<inter> G = {} \<and> F \<inter> H = {}"
 by blast
lemma apart_contra:
 "F \<inter> G = {} \<Longrightarrow> F = A \<Longrightarrow> G = B \<Longrightarrow>
  x \<in> A \<Longrightarrow> x \<in> B \<Longrightarrow> False"
 by blast

ML \<open>
structure TV_Separated =
struct
open TV_Forward
fun literal ctxt locale n = Proof_Context.get_thm ctxt (locale ^ "." ^ n)
fun def ctxt t = TV_Task.facts ctxt (fst (dest_Const (Term.head_of t)) ^ "_def")
fun setup ctxt locale spec =
 let
   val input = at 1 spec
   val owner = Long_Name.qualifier (fst (dest_Const (Term.head_of input)))
   fun collect t seen =
     let
       fun visit n acc =
         if Long_Name.qualifier n <> owner orelse AList.defined (op =) acc n then acc
         else case TV_Task.facts ctxt (n^"_def") of
             [th] => collect (Thm.prop_of th) ((n,th)::acc)
           | _ => acc
     in fold visit (Term.add_const_names t []) seen end
   val defs = map snd (fold collect [at 2 spec,at 3 spec] [])
   val fact = literal ctxt locale
   fun add set ths = Context.proof_map (fold (Named_Theorems.add_thm set) ths)
 in ctxt
   |> add \<^named_theorems>\<open>tv_entry_input\<close> (def ctxt input)
   |> add \<^named_theorems>\<open>tv_entry_intact\<close> [@{thm wf_intact} OF [fact "rep_wf"]]
   |> add \<^named_theorems>\<open>tv_exit_layout\<close> [fact "peano_layout_axioms"]
   |> add \<^named_theorems>\<open>tv_exit_defs\<close> defs
   |> add \<^named_theorems>\<open>tv_match_cases\<close> @{thms exit_bool_head}
 end

fun cover ctxt locale goal =
 let
   val spec = at 1 (conclusion goal)
   val rules = def ctxt (at 1 spec)
   val fact = literal ctxt locale
   fun consume context i =
     REPEAT_DETERM (resolve_tac context @{thms exI conjI} i ORELSE assume_tac context i)
   fun point {context,prems,...} =
     let
       val exact = fact "rep_exact"
       fun row a = map_filter (fn b => try (fn () => exact OF [a,b] RS @{thm conjunct2}) ()) prems
       val same = maps row prems
       val stepper = resolve_tac context
       val r = stepper prems
     in (stepper @{thms apart_contra} THEN' r THEN' stepper same THEN' stepper same THEN' r THEN' r) 1 end
   fun witness {context,concl,...} =
    let
      fun collect (t as a $ b) acc =
           if Term.head_of t aconv @{term peano_layout.rep} andalso
              length (snd (strip_comb t)) = 7 andalso not (Term.is_open b)
           then b :: acc else collect a (collect b acc)
        | collect (Abs (_,_,b)) acc = collect b acc
        | collect _ acc = acc
      val ns = collect (Thm.term_of concl) []
      val _ = TV_Certificate.require (not (null ns)) "no owned fields"
      val _ = writeln ("TV_PACK " ^ string_of_int (length ns))
      val adt = at 0 (at 0 (conclusion (Thm.prop_of (fact "rep_wf"))))
      val ct = Thm.cterm_of context
      val packed = Drule.infer_instantiate context [(("adt",0),ct adt),
          (("ns",0),ct (HOLogic.mk_list @{typ nat} ns))] @{thm peano_layout.pack_chains}
          OF [fact "peano_layout_axioms"]
    in Method.insert_tac context [packed] 1 THEN
       asm_full_simp_tac (context addsimps @{thms unique_cons_def}) 1 THEN
       Clasimp.auto_tac (context addsimps @{thms apart_union}) THEN
       consume context 1 end
   fun project {context,prems,...} =
     let
       fun parts th =
         (case try (fn t => t RS @{thm conjunct1}) th of
             SOME a => parts a @ parts (th RS @{thm conjunct2})
           | NONE => [th])
       val pieces = maps (parts o Object_Logic.rulify context) prems
       val step = SOLVED' (resolve_tac context pieces THEN_ALL_NEW resolve_tac context prems)
     in REPEAT_DETERM (resolve_tac context @{thms conjI} 1 ORELSE step 1) end
   fun run context =
     let val ss = context addsimps (rules @ def ctxt (at 0 spec) @ [fact "legal_iff"])
         val finish = Clasimp.auto_tac ss THEN consume context 1 THEN
            ALLGOALS (Subgoal.FOCUS point context)
     in (resolve_tac context @{thms src_interface} 1 THEN
         asm_full_simp_tac (context addsimps (rules @ @{thms split_paired_all})) 1 THEN
         Subgoal.FOCUS witness context 1 THEN finish)
        ORELSE (resolve_tac context @{thms tgt_interface} 1 THEN Clasimp.auto_tac ss THEN consume context 1 THEN ALLGOALS (Subgoal.FOCUS project context)) end
 in Goal.prove ctxt [] [] goal (fn {context,...} => run context) end

(* Recompute constructor and copy facts from the normalized match. *)
val check = TV_Certificate.require
fun action t = Term.strip_abs_body (at 0 (conclusion t))
fun closed t = not (Term.is_open t orelse Term.exists_subterm (fn Var _ => true | Free _ => true | _ => false) t)
fun certify_static label (xs,ge,extras) lthy =
 let
   val _ = check (forall closed xs andalso forall (fn x => member (op =) ["ctor_for"] (head x)) xs) "not static"
   val vals = if null xs then [] else Code_Evaluation.dynamic_value_strict lthy (HOLogic.mk_list (fastype_of (hd xs)) xs) |> HOLogic.dest_list
   fun types t =
     let val (_,pair) = HOLogic.dest_prod (at 0 t)
         val (ts,ty) = HOLogic.dest_prod pair
     in ty :: HOLogic.dest_list ts end
   val copies = distinct (op aconv) (extras @ maps types vals) |> map (fn ty => @{term builtin_copy} $ ge $ ty)
   val _ = check (forall closed copies) "open copy query"
   val decisions = Code_Evaluation.dynamic_value_strict lthy (HOLogic.mk_list @{typ bool} copies) |> HOLogic.dest_list
   val pairs = (xs ~~ vals) @ (copies ~~ decisions)
   val eqs = map HOLogic.mk_eq pairs
   val cert = Goal.prove lthy [] [] (HOLogic.mk_Trueprop (foldr1 HOLogic.mk_conj eqs))
     (fn {context,...} => CONVERSION (Code_Runtime.dynamic_holds_conv context) 1 THEN resolve_tac context [@{thm TrueI}] 1)
   fun pieces 1 th = [th] | pieces n th = (th RS @{thm conjunct1}) :: pieces (n-1) (th RS @{thm conjunct2})
   val ((_,ths),ctx) = Local_Theory.note ((Binding.name label,[]),[cert]) lthy
 in (pieces (length pairs) (the_single ths),ths,ctx) end
fun links_for t =
 let
   val ge = at 1 t
   val ty = at 4 t
   val arms = HOLogic.dest_list (at 5 t)
   fun link (pat,t) =
     if head pat = "PTuple" then maps link (HOLogic.dest_list (at 0 pat) ~~ HOLogic.dest_list (at 0 t))
     else if head pat <> "PCtor" then [] else
      [@{term ctor_for} $ ge $ at 0 (at 1 (at 0 pat)) $ t]
   val extras = if head ty = "TyTuple" then HOLogic.dest_list (at 0 ty) else [ty]
 in (distinct (op aconv) (maps (fn a => link (at 0 a,ty)) arms),ge,extras) end

fun label source = Long_Name.base_name source ^ "_dispatch"
fun link source expected locale lthy =
 let
   val prep = Proof_Context.get_thm lthy (Long_Name.base_name source ^ "_prepared")
   val ready = setup lthy locale (at 3 (conclusion expected))
 in
 let
   fun item xs = writeln (space_implode "\t" ("MATCH_TEST"::xs))
   fun next name tac st = (case Seq.pull (tac st) of
     NONE => (writeln (Thm.string_of_thm lthy st); error ("blocked at " ^ name))
    | SOME (out,_) => out)
   val opened = next "entry" (TV_Resource_Entry.start (prep,[]) ready 1)
      (Goal.init (Thm.cterm_of lthy expected))
   val first = next "normalize" (TV_Match_Dispatch.normalize ready 1) opened |> Thm.solve_constraints
   val raw = action (the_single (Thm.prems_of first))
   val _ = item ["base",head raw]
   val tuple = head raw = "eval_place"
   val under = if tuple then Term.strip_abs_body (at 2 (conclusion (the_single (Thm.prems_of first)))) else @{term True}
   val query = if tuple then Term.strip_abs_body (at 0 under) else raw
   val _ = check (head query="eval_arms") "not a match"
   val (_,_,ctx) = certify_static (label source) (links_for query) lthy
 in ctx end end

fun separated goal locale =
 let val c = conclusion goal
 in locale <> "" andalso head c = "fn_refinement" andalso head (at 3 c) = "interface"
    andalso is_Const (at 1 (at 3 c)) end

fun prepare source goal locale =
 if separated goal locale then link source goal locale else I

fun derive ctxt source goal src tgt locale patterns =
 if separated goal locale then
    TV_Task.derive_with (fn context => fn _ => cover context locale)
       (setup ctxt locale (at 3 (conclusion goal))) source goal src tgt ""
       (Proof_Context.get_thms ctxt (label source))
 else TV_Task.derive ctxt source goal src tgt locale patterns
end
\<close>
end
