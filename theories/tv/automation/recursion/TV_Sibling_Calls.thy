theory TV_Sibling_Calls
imports TV_Direct_Calls
begin

section \<open>Transport an input over a child call and combine fresh boxed results\<close>

text \<open>These rules require a pair of consecutive allocations in the
  actual states returned by the child calls. The old heap is preserved
  by framing the first result across the second call. No conclusion
  about the enclosing scope or the caller's cleanup is drawn here.\<close>

lemma child_consumed:
 assumes call: "(\<exists>H. P t H v \<and> H \<subseteq> fresh_heap p) \<and>
           (\<forall>x F. [w] = [x] \<longrightarrow> R p F x \<longrightarrow> box_effect p F t)"
     and copy: "R p F w" and young: "F \<subseteq> fresh_heap u" and ext: "appended u p"
  shows "box_effect u {} t \<and> fresh_result P u t v"
proof -
  have e: "box_effect p F t" using call copy by blast
  have r: "fresh_result P p t v" using call unfolding fresh_result_def by blast
  show ?thesis by (rule conjI, rule box_result_clone(1)[OF ext young e r], rule box_result_clone(2)[OF ext young e r])
qed
lemma suffix_exists:
 "box_effect s {} t \<Longrightarrow>
   \<exists>k cs. stack_slots t=stack_slots s @ replicate k StackDead \<and> heap_cells t=heap_cells s @ cs"
 by (erule keep_suffix,blast)
lemma framed:
 assumes h: "exclusive_shape P" "P s F v"
   and kept: "\<And>i. heap_root i \<in> F \<Longrightarrow> i<length (heap_cells s) \<Longrightarrow>
        at_nat (heap_cells u) i = at_nat (heap_cells s) i"
 shows "P u F v"
 by (rule box_facts(3)[OF h],rule kept, assumption,rule in_range[OF h], assumption)
lemma join_results:
  fixes P Q :: shape
  assumes l: "exclusive_shape P"
    and e: "box_effect s {} t" and a: "fresh_result P s t x"
    and d: "box_effect t {} u" and b: "fresh_result Q t u y"
  shows "box_effect s {} u \<and> fresh_result (unique_ctor adt tag [P,Q]) s u (VCtor adt tag [x,y])"
proof -
  obtain F where r: "P t F x" and f: "F \<subseteq> fresh_heap s" using a unfolding fresh_result_def by blast
  obtain G where q: "Q u G y" and g: "G \<subseteq> fresh_heap t" using b unfolding fresh_result_def by blast
  have h: "P u F x" by (rule box_effect_keep[OF l r d],simp)
  have dis: "F \<inter> G={}" by (rule roots_apart[OF box_facts(2)[OF l r] g])
  have le: "length (heap_cells s) \<le> length (heap_cells t)" using e unfolding box_effect_def by simp
  have fields: "unique_fields [P,Q] u (F \<union> G) [x,y]"
    using h q dis by (auto simp: unique_cons_def)
  have young: "F \<union> G \<subseteq> fresh_heap s" using f heap_step[OF g le] by blast
  obtain m cs where m: "stack_slots t=stack_slots s @ replicate m StackDead" "heap_cells t=heap_cells s @ cs"
     by (rule keep_suffix[OF e])
  obtain n ds where n: "stack_slots u=stack_slots t @ replicate n StackDead" "heap_cells u=heap_cells t @ ds"
     by (rule keep_suffix[OF d])
  have keep: "box_effect s {} u"
    by (rule prefix_keep[where k="m+n" and cs="cs@ds"]) (simp_all add:m n replicate_add)
  show ?thesis using fields young keep unfolding fresh_result_def unique_ctor_def by blast
qed
lemma joined_boxes:
  fixes P Q :: shape
  assumes first: "box_effect s {} t \<and> fresh_result P s t x"
      and later: "box_effect (t\<lparr>heap_cells:=heap_cells t @ [BoxValue x]\<rparr>) {} u \<and>
            fresh_result Q (t\<lparr>heap_cells:=heap_cells t @ [BoxValue x]\<rparr>) u y"
      and l: "exclusive_shape P" and r: "exclusive_shape Q"
  shows "box_effect s {} (u\<lparr>heap_cells:=heap_cells u @ [BoxValue y]\<rparr>) \<and>
    fresh_result (unique_ctor adt tag [unique_box P,unique_box Q]) s
      (u\<lparr>heap_cells:=heap_cells u @ [BoxValue y]\<rparr>)
      (VCtor adt tag [VBox (length (heap_cells t)),VBox (length (heap_cells u))])"
  by (rule join_results[OF box_exclusive[OF l]
    box_result_alloc(1)[OF l first[THEN conjunct1] first[THEN conjunct2]]
    box_result_alloc(2)[OF l first[THEN conjunct1] first[THEN conjunct2]]
    box_result_alloc(1)[OF r later[THEN conjunct1] later[THEN conjunct2]]
    box_result_alloc(2)[OF r later[THEN conjunct1] later[THEN conjunct2]]])

ML \<open>
structure TV_Sibling_Calls =
struct
open TV_Recursive_Entry
fun resources again (args:TV_Unified.facts) ctxt =
 let
  fun focus ({context,prems,concl,...}:Subgoal.focus) =
   let
    val defs=Named_Theorems.get context \<^named_theorems>\<open>tv_exit_defs\<close>
    val known=filter (fn th => Thm.nprems_of th=0) prems
    val ps=map (Local_Defs.unfold context defs) known
    fun discharge h r =
      Thm.implies_elim (Thm.instantiate_beta (Thm.match (Thm.cprem_of r 1,Thm.cprop_of h)) r) h
    fun add rules xs = maps (fn r => map_filter (fn h => try (discharge h) r) xs) rules
    val shared=add @{thms child_shared} ps
    val owned=fold (fn _ => fn acc=>add acc ps) (1 upto Thm.nprems_of @{thm child_consumed}) @{thms child_consumed}

    val children=owned @ shared
    fun close () =
        let val paired=add (add @{thms joined_boxes} children) children
            val ready=fold (fn _ => fn ts=>maps (fn th=>map_filter (fn h=>try (fn () => th OF [h]) ()) (#shapes args)) ts)
              (1 upto 2) paired
            fun ctor t = case strip_comb t of
                 (Const (@{const_name VCtor},_),[a,b,vs]) =>
                   (case try HOLogic.dest_list vs of
                      SOME xs => if not (null xs) andalso forall (fn x=>head x="VBox"
                         andalso head (at 0 x)=head @{term "length :: bool list \<Rightarrow> nat"}) xs
                         then SOME (a,b) else NONE
                    | NONE => NONE)
               | _ => NONE
            fun find t = case ctor t of SOME c => SOME c | NONE =>
                  (case t of a $ b => (case find a of SOME c=>SOME c | NONE=>find b)
                     | Abs(_,_,u)=>find u | _=>NONE)
            val (adt,tag)=the (find (Thm.term_of concl))
        in Drule.infer_instantiate context [(("adt",0),Thm.cterm_of context adt),
            (("tag",0),Thm.cterm_of context tag)] (the_single ready) end
    val ret=if again then close () else the_single children
    val eff=ret RS @{thm conjunct1}
    val rule=eresolve_tac context
   in (Method.insert_tac context [ret,eff RS @{thm suffix_exists}] THEN'
       rule @{thms exE} THEN' rule @{thms exE} THEN' (REPEAT_DETERM o rule @{thms conjE})) 1 end
   handle Empty=>no_tac | Match=>no_tac | Option=>no_tac
 in Subgoal.FOCUS focus ctxt end
fun carry select (data:TV_Unified.facts) ctxt =
 let
  fun derive ({context,prems,concl,...}:Subgoal.focus) =
   let
    val known=filter (fn t=>Thm.nprems_of t=0) prems
    val z=at 1 (conclusion (Thm.term_of concl))
    val reps=combine (combine @{thms framed} (#shapes data)) known
    val disj=map (Simplifier.simplify (put_simpset HOL_basic_ss context addsimps @{thms Un_empty_right Un_empty_left})) known
    val avoid=combine @{thms outside_update} (known @ combine @{thms separated_roots} disj)
    val ss=(context delsimps @{thms at_nat.simps}) addsimps (known @ avoid @ @{thms before_end})
    fun transport u th =
      let val raw=Drule.infer_instantiate context [(("u",0),Thm.cterm_of context u)] th
          val out=fst (the (Seq.pull (SOLVED' (asm_full_simp_tac ss) 1 raw)))
      in out end
    val carried=map_filter (try (transport z)) reps
   in Method.insert_tac context (select carried) 1 end
   handle TERM _ => no_tac | Subscript => no_tac
 in Subgoal.FOCUS derive ctxt end

fun second select f packed (data as {links,shapes,legal,...}:TV_Unified.facts) ctxt =
 let
    val rule=resolve_tac ctxt
    val table=maps TV_Match_Dispatch.pieces links
    val link=SOLVED' (rule table)
    val call=rule @{thms item_operands instance_operands} THEN' link THEN' rule @{thms singleton_operand}
    val invoke=if not (Config.get ctxt transfer) then K no_tac else operand table ctxt THEN' (TRY o clone_frame packed shapes ctxt) THEN' (TRY o (if Config.get ctxt reuse then recur f shapes legal ctxt else K no_tac))
 in rule @{thms tv_list_cons} THEN' rule @{thms tv_box_new} THEN' call THEN' resources false data ctxt THEN' carry select data ctxt THEN' (TRY o invoke) THEN' (TRY o (rule @{thms tv_list_nil} THEN' simp_tac ctxt THEN' resources true data ctxt)) end


(* The selector is used only for the diagnostic omission of established
   facts. The normal method transports every provably live input. *)
fun run select (data:TV_Unified.facts) ctxt = SUBGOAL (fn (g,i) =>
 let
  val c = conclusion g
  val typed = head c = "instance_refinement"
  val f = at (if typed then 3 else 2) c
  val packed = map_filter (try (TV_Exact_Copy.packed ctxt (#patterns data))) (#shapes data)
 in (tactic_with packed data ctxt THEN_ALL_NEW (TRY o second select f packed data ctxt)) i end
 handle Match => no_tac | TERM _ => no_tac | Subscript => no_tac)
fun tactic data ctxt = run (if Config.get ctxt TV_Heap_Exit.carry then I else K []) data ctxt
end
\<close>
end
