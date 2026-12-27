theory TV_Recursive_Exit
imports TV_Recursive_Cover
begin

section \<open>Returning a constructor with a boxed recursive result\<close>
text \<open>Transfer a child result to the pre-call memory, allocate the
  enclosing box, then retire the computed suffix. The strict variant
  additionally tracks dead cells outside the result. Unresolved cases
  keep the entry method's original continuation.\<close>

context peano_layout
begin
lemma view_exclusive: "exclusive_shape (pn n)"
  using rep_exclusive[of n] by (simp only: rep_def)
lemma view_step:
  "pn (Suc n) = unique_ctor adt suc [unique_box (pn n)]"
proof (rule ext)+
  fix s F v
  have iff: "rep s F v (Suc n) \<longleftrightarrow> (\<exists>h x G. v=VCtor adt suc [VBox h] \<and>
      F=insert (heap_root h) G \<and> at_nat (heap_cells s) h=Some (BoxValue x) \<and>
      rep s G x n \<and> heap_root h \<notin> G)"
    unfolding rep_step by (blast dest: no_cycle)
  show "pn (Suc n) s F v = unique_ctor adt suc [unique_box (pn n)] s F v"
    by (simp only: rep_def[symmetric] iff unique_ctor_def unique_fields.simps unique_cons_def unique_box_def)
       (auto simp del: at_nat.simps)
qed
end

lemma child_shared:
  "(\<exists>H. P t H v \<and> H \<subseteq> fresh_heap p) \<and>
    ((\<exists>k. stack_slots t=stack_slots p @ replicate k StackDead) \<and>
    (\<exists>cs. heap_cells t=heap_cells p @ cs) \<and> other) \<Longrightarrow>
    box_effect p {} t \<and> fresh_result P p t v"
  unfolding fresh_result_def by (elim conjE exE, rule conjI, rule prefix_keep, assumption+, blast)

lemma child_value:
  assumes h: "(\<exists>H. P t H v \<and> H \<subseteq> fresh_heap p) \<and>
     ((\<exists>m. stack_slots t = stack_slots p @ replicate m StackDead) \<and>
      length (heap_cells p) \<le> length (heap_cells t) \<and>
      (\<forall>x F. [w] = [x] \<longrightarrow> R p F x \<longrightarrow>
       (\<forall>j<length (heap_cells p). at_nat (heap_cells t) j =
         (if heap_root j \<in> F then Some HeapDead else at_nat (heap_cells p) j))))"
     and copy: "R p F w" and young: "F \<subseteq> fresh_heap u" and ext: "appended u p"
  shows "box_effect u {} t \<and> fresh_result P u t v"
proof -
  have e: "box_effect p F t" using h copy unfolding box_effect_def by (simp only: list.inject, blast)
  have r: "fresh_result P p t v" using h unfolding fresh_result_def by blast
  show ?thesis by (rule conjI, rule box_result_clone(1)[OF ext young e r], rule box_result_clone(2)[OF ext young e r])
qed
lemma wrap_fresh:
 fixes P :: shape
 assumes child: "box_effect p {} t \<and> fresh_result P p t x"
 and law: "exclusive_shape P"
 shows "box_effect p {} (t\<lparr>heap_cells:=heap_cells t @ [BoxValue x]\<rparr>) \<and>
     fresh_result (unique_ctor adt tag [unique_box P]) p
       (t\<lparr>heap_cells:=heap_cells t @ [BoxValue x]\<rparr>)
       (VCtor adt tag [VBox (length (heap_cells t))])"
proof -
 note r=box_result_alloc[OF law child[THEN conjunct1] child[THEN conjunct2]]
 show ?thesis
   apply (rule conjI, rule r(1))
   using r(2) unfolding fresh_result_def unique_ctor_def
   by (blast intro: one_field)
qed
lemma wrap_law:
 "exclusive_shape P \<Longrightarrow> exclusive_shape (unique_ctor adt tag [unique_box P])"
 by (rule ctor_exclusive, simp add: box_exclusive)
lemma kept_read:
 assumes eff: "box_effect s {} t"
     and read: "Option.bind (root_value s i) (project_value ps) = Some a"
     and law: "exclusive_shape R" and rep: "R s F a"
 shows "(\<exists>k. stack_slots t=stack_slots s @ replicate k StackDead) \<and>
    (\<exists>cs. heap_cells t=heap_cells s @ cs) \<and>
    (\<exists>r qs b G. [VRef Shared (Place i ps)]=[VRef Shared (Place r qs)] \<and>
       Option.bind (root_value t r) (project_value qs) = Some b \<and> R t G b)"
proof -
 obtain k cs where st: "stack_slots t=stack_slots s @ replicate k StackDead" and hp: "heap_cells t=heap_cells s @ cs"
   by (rule keep_suffix[OF eff])
 have r: "Option.bind (root_value t i) (project_value ps) = Some a"
   using read by (cases i) (auto simp: st hp nth_append split: if_splits)
 have live: "R t F a" by (rule box_effect_keep[OF law rep eff], simp)
 show ?thesis by (intro conjI, rule exI, rule st, rule exI, rule hp, intro exI conjI, rule refl, rule r, rule live)
qed

definition clean_result where
 "clean_result (P::shape) s t v \<longleftrightarrow>
    (\<exists>H. P t H v \<and> H \<subseteq> fresh_heap s \<and>
     (\<forall>i. length (heap_cells s) \<le> i \<longrightarrow> i < length (heap_cells t) \<longrightarrow>
       heap_root i \<notin> H \<longrightarrow> at_nat (heap_cells t) i = Some HeapDead))"

lemma child_strict:
 assumes h: "(\<exists>H. B y u H v) \<and>
    (\<forall>F z H. (\<exists>x xs G K. [w] = x # xs \<and> F = G \<union> K \<and> G \<inter> K = {} \<and>
       R t G x \<and> xs = [] \<and> K = {}) \<longrightarrow> B z u H v \<longrightarrow> settled t F u H)"
 and copy: "R t G w" and young: "G \<subseteq> fresh_heap s" and ext: "appended s t" and full: "covers_new s t G"
 shows "box_effect s {} u \<and> clean_result (B y) s u v"
proof -
 obtain H where r: "B y u H v" using h by blast
 have e: "settled t G u H" using h copy r by (simp only: list.inject, fastforce)
 have f: "H \<subseteq> fresh_heap s" using e young fresh_sub[OF ext] unfolding settled_def by blast
 have call: "box_effect t (G-H) u" using e unfolding settled_def by blast
 have young': "G-H \<subseteq> fresh_heap s" using young by blast
 have trivial: "fresh_result (\<lambda>_ _ _. True) t u v" unfolding fresh_result_def by auto
 have eff: "box_effect s {} u" by (rule box_result_clone(1)[OF ext young' call trivial])
 have dead: "at_nat (heap_cells u) i = Some HeapDead"
    if a: "length (heap_cells s) \<le> i" "i < length (heap_cells u)" "heap_root i \<notin> H" for i
 proof (cases "i < length (heap_cells t)")
  case True
  have inG: "heap_root i \<in> G-H" using full a True unfolding covers_new_def by blast
  show ?thesis using call[unfolded box_effect_def,THEN conjunct2,THEN conjunct2,rule_format,OF True] inG by simp
 next
  case False
  show ?thesis using e a not_less[THEN iffD1,OF False] unfolding settled_def by blast
 qed
 show ?thesis using eff r f dead unfolding clean_result_def by blast
qed

lemma wrap_clean:
 assumes child: "box_effect p {} t \<and> clean_result P p t x" and law: "exclusive_shape P"
 shows "box_effect p {} (t\<lparr>heap_cells:=heap_cells t @ [BoxValue x]\<rparr>) \<and>
     clean_result (unique_ctor adt tag [unique_box P]) p
       (t\<lparr>heap_cells:=heap_cells t @ [BoxValue x]\<rparr>)
       (VCtor adt tag [VBox (length (heap_cells t))])"
proof -
 let ?j="length (heap_cells t)"
 let ?u="t\<lparr>heap_cells:=heap_cells t @ [BoxValue x]\<rparr>"
 obtain H where r: "P t H x" and f: "H \<subseteq> fresh_heap p" and d:
   "\<And>i. length (heap_cells p) \<le> i \<Longrightarrow> i < ?j \<Longrightarrow> heap_root i \<notin> H \<Longrightarrow> at_nat (heap_cells t) i = Some HeapDead"
   using child unfolding clean_result_def by blast
 have fr: "fresh_result P p t x" using r f unfolding fresh_result_def by blast
 have eff: "box_effect p {} ?u" by (rule box_result_alloc(1)[OF law child[THEN conjunct1] fr])
 have out: "unique_box P ?u (insert (heap_root ?j) H) (VBox ?j)"
   by (rule box_join[OF law r],simp,simp,rule region_after[OF box_facts(2)[OF law r]],simp)
 have fresh: "insert (heap_root ?j) H \<subseteq> fresh_heap p"
    using f child[THEN conjunct1] by (auto simp: fresh_heap_def box_effect_def)
 have dead: "at_nat (heap_cells ?u) i = Some HeapDead"
    if a: "length (heap_cells p) \<le> i" "i < length (heap_cells ?u)" "heap_root i \<notin> insert (heap_root ?j) H" for i
 proof -
  have lt: "i < ?j" using a by (auto simp: less_Suc_eq)
  show ?thesis using d[OF a(1) lt] a(3) lt by (simp add: nth_append)
 qed
 show ?thesis using eff fresh dead one_field[where P="unique_box P",OF out] unfolding clean_result_def unique_ctor_def by blast
qed

lemma packed_wrap: "packed_shape P \<Longrightarrow> packed_shape (unique_ctor adt tag [unique_box P])"
  by (rule packed_ctor,simp add: packed_box)

lemma strict_suffix:
 fixes p s u :: memory
 assumes eff: "box_effect p {} u" and fr: "clean_result P p u w"
    and law: "packed_shape P"
    and st: "stack_slots p = stack_slots s @ slots"
    and hp: "heap_cells (cleanup_from (length (stack_slots s)) u) = heap_cells t"
    and cl: "cleared u F t" and old: "roots_in s F"
    and len: "length (heap_cells p) = length (heap_cells s)"
    and same: "\<And>i. heap_root i \<notin> F \<Longrightarrow> at_nat (heap_cells p) i = at_nat (heap_cells s) i"
    and size: "length (heap_cells t) = length (heap_cells u)"
 shows "(\<exists>H. P (cleanup_from (length (stack_slots s)) u) H w) \<and>
   (\<forall>Q H. packed_shape Q \<longrightarrow> Q (cleanup_from (length (stack_slots s)) u) H w \<longrightarrow>
      settled s F (cleanup_from (length (stack_slots s)) u) H)"
proof -
 let ?v = "cleanup_from (length (stack_slots s)) u"
 have plain: "fresh_result P p u w" using fr unfolding clean_result_def fresh_result_def by blast
 have e: "box_effect s F ?v" by (rule suffix_exit[OF eff plain packed_law[OF law] st hp cl old len same size,THEN conjunct2])
 obtain H where r: "P u H w" and f: "H \<subseteq> fresh_heap p" and d:
   "\<And>i. length (heap_cells p) \<le> i \<Longrightarrow> i < length (heap_cells u) \<Longrightarrow> heap_root i \<notin> H \<Longrightarrow> at_nat (heap_cells u) i = Some HeapDead"
   using fr unfolding clean_result_def by blast
 have fs: "H \<subseteq> fresh_heap s" using f len by (simp add: fresh_heap_def)
 have sep: "F \<inter> H = {}" using roots_apart[OF old fs] by blast
 have b: "P ?v H w" by (rule box_facts(3)[OF packed_law[OF law] r])
    (use sep cl hp in \<open>unfold cleared_def, fastforce\<close>)
 have eq: "F-H=F" using sep by blast
 have keep: "settled s F ?v H" unfolding settled_def eq
   apply (intro conjI, use fs in blast, rule e)
   apply (simp only: hp size)
   using cl d len unfolding cleared_def by (metis (no_types, lifting))
 show ?thesis
   apply (intro conjI, rule exI, rule b)
   apply (intro allI impI)
   by (metis packed_unique law b keep)
qed

lemma bit_value: "bit_shape b s F v \<Longrightarrow> v = VBool b"
  by (simp add: shape_of_def rel_scalar_def)
lemma strict_restore:
 "(\<forall>Q H. packed_shape Q \<longrightarrow> Q t H w \<longrightarrow> settled s F t H) \<Longrightarrow>
  packed_shape (R y) \<Longrightarrow> R y t H w \<Longrightarrow> settled s F t H" by blast

ML \<open>
structure TV_Recursive_Exit =
struct
open TV_Forward
fun finish pack ({shapes,laws=registered,...}: TV_Unified.facts) ctxt =
 let
  fun start ({context,prems,concl,...}:Subgoal.focus) =
   let
    val add = TV_Recursive_Entry.combine
    val layouts = TV_Heap_Exit.layouts context
    val defs = Named_Theorems.get context \<^named_theorems>\<open>tv_exit_defs\<close>
    val rep = add @{thms peano_layout.rep_def} layouts
    val unfold = Local_Defs.unfold context (defs @ rep @ @{thms fresh_result_def})
    val known = filter (fn th => Thm.nprems_of th=0) prems
    val ps = map unfold known
    fun discharge h r =
      Thm.implies_elim (Thm.instantiate_beta (Thm.match (Thm.cprem_of r 1,Thm.cprop_of h)) r) h
    fun add rules xs = maps (fn r => map_filter (fn h => try (discharge h) r) xs) rules
    val strict = fold (fn _ => fn acc => add acc known) (1 upto 5) @{thms child_strict}
    val shared = add @{thms child_shared} ps
    val owned = fold (fn _ => fn acc => add acc ps) (1 upto 4) @{thms child_value}
    val laws = TV_Recursive_Entry.combine @{thms peano_layout.view_exclusive} layouts @ shapes @ registered
    (* Children with a settled effect require an allocation proof.
       Neither the weaker value rule nor the read rule implies it. *)
    val strong = not (null strict)
    val wrap = TV_Recursive_Entry.combine (if strong then add @{thms wrap_clean} strict else add @{thms wrap_fresh} (shared@owned)) laws
    fun choose u = case strip_comb u of
       (Const(@{const_name VCtor},_),[a,b,vs]) =>
         (case HOLogic.dest_list vs of [v] => if head v="VBox" andalso head (at 0 v)=head @{term "length :: bool list \<Rightarrow> nat"} then SOME (a,b) else NONE | _ => NONE)
     | _ => NONE
    fun find u = case choose u of SOME x => SOME x | NONE =>
      (case u of a $ b => (case find a of SOME x => SOME x | _ => find b)
        | Abs (_,_,b) => find b | _ => NONE)
    val (adt,tag) = the (find (Thm.term_of concl))
    fun inst th = Drule.infer_instantiate context [(("adt",0),Thm.cterm_of context adt),(("tag",0),Thm.cterm_of context tag)] th
    val wrapped = inst (the_single wrap)
    val run = wrapped RS @{thm conjunct1}
    val fr = wrapped RS @{thm conjunct2}
    val out_laws = map inst (if strong then TV_Recursive_Entry.combine @{thms packed_wrap} pack else TV_Recursive_Entry.combine @{thms wrap_law} laws)
    val rawps = map (Local_Defs.unfold context rep) known
    val p = at 0 (conclusion (Thm.prop_of run))
    val st = Simplifier.rewrite context (Thm.cterm_of context (@{term "stack_slots :: memory \<Rightarrow> _"} $ p))
          |> (fn t => t RS @{thm meta_eq_to_obj_eq})
    val hp = Simplifier.simplify (context addsimps (add @{thms bit_value} known @ @{thms retire_dead_power})) (@{thm cleanup_heap} OF [st,run])
    val u = at 2 (conclusion (Thm.prop_of run))
    val right = Thm.symmetric (Simplifier.rewrite context (Thm.cterm_of context (@{term "heap_cells :: memory \<Rightarrow> _"} $ u))) RS @{thm meta_eq_to_obj_eq}
    val hp = the_default hp (try (fn () => @{thm trans} OF [hp,right]) ())
    val exit = if strong then @{thm strict_suffix} else @{thm suffix_exit}
    val raw = the_single (TV_Recursive_Entry.combine [exit OF [run,fr]] out_laws) OF [st,hp]
    val rule = resolve_tac context
    val live = add (TV_Recursive_Entry.combine (TV_Recursive_Entry.combine @{thms release_live} laws) rawps) [run]
    val rs = TV_Recursive_Entry.combine (TV_Recursive_Entry.combine @{thms box_facts(2)} laws) rawps
    val cycles = fold (fn facts => fn acc => TV_Recursive_Entry.combine acc facts)
       [layouts,known,known] @{thms peano_layout.no_cycle}
    val lower = add @{thms known_cell} rawps
    val protect = add @{thms outside_update} (cycles @ rawps)
    val side = (context |> Splitter.add_split @{thm if_split}) delsimps @{thms at_nat.simps} addsimps
       (filter (fn th => head (conclusion (Thm.prop_of th))="Not") known @ cycles @ lower @ protect @ map (Local_Defs.unfold context @{thms roots_in_def}) rs @ @{thms roots_in_def})
    (* Follow the computed drop expression until the untouched state. *)
    fun release i st =
      (rule @{thms release_empty} ORELSE'
       (rule [@{thm release_handle} OF [run]] THEN' release) ORELSE'
       (rule live THEN' release)) i st
    fun apply_tac tac st = fst (the (Seq.pull (tac st)))
    val used = apply_tac (release 1) raw
    val extra = (context |> Splitter.add_split @{thm if_split}) addsimps (cycles @ lower @ @{thms nth_list_update})
    val out = apply_tac (ALLGOALS (asm_full_simp_tac side) THEN ALLGOALS (asm_full_simp_tac extra)) used
    val _ = if Thm.nprems_of out = 0 then () else raise Match
    val result = Simplifier.simplify (put_simpset HOL_basic_ss context addsimps @{thms Un_empty_right Un_empty_left insert_is_Un[symmetric]}) out
    val value = result RS @{thm conjunct1}
    val effect = result RS @{thm conjunct2}
    val normalize = put_simpset HOL_basic_ss context addsimps
      ((if null layouts then @{thms ref_effect_def TV_Shape_Witness.ref_input_def} else defs)
       @ rep @ TV_Recursive_Entry.combine @{thms peano_layout.view_step} layouts @ @{thms fresh_result_def})
    val closed = rule [Simplifier.simplify normalize value]
    val read = rule (add @{thms kept_read} [effect]) THEN' rule known
    val direct = (read THEN' rule (laws @ TV_Recursive_Entry.combine @{thms wrap_law} laws))
    val opened = (context delsimps @{thms at_nat.simps}) addsimps (known @ defs @ @{thms unique_cons_def unique_fields.simps unique_ctor_def unique_box_def})
    val foldback = put_simpset HOL_basic_ss context addsimps (map_filter (try Thm.symmetric) defs)
    val intro = REPEAT_ALL_NEW (rule @{thms exI conjI})
    val restore = intro THEN_ALL_NEW (TRY o rule (rawps @ cycles @ @{thms refl}))
    val shared_goal = direct THEN' simp_tac opened THEN' simp_tac foldback THEN'
        (restore THEN_ALL_NEW asm_full_simp_tac (context addsimps (rawps @ maps (TV_Match_Dispatch.pieces o Simplifier.simplify context) rawps @ @{thms shape_of_def rel_scalar_def})))
    val eqs = TV_Recursive_Entry.combine (TV_Recursive_Entry.combine @{thms peano_layout.rep_key} layouts) known
    val unroll = (context delsimps @{thms at_nat.simps} |> Splitter.del_split @{thm if_split}) addsimps
       (defs @ known @ eqs @ TV_Recursive_Entry.combine @{thms peano_layout.rep_step} layouts @ @{thms box_effect_def})
    val major = Simplifier.simplify unroll effect
    val keys = TV_Recursive_Entry.combine (TV_Recursive_Entry.combine @{thms packed_key} pack) known
    val base = context addsimps (lower @ keys @ known @ @{thms shape_of_def rel_scalar_def})
    val simp = base addsimps (maps (TV_Match_Dispatch.pieces o Simplifier.simplify base) rawps)
    val strict_goal = if not strong then K no_tac else simp_tac simp THEN' rule @{thms conjI} THEN' rule [value]
      THEN' (REPEAT_ALL_NEW (rule @{thms allI impI}) THEN_ALL_NEW (rule (TV_Recursive_Entry.combine [@{thm strict_restore} OF [effect]] pack) THEN' assume_tac context))
    val owned_goal = Method.insert_tac context [major] THEN' asm_full_simp_tac unroll
   in (if strong then strict_goal else (rule @{thms conjI} THEN' SOLVED' (simp_tac normalize THEN' closed) THEN'
       (if null shared then owned_goal else simp_tac normalize THEN' shared_goal))) 1 end
   handle Option => no_tac | Empty => no_tac | Match => no_tac
    | TERM _ => no_tac | THM _ => no_tac | TYPE _ => no_tac | Subscript => no_tac
 in simp_tac ((ctxt delsimps @{thms at_nat.simps}) addsimps @{thms collapse_cleanup parameter_memory_def}) THEN' Subgoal.FOCUS start ctxt end

val exact_copy = Attrib.setup_config_bool \<^binding>\<open>tv_exact_copy\<close> (K true)
fun tactic (data as {shapes,laws,patterns,...}:TV_Unified.facts) ctxt =
 let
   val defs=Named_Theorems.get ctxt \<^named_theorems>\<open>tv_exit_defs\<close>
   fun view th = case TV_Forward.conclusion (Thm.prop_of th) of
        Const (@{const_name box_laws},_) $ (r $ Var _) $ _ $ _ $ _ => SOME r
      | _ => NONE
   val encs=map_filter view (shapes @ laws)
   fun equation th = case try (HOLogic.dest_eq o TV_Forward.conclusion o Thm.prop_of) th of
       SOME (lhs,_) => member (op aconv) encs (Term.head_of lhs)
     | NONE => false
   val eqs=Thm.merge_thms (patterns,filter equation defs)
   val packed=if Config.get ctxt exact_copy then
       map_filter (try (TV_Exact_Copy.packed ctxt eqs)) (shapes @ laws) else []
   val enter=TV_Recursive_Entry.tactic_with packed data ctxt
 in if Config.get ctxt TV_Unified.exits then
      enter THEN_ALL_NEW (TRY o SOLVED' (finish packed data ctxt))
    else enter end
end
\<close>
end
