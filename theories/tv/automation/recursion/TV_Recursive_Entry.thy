theory TV_Recursive_Entry
imports TV_Exact_Copy
begin

section \<open>Entering a unary recursive call\<close>

text \<open>Keep the type arguments of the prepared item. The induction
  hypothesis quantifies over the new arguments and their own memory.
  Neither caller cleanup nor the result assertion is discharged by the
  induction step itself.\<close>

lemma instantiated_path:
 assumes "function_context ge p \<noteq> None" "Q (VInstance p (t#ts)) s"
 shows "tv_expr_at ge fr (Expr (EPath (PathRef raw (Some p)) (t#ts)) (Some ft)) s Q"
 apply (rule expr_stepI)
 using assms by (simp add: eval_expr_step_def Let_def eval_path_def)

lemma instance_operands:
 assumes item: "function_context ge p \<noteq> None"
   and args: "tv_args_at ge fr es s (\<lambda>vs u. tv_instance_at ge p (t#ts) vs u Q)"
 shows "tv_expr_at ge fr (Expr (ECall (Expr (EPath (PathRef raw (Some p)) (t#ts)) (Some ft)) [] es) (Some ty)) s Q"
 apply (rule resource_call, simp add: item)
 apply (rule instantiated_path[OF item])
 by (simp only: rval.case eval_call_with_types_def[symmetric] args)

lemma clone_in_frame:
 assumes shape: "exclusive_shape P" and rep: "P s F x"
   and kept: "\<And>i. heap_root i \<in> F \<Longrightarrow> at_nat (heap_cells u) i = at_nat (heap_cells s) i"
   and cont: "\<And>w t G. P t G w \<Longrightarrow> G \<subseteq> fresh_heap u \<Longrightarrow> appended u t \<Longrightarrow> Q w t"
 shows "reaches (\<lambda>k. clone_val k x) u Q"
proof -
 have at_u: "P u F x" by (rule box_facts(3)[OF shape rep kept])
 obtain w t G where run: "exec (\<lambda>k. clone_val k x) u w t"
   and data: "P t G w" "G \<subseteq> fresh_heap u" "appended u t"
   using box_facts(4)[OF shape at_u] by blast
 show ?thesis by (rule reaches_from_exec[OF run], rule cont[OF data])
qed

lemma allowed_single:
 assumes fam: "covers_shapes D R" and rep: "R x s F v"
 shows "owned_calls (final_arg D) [v] s"
proof -
 have "R x \<in> D" using fam by (simp add: covers_shapes_def)
 then have "[R x] \<in> final_arg D" unfolding final_arg_def by blast
 moreover have "unique_fields [R x] s F [v]" using rep by (auto simp: unique_cons_def)
 ultimately show ?thesis unfolding owned_calls_def by blast
qed
lemma allowed_read:
 assumes fam: "covers_shapes D R" and rep: "R x s F v"
     and read: "Option.bind (root_value s i) (project_value ps) = Some v"
 shows "ref_scope (reads_domain D) [VRef Shared (Place i ps)] s"
 using assms unfolding covers_shapes_def ref_scope_def belongs_def by blast
lemma shape_stack_iff:
 assumes shape: "exclusive_shape P"
 shows "P (s\<lparr>stack_slots := xs\<rparr>) F v \<longleftrightarrow> P s F v"
 by (intro iffI; erule box_facts(3)[OF shape]; simp)


lemma typed_size_entry:
 fixes f :: "'a::size \<Rightarrow> 'b"
 assumes prep: "prepare_call ge p ts = Some (env,m,theta,ps,body)"
     and step: "\<And>x vs s.
         (\<And>y ys u. size y < size x \<Longrightarrow> C ys u \<Longrightarrow> I y ys u \<Longrightarrow>
           tv_instance_at ge p ts ys u (\<lambda>v t. R (f y) ys u v t \<and> E y ys u v t)) \<Longrightarrow>
         C vs s \<Longrightarrow> I x vs s \<Longrightarrow>
         reaches (\<lambda>k. finish_call (run_body k (eval_fuel k) env m theta ps body vs)) s
          (\<lambda>v t. R (f x) vs s v t \<and> E x vs s v t)"
 shows "instance_refinement ge p ts f (interface C I R E)"
proof -
 have run: "C vs s \<Longrightarrow> I x vs s \<Longrightarrow>
   tv_instance_at ge p ts vs s (\<lambda>v t. R (f x) vs s v t \<and> E x vs s v t)" for x vs s
 proof (induction x arbitrary: vs s rule: measure_induct_rule[where f=size])
   case (less x)
   show ?case
    apply (rule reaches_shift, unfold eval_call_with_types_prepared[OF prep])
    by (rule step[OF less.IH less.prems])
 qed
 show ?thesis unfolding instance_refinement_def fn_pre_def fn_post_def interface_def
  by (simp only: fn_spec.select_convs simp_thms, blast intro: run)
qed

lemma separated_roots:
 "insert (heap_root i) F \<inter> insert (heap_root j) G = {} \<Longrightarrow> heap_root i \<notin> G"
 "insert (heap_root i) F \<inter> insert (heap_root j) G = {} \<Longrightarrow> heap_root j \<notin> F"
 by blast+
lemma before_end: "i < length xs \<Longrightarrow> at_nat (xs@ys) i = at_nat xs i"
  by (simp add: nth_append)

named_theorems tv_entry_admit "Representation implies membership in the public call domain"

ML \<open>
structure TV_Recursive_Entry =
struct
open TV_Forward
(* These switches allow individual steps to be withheld on identical inputs. *)
val transfer = Attrib.setup_config_bool \<^binding>\<open>tv_recursive_transfer\<close> (K true)
val reuse = Attrib.setup_config_bool \<^binding>\<open>tv_recursive_reuse\<close> (K true)

fun match ctxt =
 let
   val rule = resolve_tac ctxt
   val variable = rule @{thms tv_place_var} THEN'
     SOLVED' (simp_tac ctxt THEN_ALL_NEW rule @{thms refl})
 in TV_Resource_Entry.block ctxt THEN' rule @{thms tv_match_arm} THEN'
    SOLVED' (rule @{thms typeof_expr.simps}) THEN' variable end

fun cases eqs ctxt =
 let
  fun open_step ({context,params, ...}:Subgoal.focus) =
   let
     val x = snd (hd params)
     val (name,_) = dest_Type (Thm.typ_of_cterm x)
     val exhaust = #exhaust (the (Ctr_Sugar.ctr_sugar_of context name))
     val h = hd (Logic.strip_assums_hyp (hd (Thm.prems_of exhaust)))
     val (Var (id,_),_) = HOLogic.dest_eq (conclusion h)
     val rule = Drule.infer_instantiate context [(id,x)] exhaust
   in (resolve_tac context [rule] THEN_ALL_NEW
       (TRY o hyp_subst_tac context) THEN_ALL_NEW
        asm_full_simp_tac (put_simpset HOL_basic_ss context addsimps eqs)) 1 end
    handle Match => no_tac | Option => no_tac | Empty => no_tac | TYPE _ => no_tac
 in Subgoal.FOCUS_PARAMS open_step ctxt end

(* Only static lookups from the prepared body reach code evaluation.
   The resulting equations must be supplied explicitly to both the
   tactic and the certificate checker. Unsupported paths fail closed. *)
fun prepare binding prep ctxt =
 let
   val (call,data) = HOLogic.dest_eq (conclusion (Thm.prop_of prep))
   val ge = at 0 call
   fun inner t = if head t="TyRef" then inner (at 2 t) else t
   fun walk u =
     let val (f,args) = strip_comb u
     in (if head f = "EPath" andalso head (at 1 (at 0 u))="Some" then [at 0 (at 1 (at 0 u))] else []) @ maps walk args end
   val paths = distinct (op aconv) (walk data)
   fun both f p = Envir.beta_norm (f $ ge $ p)
   val table = map (both @{term "\<lambda>(ge::genv) p. map_of (ctor_table ge) p"}) paths
   fun scan u =
    let val (f,args)=strip_comb u
        fun lookup t a = let val p = at 0 a in
          if head p = "PCtor" then [@{term ctor_for} $ ge $ at 0 (at 1 (at 0 p)) $ inner t] else [] end
        val here = if head f="EMatch" then maps (lookup (at 0 (at 1 (at 0 u)))) (HOLogic.dest_list (at 1 u)) else []
    in here @ maps scan args end
   val terms = distinct (op aconv) (scan data)
   val _ = if null terms orelse null paths then
     error "Expected resolved constructor patterns and item paths" else ()
   fun values ts = HOLogic.dest_list (Code_Evaluation.dynamic_value_strict ctxt (HOLogic.mk_list (fastype_of (hd ts)) ts))
   val results = values terms
   val _ = if forall (fn v => head v = "Some") results then ()
           else error "Unresolved constructor in recursive match"
   fun cert (p,(lhs,rhs)) =
     if head rhs="Some" then
       [both @{term "\<lambda>(ge::genv) p. function_context ge p = None"} p,
        both @{term "\<lambda>(ge::genv) p. map_of (const_table ge) p = None"} p,
        both @{term "\<lambda>(ge::genv) p. prepare_call ge p [] = None"} p,
        HOLogic.mk_eq (lhs,rhs)]
     else [both @{term "\<lambda>(ge::genv) p. function_context ge p \<noteq> None"} p]
   val rest = maps cert (paths ~~ (table ~~ values table))
   val copies = map (fn t => @{term builtin_copy} $ ge $ t)
        (distinct (op aconv) (maps (fn res => at 1 (at 1 (at 0 res)) :: HOLogic.dest_list (at 0 (at 1 (at 0 res)))) results))
   val facts = rest @ map HOLogic.mk_eq ((terms ~~ results) @ (if null copies then [] else copies ~~ values copies))
   val goal = HOLogic.mk_Trueprop (foldr1 HOLogic.mk_conj facts)
   val th = Goal.prove ctxt [] [] goal (fn {context,...} =>
       CONVERSION (Code_Runtime.dynamic_holds_conv context) 1 THEN
       resolve_tac context [@{thm TrueI}] 1)
 in snd (Local_Theory.note ((binding,[]),[th]) ctxt) end

fun combine rules hs =
 maps (fn r => map_filter (fn h => try (fn () => r OF [h]) ()) hs) rules

fun operand links ctxt =
 let
  fun evaluate ({context,prems,...}:Subgoal.focus) =
   let
    val live = combine (Named_Theorems.get context \<^named_theorems>\<open>tv_entry_intact\<close>) prems
    val calc = (context delsimps @{thms builtin_copy.simps}) addsimps (links @ live @ filter (fn h => Thm.nprems_of h=0) prems @
        @{thms read_place_def nth_append bind_v_def emit_def pure_v_def shared_copy})
    val rule = resolve_tac context
    val solve = SOLVED' (simp_tac calc THEN_ALL_NEW rule @{thms refl})
    val copy = rule @{thms tv_var_copy} THEN' solve THEN' solve THEN' solve
    val clone = rule @{thms tv_clone_var_exact[unfolded SYM_CLONE_def zero_ast_index_def]} THEN' solve THEN' solve
   in (clone ORELSE' copy) 1 end
 in Subgoal.FOCUS evaluate ctxt end

fun clone_frame packed shapes ctxt =
 let
  fun start ({context,prems,...}:Subgoal.focus) =
   let
    val layouts = TV_Heap_Exit.layouts context
    val laws = shapes @ combine @{thms peano_layout.rep_exclusive} layouts
    val cycles = combine (combine (combine @{thms peano_layout.no_cycle} layouts) prems) prems
    val frames = combine (combine @{thms copy_in_frame} packed) prems @
                 combine (combine @{thms clone_in_frame} laws) prems
    val disj=map (Simplifier.simplify (put_simpset HOL_basic_ss context addsimps @{thms Un_empty_right Un_empty_left})) prems
    val apart = combine @{thms outside_update} (cycles @ prems @ combine @{thms separated_roots} disj)
    val cost = (context delsimps @{thms at_nat.simps}) addsimps apart
   in (resolve_tac context frames THEN' SOLVED' (asm_full_simp_tac cost)) 1 end
 in Subgoal.FOCUS start ctxt end

(* Select a free argument of the source application in the continuation.
   Resolution still checks the path, type arguments and actual state.
   The strict decrease and both preconditions are separate obligations. *)
fun recur f shapes legal ctxt =
 let
   fun run ({context,prems,concl,...}:Subgoal.focus) =
    let
     val rules = filter (fn p => Thm.nprems_of p = 3) prems
     val q = Thm.term_of concl
     fun find u acc = case u of a $ (b as Free _) => if a aconv f then insert (op aconv) b acc else acc | _ => acc
     fun walk u z = (case u of a $ b => walk a (walk b (find u z)) | Abs (_,_,b) => walk b z | _ => z)
     val args = walk q []
     fun step arg ih =
      let
       val less = conclusion (hd (Thm.prems_of ih))
       val arg_size = at 0 less
       val _ = if head less = "less" andalso head arg_size = "size" then () else raise Match
       val Var (id,_) = at 0 arg_size
       val s = Drule.infer_instantiate context [(id,Thm.cterm_of context arg)] ih
      in @{thm reaches_weaken} OF [s] end
     val steps = maps (fn a => map_filter (try (step a)) rules) args
     val layouts = TV_Heap_Exit.layouts context
     val slots = combine @{thms shape_stack_iff} shapes @ combine @{thms peano_layout.rep_stack_iff} layouts
     val defs = Named_Theorems.get context \<^named_theorems>\<open>tv_entry_input\<close>
     val facts = filter (fn t => Thm.nprems_of t = 0) prems
     val ss = (context delsimps @{thms at_nat.simps}) addsimps
       (slots @ facts @ defs @ legal @ combine @{thms known_cell} facts @ @{thms before_end})

     val rule = resolve_tac context
     val mems = filter (fn th => case try (HOLogic.dest_eq o conclusion o Thm.prop_of) th of SOME (lhs,_)=>member (op =) ["heap_cells","stack_slots"] (head lhs) | NONE=>false) facts
     val facts = facts @ map (Simplifier.simplify (context addsimps mems)) facts
     val exact = SOLVED' (simp_tac ss THEN_ALL_NEW (REPEAT_DETERM o rule @{thms exI}) THEN_ALL_NEW rule facts)
     val allowed = rule (combine @{thms allowed_single allowed_read} legal) THEN_ALL_NEW exact
     val scope = simp_tac ss THEN_ALL_NEW (REPEAT_DETERM o rule @{thms exI}) THEN_ALL_NEW
        (rule (Named_Theorems.get context \<^named_theorems>\<open>tv_entry_admit\<close>) THEN' simp_tac ss THEN' rule facts)
     val pre = SOLVED' (allowed ORELSE' exact ORELSE' scope)
    val valid = resolve_tac context steps THEN' SOLVED' (simp_tac context) THEN' pre THEN' pre
     (* Do not commit to a candidate before both pending preconditions
        have been checked. Keep an explicit residual if none fits. *)
     val partial = resolve_tac context steps THEN' SOLVED' (simp_tac context)
    in (valid ORELSE' partial) 1 end
 in Subgoal.FOCUS run ctxt end

fun frontier packed f ({patterns,links,shapes,legal,...}:TV_Unified.facts) ctxt =
 let
   val links = maps TV_Match_Dispatch.pieces links
   val defs = patterns
   val folds = map_filter (try Thm.symmetric) defs
   val ss = put_simpset HOL_basic_ss ctxt addsimps (defs @
        @{thms unique_ctor_def unique_cons_def unique_fields.simps unique_box_def})
   val rule = resolve_tac ctxt
   val link = SOLVED' (rule links)
   val wrap = rule @{thms ctor_path_call} THEN' link THEN' link THEN' link THEN' link
   val fields = rule @{thms ctor_path_args} THEN' link THEN' link THEN' link THEN' link THEN' rule @{thms tv_list_cons}
   fun children i st = (FIRST' [wrap, fields, rule @{thms tv_box_new}] i) st
   fun post ({context,...}:Subgoal.focus) =
     ((REPEAT_DETERM1 o resolve_tac context @{thms allI}) THEN'
       resolve_tac context @{thms impI} THEN' cases (Named_Theorems.get context \<^named_theorems>\<open>tv_exit_defs\<close>) context
       THEN_ALL_NEW asm_full_simp_tac context) 1
   val end_branch = TV_Construct_Exit.finish links ctxt THEN_ALL_NEW (TRY o Subgoal.FOCUS post ctxt)
   val apply_ih = if Config.get ctxt reuse then recur f shapes legal ctxt else K no_tac
   val actual = if Config.get ctxt transfer then
        operand links ctxt THEN' (TRY o clone_frame packed shapes ctxt) else K no_tac
   val invoke = rule @{thms item_operands instance_operands} THEN' link THEN'
        rule @{thms singleton_operand} THEN' (TRY o (actual THEN' (TRY o apply_ih)))
   (* Splitting an unrelated conditional in the postcondition can hide
      the next expression under a conjunction before its operand runs. *)
   val advance = (TRY o TV_Recursive_Operands.advance links (ctxt |> Splitter.del_split @{thm if_split})) THEN'
     (REPEAT_DETERM o children) THEN' (TRY o invoke)
 in full_simp_tac ss THEN'
   full_simp_tac (put_simpset HOL_basic_ss ctxt addsimps folds) THEN'
   (REPEAT_DETERM o eresolve_tac ctxt @{thms exE conjE}) THEN'
   (REPEAT_DETERM o hyp_subst_tac ctxt) THEN'
   TV_Match_Dispatch.normalize ctxt THEN'
   (TRY o (TV_Match_Dispatch.dispatch links ctxt THEN' (TRY o (TV_Match_Dispatch.commit links ctxt THEN' (end_branch ORELSE' advance)))))
 end

fun tactic_with packed (data:TV_Unified.facts) ctxt = SUBGOAL (fn (g,i) =>
 let
  val {prep,equations,shapes,...}=data
  val c = conclusion g
  val _ = if member (op =) ["instance_refinement","fn_refinement"] (head c) then () else raise Match
  val typed = head c = "instance_refinement"
  val f = at (if typed then 3 else 2) c
  fun recursive th =
    let val (_,rhs) = HOLogic.dest_eq (conclusion (Thm.prop_of th))
    in Term.exists_subterm (fn Const(n,_) => n=fst (dest_Const f) | _ => false) rhs end
  val recurse = is_Const f andalso exists recursive equations
  val inputs = Named_Theorems.get ctxt \<^named_theorems>\<open>tv_entry_input\<close>
  val known = Named_Theorems.get ctxt \<^named_theorems>\<open>tv_entry_intact\<close>
  val ordinary = if typed then K no_tac else resolve_tac ctxt [@{thm size_induct_entry} OF [prep]] THEN'
      FIRST' (map (fn th => TV_Resource_Entry.bind (th,known) ctxt) inputs)
  val begin_step = if typed then TV_Domain_Entry.enter_with @{thm typed_size_entry} typed prep shapes ctxt else ordinary
 in if recurse then (begin_step THEN' match ctxt THEN' cases equations ctxt THEN_ALL_NEW frontier packed f data ctxt) i else no_tac end
 handle Match => no_tac | TERM _ => no_tac | Subscript => no_tac)

fun tactic data ctxt = tactic_with [] data ctxt
end
\<close>

text \<open>Supply the preparation theorem, then the source equations,
  representation equations, static links, scope laws and exclusive
  shapes. The method is opt-in and retains any unsolved continuation.\<close>
method_setup tv_recursive_entry = \<open>
 let val group = Scan.lift (Args.$$$ ":") |-- Attrib.thms
 in Attrib.thm -- group -- group -- group -- group -- group >>
   (fn (((((prep,equations),patterns),links),legal),shapes) => fn ctxt =>
     SIMPLE_METHOD' (TV_Recursive_Entry.tactic
       {prep=prep,equations=equations,patterns=patterns,links=links,legal=legal,shapes=shapes,
        items=[],api=[],laws=[],exact=[],specs=[],locale=""} ctxt))
 end\<close>
end
