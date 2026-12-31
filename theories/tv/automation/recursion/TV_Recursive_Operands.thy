theory TV_Recursive_Operands
  imports TV_Construct_Exit
begin

text \<open>Induct over the source argument. Each smaller call must establish
  the original call scope and representation in its own memory. The public
  postcondition remains in the induction hypothesis.\<close>

lemma size_induct_entry:
 fixes f :: "'a::size \<Rightarrow> 'b"
 assumes prep: "prepare_call ge p [] = Some (env,m,theta,ps,b)"
   and step: "\<And>x vs. (\<And>y ys s. size y < size x \<Longrightarrow> C ys s \<Longrightarrow> I y ys s \<Longrightarrow>
                     tv_call_at ge p ys s (\<lambda>v t. Out (f y) ys s v t \<and> E y ys s v t)) \<Longrightarrow>
         rel_hoare (\<lambda>s. C vs s \<and> I x vs s) (f x)
           (\<lambda>k. finish_call (run_body k (eval_fuel k) env m theta ps b vs))
           (\<lambda>s y v t. Out y vs s v t \<and> E x vs s v t)"
 shows "fn_refinement ge p f (interface C I Out E)"
proof -
 have run: "C vs s \<Longrightarrow> I x vs s \<Longrightarrow>
   tv_call_at ge p vs s (\<lambda>v t. Out (f x) vs s v t \<and> E x vs s v t)" for x vs s
 proof (induction x arbitrary: vs s rule: measure_induct_rule[where f=size])
   case (less x)
   note body = step[of x vs, OF less.IH]
   show ?case unfolding reaches_def resource_prepared_exec[OF prep]
     using body less.prems unfolding rel_hoare_def by blast
 qed
 show ?thesis using run unfolding fn_refinement_def fn_pre_def fn_post_def reaches_def interface_def
   by (simp only: fn_spec.select_convs simp_thms) blast
qed

lemma project_more:
 assumes "Option.bind (root_value s i) (project_value ps) = Some value"
 shows "Option.bind (root_value s i) (project_value (ps @ qs)) = project_value qs value"
proof -
 have comp: "project_value (ps @ qs) y = Option.bind (project_value ps y) (project_value qs)" for y
   by (induction ps arbitrary: y) (simp, case_tac "field_value y a", simp_all)
 show ?thesis using assms by (cases "root_value s i") (auto simp: comp)
qed

lemma move_deref_let:
 assumes lookup: "map_of (variables fr) arg = Some p"
   and read: "run (read_place p) s = (ResVal (VBox h),s)"
   and ty: "moves_by_type ge t"
   and cell: "at_nat (heap_cells s) h = Some (BoxValue x)"
   and live: "intact x"
   and suffix: "Q (enter_scope fr [(uid,Place (StackSlot (length (stack_slots s))) [])])
     (s\<lparr>heap_cells := (heap_cells s)[h:=BoxMoved], stack_slots := stack_slots s @ [StackValue x]\<rparr>)"
 shows "tv_stmt_at ge fr (SLet (PVar mode (Local name uid)) ann
   (Some (Expr (EUnOp OpDeref (Expr (EVar (Local n arg)) a)) (Some t)))) s Q"
 apply (rule tv_stmt_let_var, rule typeof_expr.simps)
 apply (rule tv_place_deref, rule tv_place_var[OF lookup])
 apply (rule exI[of _ "VBox h"], rule exI[of _ "heap_root h"], rule conjI[OF read], rule conjI, simp)
 apply (simp only: transfer_move[OF ty])
 apply (rule reaches_const, rule move_heap_root[OF cell live])
 using suffix by (simp add: reaches_constant_iff alloc_slot_def end_let_def let_temps_def cleanup_scope_def)
lemma reference_not_owner: "backs_borrow n t roots (VRef m p) = False" by (cases n) simp_all
lemma shared_copy: "builtin_copy ge (TyRef l Shared t)" by simp

lemma other_cell:
 "insert (heap_root i) F \<inter> insert (heap_root j) G = {} \<Longrightarrow>
   at_nat (xs[i := v]) j = at_nat xs j"
 by (auto simp: nth_list_update)

text \<open>Use the induction hypothesis through one of two interfaces.
  In the owned case a clone is consumed. The shared case requires an
  actual readable place. Only the effects common to both interfaces
  are forwarded to the next operand.\<close>

lemma recur_clone:
  fixes R :: "'a::size \<Rightarrow> shape"
  assumes ih: "\<And>y vs s. size y < size x \<Longrightarrow>
     (\<exists>v F. vs=[v] \<and> L s v F) \<Longrightarrow> (\<exists>v F. vs=[v] \<and> R y s F v) \<Longrightarrow>
     tv_call_at ge p vs s (\<lambda>w t. (\<exists>H. M y t H w \<and> H \<subseteq> fresh_heap s) \<and>
       (\<forall>v F. vs=[v] \<longrightarrow> R y s F v \<longrightarrow> box_effect s F t))"
   and legal: "\<And>y s F a. R y s F a \<Longrightarrow> L s a F"
   and law: "exclusive_shape (R y)"
   and a: "R y s F v" and small: "size y < size x"
   and post: "\<And>w u. fresh_result (M y) s u w \<Longrightarrow> box_effect s {} u \<Longrightarrow> Q w u"
  shows "reaches (\<lambda>k. clone_val k v) s (\<lambda>z t. tv_call_at ge p [z] t Q)"
proof -
 obtain t G z where c: "exec (\<lambda>k. clone_val k v) s z t" "R y t G z"
    "G \<subseteq> fresh_heap s" "appended s t" using box_facts(4)[OF law a] by blast
 have sc: "\<exists>v F. [z]=[v] \<and> L t v F" using legal[OF c(2)] by blast
 have r: "\<exists>v F. [z]=[v] \<and> R y t F v" using c(2) by blast
 show ?thesis
  apply (rule reaches_from_exec[OF c(1)])
  apply (rule reaches_weaken[OF ih[OF small sc r]])
  subgoal for w u
  proof -
   assume a: "(\<exists>H. M y u H w \<and> H \<subseteq> fresh_heap t) \<and>
       (\<forall>v F. [z]=[v] \<longrightarrow> R y t F v \<longrightarrow> box_effect t F u)"
   have eff: "box_effect t G u" using a c(2) by blast
   have out: "fresh_result (M y) t u w" using a unfolding fresh_result_def by blast
   show "Q w u" by (rule post, rule box_result_clone(2)[OF c(4,3) eff out],
     rule box_result_clone(1)[OF c(4,3) eff out])
  qed
  done
qed

lemma recur_shared:
  fixes R :: "'a::size \<Rightarrow> shape"
  assumes ih: "\<And>y vs s. size y < size x \<Longrightarrow>
    (\<exists>r ps v F. vs=[VRef Shared (Place r ps)] \<and> Option.bind (root_value s r) (project_value ps)=Some v \<and> L s v F) \<Longrightarrow>
    (\<exists>r ps v F. vs=[VRef Shared (Place r ps)] \<and> Option.bind (root_value s r) (project_value ps)=Some v \<and> R y s F v) \<Longrightarrow>
    tv_call_at ge p vs s (\<lambda>w t. (\<exists>H. M y t H w \<and> H \<subseteq> fresh_heap s) \<and>
     ((\<exists>m. stack_slots t = stack_slots s @ replicate m StackDead) \<and>
      (\<exists>cs. heap_cells t = heap_cells s @ cs) \<and>
      (\<exists>r ps v F. vs=[VRef Shared (Place r ps)] \<and> Option.bind (root_value t r) (project_value ps)=Some v \<and> R y t F v)))"
   and legal: "\<And>y s F a. R y s F a \<Longrightarrow> L s a F"
   and read: "Option.bind (root_value s i) (project_value ps)=Some v" and a: "R y s F v"
   and small: "size y < size x"
   and post: "\<And>w u. fresh_result (M y) s u w \<Longrightarrow> box_effect s {} u \<Longrightarrow> Q w u"
  shows "tv_call_at ge p [VRef Shared (Place i ps)] s Q"
proof -
 let ?vs = "[VRef Shared (Place i ps)]"
 have sc: "\<exists>r ps v F. ?vs=[VRef Shared (Place r ps)] \<and> Option.bind (root_value s r) (project_value ps)=Some v \<and> L s v F"
   by (intro exI conjI, rule refl, rule read, rule legal[OF a])
 have r: "\<exists>r ps v F. ?vs=[VRef Shared (Place r ps)] \<and> Option.bind (root_value s r) (project_value ps)=Some v \<and> R y s F v"
   by (intro exI conjI, rule refl, rule read, rule a)
 show ?thesis
  apply (rule reaches_weaken[OF ih[OF small sc r]])
  apply (elim conjE exE)
  apply (rule post)
   apply (unfold fresh_result_def, blast)
  by (auto simp: box_effect_def nth_append)
qed

lemma item_operands:
  assumes item: "function_context ge p \<noteq> None"
    and args: "tv_args_at ge fr es s (\<lambda>vs t. tv_call_at ge p vs t Q)"
  shows "tv_expr_at ge fr (Expr (ECall (Expr (EPath (PathRef raw (Some p)) []) (Some ft)) [] es) (Some ty)) s Q"
  apply (rule resource_call, simp add: item)
  apply (rule borrow_item_path, simp add: item)
  by (simp only: rval.case eval_call_def[symmetric] args)

lemma singleton_operand:
  "tv_expr_at ge fr e s (\<lambda>v t. Q [v] t) \<Longrightarrow> tv_args_at ge fr [e] s Q"
  by (rule tv_list_cons, simp)

lemma outside_update:
 "heap_root j \<notin> F \<Longrightarrow> heap_root i \<in> F \<Longrightarrow> at_nat (xs[j:=v]) i = at_nat xs i"
 by (metis nth_list_update_neq at_nat.simps length_list_update)
text \<open>A call with no consumed old footprint preserves both prefixes.
  This lets the next operand use the registered shape and the original
  stack locations without assuming any number of temporary slots.\<close>

lemma keep_suffix:
 assumes "box_effect s {} t"
 obtains k cs where "stack_slots t=stack_slots s @ replicate k StackDead"
   "heap_cells t=heap_cells s @ cs"
proof -
 obtain k where st: "stack_slots t=stack_slots s @ replicate k StackDead"
  and le: "length (heap_cells s) \<le> length (heap_cells t)"
  and prefix: "\<And>j. j < length (heap_cells s) \<Longrightarrow> at_nat (heap_cells t) j=at_nat (heap_cells s) j"
   using assms unfolding box_effect_def by auto
 have eq: "take (length (heap_cells s)) (heap_cells t) = heap_cells s"
   apply (rule nth_equalityI)
    apply (simp add: le)
   subgoal for j using prefix[of j] le by auto
   done
 show thesis apply (rule that[OF st,where cs="drop (length (heap_cells s)) (heap_cells t)"])
   using append_take_drop_id[of "length (heap_cells s)" "heap_cells t"] eq by simp
qed
lemma in_range:
 "exclusive_shape P \<Longrightarrow> P s F v \<Longrightarrow> heap_root i \<in> F \<Longrightarrow> i < length (heap_cells s)"
 by (drule (1) box_facts(2), auto simp: roots_in_def dest: subsetD)
lemma known_cell:
 "at_nat xs i = Some v \<Longrightarrow> i < length xs" by (auto split: if_splits)

lemma prefix_keep:
 "stack_slots t=stack_slots s @ replicate k StackDead \<Longrightarrow>
  heap_cells t=heap_cells s @ cs \<Longrightarrow> box_effect s {} t"
 by (auto simp: box_effect_def nth_append)

text \<open>Before calling a binary function, re-establish both arguments
  in the actual call memory. The first result may be passed by value or
  borrowed through a temporary. The second must occupy a fresh region.\<close>

lemma operand_resources:
 assumes first: "fresh_result P s t a" and second: "fresh_result Q u z b"
   and effect: "box_effect u {} z" and extension: "heap_cells t = heap_cells s @ cs"
   and same: "heap_cells u = heap_cells t" and law: "exclusive_shape P"
 obtains F G where "P z F a" "Q z G b" "F \<inter> G = {}"
   "F \<subseteq> fresh_heap s" "G \<subseteq> fresh_heap u" "F \<union> G \<subseteq> fresh_heap s"
proof -
 obtain F G where l: "P t F a" and r: "Q z G b" and f: "F \<subseteq> fresh_heap s" and g: "G \<subseteq> fresh_heap u"
  using first second unfolding fresh_result_def by blast
 have before: "P u F a" by (rule box_facts(3)[OF law l], simp add: same)
 have after: "P z F a" by (rule box_effect_keep[OF law before effect], simp)
 have sep: "F \<inter> G = {}" by (rule roots_apart[OF box_facts(2)[OF law before] g])
 show thesis by (rule that[OF after r sep f g]) (use f g in \<open>auto simp: fresh_heap_def same extension\<close>)
qed

lemma operand_temporary:
 assumes "box_effect (t\<lparr>stack_slots:=stack_slots t @ [StackValue x]\<rparr>) {} z"
 shows "Option.bind (root_value z (StackSlot (length (stack_slots t)))) (project_value []) = Some x"
 using assms unfolding box_effect_def by (auto simp: nth_append)


lemma operand_values:
 assumes first: "fresh_result P s t a" and second: "fresh_result Q t z b"
    and eff: "box_effect t {} z" and ext: "heap_cells t = heap_cells s @ cs"
    and law: "exclusive_shape P"
    and cont: "\<And>F G. P z F a \<Longrightarrow> Q z G b \<Longrightarrow> F \<inter> G = {} \<Longrightarrow>
       F \<subseteq> fresh_heap s \<Longrightarrow> G \<subseteq> fresh_heap t \<Longrightarrow> F \<union> G \<subseteq> fresh_heap s \<Longrightarrow>
       tv_call_at ge p [a,b] z R"
 shows "tv_call_at ge p [a,b] z R"
 by (rule operand_resources[OF first second eff ext refl law], rule cont, assumption+)

lemma operand_borrow:
 assumes first: "fresh_result P s t a"
    and second: "fresh_result Q (t\<lparr>stack_slots:=stack_slots t @ [StackValue a]\<rparr>) z b"
    and eff: "box_effect (t\<lparr>stack_slots:=stack_slots t @ [StackValue a]\<rparr>) {} z"
    and ext: "heap_cells t = heap_cells s @ cs"
    and law: "exclusive_shape P"
    and cont: "\<And>F G. P z F a \<Longrightarrow> Q z G b \<Longrightarrow> F \<inter> G = {} \<Longrightarrow>
       F \<subseteq> fresh_heap s \<Longrightarrow> G \<subseteq> fresh_heap t \<Longrightarrow> F \<union> G \<subseteq> fresh_heap s \<Longrightarrow>
       Option.bind (root_value z (StackSlot (length (stack_slots t)))) (project_value []) = Some a \<Longrightarrow>
       tv_call_at ge p [VRef Shared (Place (StackSlot (length (stack_slots t))) []),b] z R"
 shows "tv_call_at ge p [VRef Shared (Place (StackSlot (length (stack_slots t))) []),b] z R"
 apply (rule operand_resources[OF first second eff ext _ law], simp)
 apply (rule cont, assumption, assumption, assumption, assumption)
   apply (simp add: fresh_heap_def)
  apply assumption
 by (rule operand_temporary[OF eff])

ML \<open>
structure TV_Recursive_Operands =
struct
fun advance pats ctxt =
 let
  val links = maps TV_Match_Dispatch.pieces pats
  val simple = put_simpset HOL_basic_ss ctxt addsimps
    @{thms eval_block_def enter_block.simps stmt.case append.simps list.map concat.simps Let_def if_True simp_thms}
  fun run ({context,prems,...}:Subgoal.focus) =
   let
    fun derive rule xs = map_filter (fn x => try (fn () => rule OF [x]) ()) xs
    val live = maps (fn r => derive r prems)
       (Named_Theorems.get context \<^named_theorems>\<open>tv_entry_intact\<close>)
    val reads = derive @{thm project_more} (derive @{thm dispatch_read_append} prems)
    val separate = map (Simplifier.simplify (put_simpset HOL_basic_ss context addsimps @{thms Un_empty_right Un_empty_left})) (maps TV_Match_Dispatch.pieces (filter (fn th => Thm.nprems_of th = 0) prems))
    val apart = derive @{thm other_cell} separate @ derive @{thm other_cell} (derive @{thm exit_disjoint_sym} separate)
    val ss = (context delsimps @{thms builtin_copy.simps}) addsimps (apart @ reads @ links @ live @
      filter (fn th => Thm.nprems_of th = 0) prems @
      @{thms parameter_memory_def nth_append bind_v_def emit_def pure_v_def read_place_def
       move_place_def alloc_slot_def read_or_move_def list_update_append positional_def checked_index_def
       at_index_def index_value_def dispatch_idx Let_def end_let_def cleanup_scope_def let_temps_def
       cleanup_slot_def retire_slot_def reference_not_owner shared_copy})
    val rule = resolve_tac context
    val solve = SOLVED' (simp_tac ss THEN_ALL_NEW rule @{thms refl})
    val move = rule @{thms move_deref_let} THEN' solve THEN' solve THEN' solve THEN'
       SOLVED' (simp_tac (ss delsimps @{thms at_nat.simps}) THEN_ALL_NEW (rule @{thms refl})) THEN' solve
    val borrow = rule @{thms tv_stmt_let_var} THEN' rule @{thms typeof_expr.simps} THEN'
      rule @{thms tv_place_rvalue} THEN' solve THEN' rule @{thms expr_stepI} THEN'
      simp_tac (context addsimps @{thms eval_expr_step_def Let_def tv_selectors}) THEN'
      rule @{thms reaches_bind} THEN' rule @{thms tv_place_deref} THEN'
      rule @{thms tv_place_deref} THEN' rule @{thms tv_place_var} THEN' solve THEN'
      simp_tac ss THEN' simp_tac (ss addsimps @{thms reaches_constant_iff})
    val take = rule @{thms tv_block_cons} THEN' (move ORELSE' borrow)
   in (REPEAT_DETERM (take 1) THEN TRY (rule @{thms tv_block_nil(1)} 1 THEN simp_tac context 1)) end
 in resolve_tac ctxt @{thms tv_block} THEN' simp_tac simple THEN' Subgoal.FOCUS run ctxt end

fun enter_operand direct initial items defs legal laws ctxt =
 let
  fun enter ({context, prems,...}:Subgoal.focus) =
   let
    (* Match the quantified induction premise as a whole. Partial
       resolution here could introduce fresh side conditions. *)
    fun discharge a th = Thm.implies_elim
      (Thm.instantiate_beta (Thm.match (Thm.cprem_of th 1,Thm.cprop_of a)) th) a
    fun adapt h =
      let
       val hyp = Thm.forall_intr_vars (Local_Defs.unfold context defs h)
       fun inst r = r |> discharge hyp |> discharge (Thm.forall_intr_vars legal)
      in map_filter (try inst) @{thms recur_clone recur_shared} end
    val rules = maps adapt (filter (fn h => Thm.nprems_of h > 0) prems)
    val ps = filter (fn th => Thm.nprems_of th=0 andalso can HOLogic.dest_Trueprop (Thm.concl_of th)) prems
    (* Only representations registered for this shape can supply its
       live values and heap bounds. Do not unify arbitrary state updates. *)
    val reps =
      (case try HOLogic.dest_Trueprop (Thm.concl_of laws) of
        SOME (Const (@{const_name box_laws},_) $ shape $ _ $ _ $ _) =>
          filter (fn h => Term.head_of (HOLogic.dest_Trueprop (Thm.concl_of h)) aconv Term.head_of shape) ps
      | _ => [])
    val live = map_filter (fn h => try (fn a => @{thm box_facts(1)} OF [laws,a]) h) reps
    val ranges = map_filter (fn h => try (fn a => @{thm in_range} OF [laws,a]) h) reps
    val bounds = map_filter (fn h => try (fn a => @{thm known_cell} OF [a]) h) ps
    val ss = context addsimps (bounds @ live @ ps @ @{thms cells_prefix} @ @{thms read_place_def bind_v_def pure_v_def emit_def nth_append
       parameter_memory_def list_update_append Let_def})
    val rule = resolve_tac context
    val solve = SOLVED' (simp_tac ss THEN_ALL_NEW rule @{thms refl})
    val item = rule @{thms item_operands} THEN' rule items
    val borrow = rule @{thms expr_stepI} THEN'
      simp_tac ((context delsimps @{thms list_v.simps}) addsimps @{thms eval_expr_step_def Let_def tv_selectors}) THEN'
      rule @{thms reaches_bind} THEN' rule @{thms tv_place_rvalue} THEN' solve
    val copy = rule @{thms tv_var_copy} THEN' solve THEN' solve THEN' solve
    val clone = rule @{thms tv_clone_var_exact[unfolded SYM_CLONE_def zero_ast_index_def]} THEN' solve THEN' solve
    val inner = rule @{thms singleton_operand} THEN' (clone ORELSE' copy)
    val argument = if direct then inner else
       rule @{thms tv_list_cons} THEN' (TRY o borrow) THEN' item THEN' inner
    val read = SOLVED' (simp_tac (ss delsimps @{thms at_nat.simps}) THEN_ALL_NEW rule @{thms refl})
    val frame = rule [@{thm box_facts(3)} OF [laws]] THEN' rule reps
    val bits = maps (TV_Match_Dispatch.pieces o Simplifier.simplify context) ps
    val separate = map_filter (fn h => try (fn a => @{thm outside_update} OF [a]) h) bits
    val cost = (context delsimps @{thms at_nat.simps}) addsimps (separate @ ranges @ ps @ @{thms cells_prefix})
    val hold = SOLVED' (asm_full_simp_tac cost)
   in ((if initial then item else K all_tac) THEN' argument THEN'
       rule rules THEN' (rule [laws] ORELSE' read) THEN' frame THEN' hold THEN' solve) 1 end
 in Subgoal.FOCUS enter ctxt end

fun unary items defs legal laws ctxt =
  enter_operand true true items defs legal laws ctxt

fun calls items defs legal laws ctxt =
 let
  val temporary = resolve_tac ctxt @{thms reaches_const} THEN'
    SOLVED' (simp_tac (ctxt addsimps @{thms alloc_slot_def}) THEN_ALL_NEW resolve_tac ctxt @{thms refl}) THEN'
    simp_tac (put_simpset HOL_basic_ss ctxt addsimps @{thms reaches_pure})
  val one = enter_operand false true items defs legal laws ctxt
  val keep = if Config.get ctxt TV_Heap_Exit.carry then eresolve_tac ctxt @{thms keep_suffix} else K all_tac
  val more = keep THEN' (TRY o temporary) THEN' enter_operand false false items defs legal laws ctxt
  val done = (TRY o temporary) THEN' resolve_tac ctxt @{thms tv_list_nil}
 in one THEN' (REPEAT_DETERM o more) THEN' (TRY o done) end

fun induct prep patterns links ctxt =
 let
  val inputs = Named_Theorems.get ctxt \<^named_theorems>\<open>tv_entry_input\<close>
  val facts = Named_Theorems.get ctxt \<^named_theorems>\<open>tv_entry_intact\<close>
  val local_var = resolve_tac ctxt @{thms tv_place_var} THEN'
     SOLVED' (simp_tac ctxt THEN_ALL_NEW resolve_tac ctxt @{thms refl})
 in
  resolve_tac ctxt [@{thm size_induct_entry} OF [prep]] THEN'
  FIRST' (map (fn th => TV_Resource_Entry.bind (th,facts) ctxt) inputs) THEN'
  TV_Resource_Entry.block ctxt THEN'
  resolve_tac ctxt @{thms tv_match_arm} THEN' SOLVED' (resolve_tac ctxt @{thms typeof_expr.simps}) THEN' local_var THEN'
  (TV_Match_Dispatch.cases patterns ctxt THEN_ALL_NEW (TRY o SOLVED' (TV_Construct_Exit.finish links ctxt)))
 end

fun pair law ctxt =
 let
  fun with_facts ({context,prems,...}: Subgoal.focus) =
   let
    val ground = filter (fn th => Thm.nprems_of th=0 andalso can HOLogic.dest_Trueprop (Thm.concl_of th)) prems
    fun by_head h = filter (fn th => TV_Forward.head (TV_Forward.conclusion (Thm.prop_of th)) = h) ground
    val results = by_head "fresh_result"
    val effects = by_head "box_effect"
    val facts = by_head "eq"
    val rule = resolve_tac context
    fun ready th = rule [th] THEN' rule results THEN' rule results THEN'
      rule effects THEN' rule facts THEN' rule [law]
   in FIRST' (map ready @{thms operand_borrow operand_values}) 1 end
 in Subgoal.FOCUS with_facts ctxt end

fun pair_results ctxt =
 (case TV_Heap_Exit.layouts ctxt of
   [layout] => pair (@{thm peano_layout.rep_exclusive} OF [layout]) ctxt
 | _ => K no_tac)

fun prove (prep,patterns,links,items,defs,legal,laws) ctxt =
  induct prep patterns links ctxt THEN_ALL_NEW
   (TRY o (advance patterns ctxt THEN' (TRY o calls items defs legal laws ctxt) THEN'
      (TRY o pair_results ctxt)))
end
\<close>

method_setup tv_recursive_operands = \<open>
 let val group = Scan.lift (Args.$$$ ":") |-- Attrib.thms
 in Attrib.thm -- Attrib.thm -- Attrib.thm -- group -- group -- group -- group >>
   (fn ((((((prep,legal),laws),patterns),links),items),defs) => fn ctxt =>
     SIMPLE_METHOD' (TV_Recursive_Operands.prove (prep,patterns,links,items,defs,legal,laws) ctxt))
 end\<close>
end
