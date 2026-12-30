theory TV_Borrow_Wrapper
imports TV_Box_Result TV_Resource_Entry
begin

section \<open>A moved argument passed by shared reference to one helper\<close>

abbreviation bw_argument where
 "bw_argument s x \<equiv> s\<lparr>stack_slots := stack_slots s @ [StackMoved,StackValue x]\<rparr>"
abbreviation bw_root where
 "bw_root s \<equiv> StackSlot (Suc (length (stack_slots s)))"
abbreviation bw_ref where
 "bw_ref r \<equiv> VRef Shared (Place r [])"
abbreviation bw_cleanup where
 "bw_cleanup s u \<equiv> cleanup_from (length (stack_slots s))
   (cleanup_from (length (stack_slots s) + 2) u)"
abbreviation bw_finish where
 "bw_finish t n \<equiv> t\<lparr>stack_slots := stack_slots t @ replicate n StackDead\<rparr>"
abbreviation bw_callee where
 "bw_callee raw p ft \<equiv> Expr (EPath (PathRef raw (Some p)) []) (Some ft)"
abbreviation bw_body where
 "bw_body raw p n uid t rt \<equiv> Body [] (Some (Expr (ECall
   (bw_callee raw p (TyDynFn [TyRef None Shared t] rt)) []
   [Expr (EBorrow Shared (Expr (EVar (Local n uid)) (Some t))) (Some (TyRef None Shared t))])
   (Some rt)))"

lemma bw_path:
  assumes lookup: "function_context g p \<noteq> None"
    and args: "tv_args_at g fr es s (\<lambda>vs t. tv_call_at g p vs t Q)"
  shows "tv_expr_at g fr (Expr (ECall (bw_callee raw p ft) [] es) (Some ty)) s Q"
proof -
  obtain env m d where k: "function_context g p = Some (env,m,d)" using lookup by auto
  have funval: "tv_expr_at g fr (bw_callee raw p ft) s (\<lambda>v t. v = VFunction p \<and> t = s)"
    by (rule expr_stepI) (simp add: eval_expr_step_def eval_path_def Let_def k)
  show ?thesis
    apply (rule resource_call)
     apply (simp add: lookup)
    apply (rule reaches_weaken[OF funval], elim conjE)
    using args by (simp add: eval_call_def)
qed

lemma bw_exec:
  assumes prep: "prepare_call g entry [] =
    Some (g,m,[],[(PVar Shared (Local n uid),t)],bw_body raw p n uid t rt)"
    and lookup: "function_context g p \<noteq> None"
    and moved: "\<not> copies_value g t x"
    and ok: "intact x"
    and sub: "exec (\<lambda>k. eval_call k g p [bw_ref (bw_root s)]) (bw_argument s x) w u"
  shows "exec (\<lambda>k. eval_call k g entry [x]) s w (bw_cleanup s u)"
proof -
  have arg: "parameter_memory g t x s = bw_argument s x"
    by (simp only: parameter_memory_def moved if_False)
  have a: "tv_call_at g entry [x] s (\<lambda>v z. v=w \<and> z=bw_cleanup s u)"
    apply (rule tv_prepared_one[OF prep ok])
    unfolding eval_block_def arg
    apply (rule tv_block_nil)
    apply (simp only: enter_block.simps list.map concat.simps Let_def if_True simp_thms)
    apply (rule bw_path[OF lookup])
    apply (rule tv_list_cons, rule tv_borrow_var[where p="Place (bw_root s) []"])
     apply (simp add: parameter_frame_def)
    apply (rule tv_list_nil, rule reaches_from_exec[OF sub])
    by (simp add: numeral_eq_Suc)
  show ?thesis using a unfolding reaches_def by blast
qed

lemma bw_dead: "(drop_slot StackDead ^^ n) a = a" by (induction n) simp_all

lemma bw_enter:
  assumes law: "exclusive_shape P" and r: "P s F x"
  shows "P (bw_argument s x) F x" "root_value (bw_argument s x) (bw_root s) = Some x"
  by (rule box_facts(3)[OF law r], simp) (simp add: nth_append)

lemma bw_release:
  assumes law: "exclusive_shape P" and r: "P s F x"
    and eff: "box_effect (bw_argument s x) {} u"
  shows "box_effect s F (bw_cleanup s u)" "cleared u F (bw_cleanup s u)"
proof -
  have live: "P u F x"
    by (rule box_effect_keep[OF law bw_enter(1)[OF law r] eff]) simp
  obtain n where st: "stack_slots u = stack_slots (bw_argument s x) @ replicate n StackDead"
    using eff unfolding box_effect_def by blast
  have stack: "stack_slots (bw_cleanup s u) = stack_slots s @ replicate (Suc (Suc n)) StackDead"
    and heap: "heap_cells (bw_cleanup s u) = heap_cells (drop_value x u)"
    by (simp_all add: cleanup_from_def retire_from_def st numeral_eq_Suc bw_dead)
  have cl: "cleared u F (bw_cleanup s u)"
    using box_drop[OF law live] by (simp only: cleared_def heap, blast)
  have keep: "length (heap_cells s) \<le> length (heap_cells u)"
    "\<And>i. i < length (heap_cells s) \<Longrightarrow> at_nat (heap_cells u) i = at_nat (heap_cells s) i"
    using eff by (auto simp: box_effect_def simp del: at_nat.simps)
  show "box_effect s F (bw_cleanup s u)" unfolding box_effect_def
    apply (intro conjI)
      apply (rule exI, rule stack)
     apply (subst heap, simp add: keep)
    by (intro allI impI) (simp only: cl[unfolded cleared_def,rule_format] keep)
  show "cleared u F (bw_cleanup s u)" by (rule cl)
qed

lemma bw_result:
  assumes law: "exclusive_shape P" and r: "P s F x"
    and out: "exclusive_shape R" and f: "fresh_result R (bw_argument s x) u w"
    and eff: "box_effect (bw_argument s x) {} u"
  shows "fresh_result R s (bw_cleanup s u) w \<and> box_effect s F (bw_cleanup s u)"
proof -
  obtain H where rep: "R u H w" and fresh: "H \<subseteq> fresh_heap s"
    using f unfolding fresh_result_def fresh_heap_def by auto
  have apart: "F \<inter> H = {}" by (rule roots_apart[OF box_facts(2)[OF law r] fresh])
  have kept: "R (bw_cleanup s u) H w"
    by (rule box_facts(3)[OF out rep])
      (use apart bw_release(2)[OF law r eff] in \<open>unfold cleared_def, fastforce\<close>)
  show ?thesis by (unfold fresh_result_def, intro conjI, rule exI, rule conjI[OF kept fresh],
      rule bw_release(1)[OF law r eff])
qed

text \<open>The child contract is instantiated only at the active argument.
  A fixed result requires no heap representation at exit.\<close>
lemma bw_fixed:
  assumes prep: "prepare_call g entry [] =
    Some (g,m,[],[(PVar Shared (Local n uid),t)],bw_body raw p n uid t rt)"
    and lookup: "function_context g p \<noteq> None"
    and law: "exclusive_shape P" and r: "P s F x"
    and moved: "\<not> copies_value g t x"
    and sub: "\<And>a i. P a F x \<Longrightarrow> root_value a i = Some x \<Longrightarrow>
      \<exists>d. exec (\<lambda>k. eval_call k g p [bw_ref i]) a w (bw_finish a d)"
  shows "\<exists>u. exec (\<lambda>k. eval_call k g entry [x]) s w u \<and> box_effect s F u"
proof -
  let ?a = "bw_argument s x"
  obtain d where call: "exec (\<lambda>k. eval_call k g p [bw_ref (bw_root s)]) ?a w (bw_finish ?a d)"
    using sub[OF bw_enter[OF law r]] by blast
  have eff: "box_effect ?a {} (bw_finish ?a d)"
    by (unfold box_effect_def, intro conjI, rule exI[of _ d]) simp_all
  show ?thesis by (intro exI, rule conjI[OF bw_exec[OF prep lookup moved box_facts(1)[OF law r] call]
     bw_release(1)[OF law r eff]])
qed

text \<open>The returned representation is checked in the final memory, after
  destroying the argument. The borrowed child may allocate fresh cells.\<close>
lemma bw_fresh:
  assumes prep: "prepare_call g entry [] =
    Some (g,m,[],[(PVar Shared (Local n uid),t)],bw_body raw p n uid t rt)"
    and lookup: "function_context g p \<noteq> None"
    and law: "exclusive_shape P" and r: "P s F x"
    and out: "exclusive_shape R" and moved: "\<not> copies_value g t x"
    and sub: "\<And>a i. P a F x \<Longrightarrow> root_value a i = Some x \<Longrightarrow>
      \<exists>w u. exec (\<lambda>k. eval_call k g p [bw_ref i]) a w u \<and>
        fresh_result R a u w \<and> box_effect a {} u"
  shows "\<exists>w u. exec (\<lambda>k. eval_call k g entry [x]) s w u \<and>
      fresh_result R s u w \<and> box_effect s F u"
proof -
  let ?a = "bw_argument s x"
  obtain w u where call: "exec (\<lambda>k. eval_call k g p [bw_ref (bw_root s)]) ?a w u"
    and val: "fresh_result R ?a u w" and eff: "box_effect ?a {} u"
    using sub[OF bw_enter[OF law r]] by blast
  show ?thesis by (intro exI, rule conjI[OF bw_exec[OF prep lookup moved box_facts(1)[OF law r] call]
    bw_result[OF law r out val eff]])
qed

text \<open>Register instances of the two rules after unfolding interface aliases.
  Resolve the prepared body first, to determine the helper path before lookup.
  Context discovery is restricted to prepare_call, successful function
  lookup and non-Copy facts. The child contract is supplied explicitly.
  Requiring a closed goal prevents a mismatch from silently changing the caller.\<close>
named_theorems bw_rules
ML \<open>
structure TV_Borrow_Wrapper =
struct
val context_facts = Attrib.setup_config_bool \<^binding>\<open>tv_wrapper_context\<close> (K true)
fun tactic facts ctxt i st =
 if Method.detect_closure_state st then Seq.empty else
 let
   val t = Timing.start ()
   val rules = Named_Theorems.get ctxt \<^named_theorems>\<open>bw_rules\<close>
   val ss = put_simpset HOL_basic_ss ctxt addsimps @{thms copies_value.simps}
   fun static th =
     (case try HOLogic.dest_Trueprop (Thm.prop_of th) of
       SOME (Const (\<^const_name>\<open>HOL.eq\<close>,_) $ (Const (\<^const_name>\<open>prepare_call\<close>,_) $ _ $ _ $ _) $ _) => true
     | SOME (Const (\<^const_name>\<open>Not\<close>,_) $
          (Const (\<^const_name>\<open>HOL.eq\<close>,_) $ (Const (\<^const_name>\<open>function_context\<close>,_) $ _ $ _) $ _)) => true
     | SOME (Const (\<^const_name>\<open>Not\<close>,_) $ (Const (\<^const_name>\<open>copy_ty\<close>,_) $ _ $ _)) => true
     | _ => false)
   val candidates = if not (Config.get ctxt context_facts) then [] else
     Facts.dest_static true [Global_Theory.facts_of (Proof_Context.theory_of ctxt)]
       (Proof_Context.facts_of ctxt)
     |> maps snd |> filter static |> distinct Thm.eq_thm_prop
   fun use_fact j = (resolve_tac ctxt (facts @ candidates) THEN_ALL_NEW assume_tac ctxt) j
   fun fact j = assume_tac ctxt j APPEND use_fact j APPEND
                  (CHANGED (simp_tac ss j) THEN use_fact j)
   val residual = Unsynchronized.ref (Thm.term_of (Thm.cprem_of st i))
   fun remember s = (residual := Thm.term_of (Thm.cprem_of s i); Seq.single s)
   fun discharge 0 = all_tac
     | discharge n = remember THEN fact i THEN (fn state => discharge (n-1) state)
   fun candidate rule tail = (resolve_tac ctxt [rule] i THEN discharge (Thm.nprems_of rule)) APPEND tail
   val answer = Seq.pull (SOLVED' (fn _ => fold_rev candidate rules no_tac) i st)
   val _ = if is_some answer then () else writeln ("WRAPPER_OPEN\t" ^
     (Syntax.string_of_term ctxt (!residual) |> YXML.parse_body |> XML.content_of
       |> space_explode "\n" |> space_implode " "))
   val _ = writeln (space_implode "\t" ["WRAPPER",if is_some answer then "closed" else "open",
     Time.toString (#elapsed (Timing.result t)),string_of_int (length rules),
     string_of_int (length candidates)])
 in case answer of NONE => Seq.empty | SOME (out,_) => Seq.single out end
end
\<close>
method_setup tv_wrapper = \<open>Attrib.thms >>
  (fn facts => fn ctxt => SIMPLE_METHOD' (TV_Borrow_Wrapper.tactic facts ctxt))\<close>
end
