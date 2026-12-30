theory TV_Destructure imports TV_Consume TV_Moved_Let
begin

definition unique_tuple :: "shape list \<Rightarrow> shape" where
  "unique_tuple Ps s F v \<longleftrightarrow> (\<exists>vs. v = VTuple vs \<and> unique_fields Ps s F vs)"

lemma tuple_release:
  "release k (VTuple vs) s = fold (release k) vs s"
proof (cases k)
  case 0 then show ?thesis by (induction vs) simp_all
next
  case (Suc k') then show ?thesis by (induction vs arbitrary: s) simp_all
qed

lemma tuple_exclusive:
  assumes "list_all exclusive_shape Ps"
  shows "exclusive_shape (unique_tuple Ps)"
proof (rule box_lawsI)
  fix s F v assume "unique_tuple Ps s F v"
  then obtain vs where eq: "v = VTuple vs" and r: "unique_fields Ps s F vs"
    unfolding unique_tuple_def by blast
  note law = fields_exclusive[OF assms]
  obtain t G ws where c: "exec (\<lambda>k. list_v (clone_val k) vs) s ws t"
      "unique_fields Ps t G ws" "G \<subseteq> fresh_heap s" "appended s t"
    using box_facts(4)[OF law r] by blast
  have cp: "exec (\<lambda>k. clone_val k v) s (VTuple ws) t"
    apply (rule exec_shift) unfolding eq clone_val.simps rval.case
    by (rule exec_bind, rule c(1), rule exec_pure)
  show "intact v \<and> roots_in s F \<and>
      (\<forall>t. (\<forall>i. heap_root i \<in> F \<longrightarrow> at_nat (heap_cells t) i = at_nat (heap_cells s) i) \<longrightarrow> unique_tuple Ps t F v) \<and>
      (\<exists>t G w. exec (\<lambda>k. clone_val k v) s w t \<and> unique_tuple Ps t G w \<and> G \<subseteq> fresh_heap s \<and> appended s t) \<and>
      (\<forall>k. card F \<le> k \<longrightarrow> cleared s F (release k v s))"
    apply (intro conjI)
    subgoal by (simp only: eq intact_fields(2) box_facts(1)[OF law r])
    subgoal by (rule box_facts(2)[OF law r])
    subgoal unfolding unique_tuple_def using eq box_facts(3)[OF law r] by blast
    subgoal unfolding unique_tuple_def using c cp by blast
    subgoal unfolding eq tuple_release using box_facts(5)[OF law r] by blast
    done
qed

lemma fresh_product:
 "fresh_result (unique_tuple [P,Q]) s t w \<longleftrightarrow>
    (\<exists>v z F G. w=VTuple [v,z] \<and> P t F v \<and> Q t G z \<and>
    F \<inter> G = {} \<and> F \<union> G \<subseteq> fresh_heap s)"
 unfolding fresh_result_def unique_tuple_def unique_fields.simps unique_cons_def
 apply (rule iffI)
 subgoal by (elim exE conjE, hypsubst, simp, blast)
 subgoal
  apply (elim exE conjE)
  subgoal premises h for a b F G
    apply (rule exI[of _ "F \<union> G"], rule conjI[OF _ h(5)])
    apply (rule exI[of _ "[a,b]"], rule conjI[OF h(1)])
    apply (rule exI[of _ a],rule exI[of _ "[b]"],rule exI[of _ F],rule exI[of _ G])
    apply (rule conjI[OF refl],rule conjI[OF refl],rule conjI[OF h(4)],rule conjI[OF h(2)])
    apply (rule exI[of _ b],rule exI[of _ "[]"],rule exI[of _ G],rule exI[of _ "{}"])
    by (simp add: h)
  done
 done

lemma tv_let_pattern:
 assumes ty: "typeof_expr e = Some t"
    and init: "tv_place_at ge fr e s (\<lambda>p u. reaches (\<lambda>k. bind_value k ge pat t p) u
      (\<lambda>bs w. Q (enter_scope fr bs)
         (end_let (extends_borrow e) (length (stack_slots s)) (length bs) w)))"
 shows "tv_stmt_at ge fr (SLet pat ann (Some e)) s Q"
 apply (rule stmt_stepI)
 apply (cases ann; simp add: eval_stmt_step_def tv_selectors ty)
 apply (rule reaches_bind, rule reaches_scope, rule reaches_bind, rule reaches_weaken[OF init], simp)+
 done

lemma fresh_productE:
 assumes r: "fresh_result (unique_tuple [P,Q]) s t w"
 obtains a b F G where "w=VTuple [a,b]" "P t F a" "Q t G b" "F \<inter> G = {}"
  "F \<union> G \<subseteq> fresh_heap s"
 using r unfolding fresh_product by blast

lemma bind_pattern_hit:
 assumes test: "\<And>k. run (match_pattern (Suc (Suc (Suc k))) ge pat ty p) s = (ResVal (Some bs),s)"
  and bind: "reaches (\<lambda>_. commit_bindings ge bs) s Q"
 shows "reaches (\<lambda>k. bind_value k ge pat ty p) s Q"
 unfolding bind_value_def
 apply (rule reaches_bind)
 apply (rule reaches_from_exec[OF dispatch_test[OF test]])
 using bind by simp

lemma retire_carrier:
 assumes st: "stack_slots t = xs @ replicate k StackDead"
    and empty: "\<And>s. drop_value v s=s"
    and arity: "b = length vs"
 shows "end_let False (length xs) b
    (t\<lparr>stack_slots := stack_slots t @ StackValue v # vs\<rparr>) =
    t\<lparr>stack_slots := stack_slots t @ StackDead # vs\<rparr>"
proof -
 let ?n = "length (stack_slots t)"
 let ?u = "t\<lparr>stack_slots := stack_slots t @ StackDead # vs\<rparr>"
 have lt: "length xs \<le> ?n" by (simp add: st)
 have slots: "at_nat (stack_slots ?u) i = Some StackDead"
   if "i \<in> set (rev [length xs..<?n])" for i
   using that by (auto simp: st nth_append)
 have retire: "cleanup_slot ?n (t\<lparr>stack_slots := stack_slots t @ StackValue v # vs\<rparr>) = ?u"
   by (simp add: cleanup_slot_def retire_slot_def list_update_append empty)
 show ?thesis
   unfolding end_let_def let_temps_def cleanup_scope_def
   by (simp add: arity Let_def lt retire, rule already_dead, rule slots, assumption)
qed

text \<open>Open either a match scrutinee or a let initializer, prove its
  unary recursive call using the original induction hypothesis, then
  consume a separated product. Selection and committing the actual
  binding plan are mandatory in both cases.\<close>

ML \<open>
structure TV_Destructure =
struct
fun initializer pats ctxt =
 let
  val rule = resolve_tac ctxt
  val value = rule @{thms tv_place_rvalue} THEN' SOLVED' (simp_tac ctxt)
  val choose = rule @{thms tv_match_arm} THEN' rule @{thms typeof_expr.simps}
  val binding = TV_Recursive_Operands.advance pats ctxt THEN' rule @{thms tv_block_cons} THEN'
     rule @{thms tv_let_pattern} THEN' rule @{thms typeof_expr.simps}
 in (choose ORELSE' binding) THEN' value end

fun unpack pats ctxt =
 let
  val links = maps TV_Match_Dispatch.pieces pats
  val rule = resolve_tac ctxt
  val split = eresolve_tac ctxt @{thms fresh_productE} THEN' hyp_subst_tac ctxt
  val alloc = rule @{thms reaches_const} THEN'
    SOLVED' (simp_tac (ctxt addsimps @{thms alloc_slot_def}) THEN_ALL_NEW rule @{thms refl})
  val test = rule @{thms bind_pattern_hit} THEN' TV_Match_Dispatch.pattern_test links ctxt
  val choose = TV_Match_Dispatch.dispatch links ctxt ORELSE' test
  val body = rule @{thms tv_block_nil(1)} THEN' simp_tac ctxt
 in split THEN' alloc THEN' choose THEN' TV_Match_Dispatch.commit links ctxt THEN' (TRY o body) end

fun preserve ctxt =
 let
  fun retire ({context,prems,...}:Subgoal.focus) =
   let val ss = map_filter (fn a => try (fn () => Simplifier.simplify context (@{thm retire_carrier} OF [a])) ()) prems
   in simp_tac (context addsimps ss) 1 end
 in if Config.get ctxt TV_Heap_Exit.carry
    then eresolve_tac ctxt @{thms keep_suffix} THEN' Subgoal.FOCUS retire ctxt
    else K no_tac end

fun prove (arg as (_,pats,_,items,defs,legal,laws)) ctxt =
 let
  val invoke = TV_Recursive_Operands.unary items defs legal laws ctxt
  val finish = unpack pats ctxt THEN' (TRY o preserve ctxt)
  val step = initializer pats ctxt THEN' (TRY o (invoke THEN' (TRY o finish)))
 in TV_Recursive_Operands.prove arg ctxt THEN_ALL_NEW (TRY o step) end
end
\<close>

method_setup tv_destructure = \<open>
 let val group = Scan.lift (Args.$$$ ":") |-- Attrib.thms
 in Attrib.thm -- Attrib.thm -- Attrib.thm -- group -- group -- group -- group >>
   (fn ((((((prep,legal),laws),patterns),links),items),defs) => fn ctxt =>
     SIMPLE_METHOD' (TV_Destructure.prove (prep,patterns,links,items,defs,legal,laws) ctxt))
 end\<close>
end
