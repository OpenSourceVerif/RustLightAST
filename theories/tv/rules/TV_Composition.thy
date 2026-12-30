theory TV_Composition
  imports TV_Callable TV_Transfer
begin

section \<open>A reusable instance for pure boolean callbacks\<close>

definition quiet where
  "quiet s t \<longleftrightarrow> heap_cells t = heap_cells s \<and>
    (\<exists>n. stack_slots t = stack_slots s @ replicate n StackDead)"

abbreviation bool_fn where
  "bool_fn ge \<equiv> rel_fn ge rel_bool rel_bool (\<lambda>_ _ _ _ _ _. True) (\<lambda>s _ _ t _ _. quiet s t)"

lemma quiet_refl[simp]: "quiet s s"
  by (auto simp: quiet_def intro!: exI[of _ 0])

lemma quiet_trans:
  "quiet s t \<Longrightarrow> quiet t u \<Longrightarrow> quiet s u"
  unfolding quiet_def by (metis append_assoc replicate_add)

lemma append_agreement:
  assumes heap: "heap_cells t = heap_cells s" and stack: "stack_slots t = stack_slots s @ xs"
    and ok: "valid_footprint s F"
  shows "agrees_on F s t"
proof (unfold agrees_on_def, intro ballI)
  fix p assume dep: "p \<in> F"
  obtain x where read: "observes s p = ResVal x"
    using ok dep by (auto simp: valid_footprint_def)
  obtain a fs where p: "p = Place a fs" by (cases p) auto
  have same: "root_value t a = root_value s a"
    using observes_has_root[OF read[unfolded p]]
    by (cases a) (auto simp: heap stack nth_append split: if_splits)
  show "observes t p = observes s p \<and> shared_root t p = shared_root s p"
    unfolding p by (rule conjI[OF observes_root_cong[OF same]]) (cases a; simp add: heap strong_count_def)
qed

text \<open>A callee can return fresh data and leave retired parameter slots.
  Neither extension changes an existing well-formed representation, even
  when its footprint includes projections of a shared reference.\<close>
lemma append_memory_frame:
  assumes wf: "wf_rel R" and rep: "R s F v x"
    and stack: "stack_slots t = stack_slots s @ xs"
    and heap: "heap_cells t = heap_cells s @ ys"
  shows "R t F v x"
proof -
  let ?u = "s\<lparr>heap_cells := heap_cells t\<rparr>"
  have frame: "clone_frame s ?u"
    by (auto simp: clone_frame_def heap nth_append)
  have mid: "R ?u F v x"
    apply (rule wf_frame[OF wf rep clone_agrees_places[OF frame wf_valid[OF wf rep]]])
    by (simp add: mem_extends_def heap)
  have st: "stack_slots t = stack_slots ?u @ xs" by (simp add: stack)
  have hp: "heap_cells t = heap_cells ?u" by simp
  show ?thesis
    apply (rule wf_frame[OF wf mid append_agreement[OF hp st wf_valid[OF wf mid]]])
    by (simp add: mem_extends_def stack)
qed

lemma quiet_extends: "quiet s t \<Longrightarrow> mem_extends s t"
  by (auto simp: quiet_def mem_extends_def)
lemma quiet_agrees: "quiet s t \<Longrightarrow> valid_footprint s F \<Longrightarrow> agrees_on F s t"
  unfolding quiet_def by (blast intro: append_agreement)
lemma quiet_frame: "wf_rel R \<Longrightarrow> R s F v x \<Longrightarrow> quiet s t \<Longrightarrow> R t F v x"
  by (meson wf_frame wf_valid quiet_agrees quiet_extends)

lemma bool_invoke:
  assumes fn: "bool_fn ge s F v f" and ptr: "observes s p = ResVal v"
  obtains t where "exec (apply_at ge p v (VBool x)) s (VBool (f x)) t" "quiet s t"
proof -
  have a: "rel_bool s {} (VBool x) x" by (simp add: rel_scalar_def)
  show thesis
    apply (rule apply_fn[OF fn ptr a TrueI])
    subgoal for y t H
      apply (drule rel_scalar_def[THEN iffD1], elim conjE, hypsubst)
      by (rule that[of t], assumption+)
    done
qed

lemma bool_shared_invoke:
  assumes fn: "rel_rc (bool_fn ge) s F (VRc h) f" and ptr: "observes s p = ResVal (VRc h)"
  obtains u where "exec (through ge p (VBool x)) s (VBool (f x)) u"
    "quiet s u" "rel_rc (bool_fn ge) u F (VRc h) f"
proof -
  have a: "rel_bool s {} (VBool x) x" by (simp add: rel_scalar_def)
  show thesis
    apply (rule call_shared_fn[OF fn ptr a], simp)
    subgoal for y t H
      apply (drule rel_scalar_def[THEN iffD1], elim conjE, hypsubst)
      by (rule that[of t], assumption+)
    done
qed

lemma repeat_shared:
  assumes fn: "rel_rc (bool_fn ge) s F (VRc h) f" and ptr: "observes s p = ResVal (VRc h)"
  obtains t where "exec (\<lambda>k. list_v (\<lambda>x. through ge p (VBool x) k) xs) s
      (map (\<lambda>x. VBool (f x)) xs) t" "quiet s t" "rel_rc (bool_fn ge) t F (VRc h) f"
proof -
  have loop: "\<exists>t. exec (\<lambda>k. list_v (\<lambda>x. through ge p (VBool x) k) xs) s
      (map (\<lambda>x. VBool (f x)) xs) t \<and> quiet s t"
    using fn ptr
  proof (induction xs arbitrary: s)
    case Nil then show ?case by (intro exI[of _ s]) (simp add: pure_v_def emit_def)
  next
    case (Cons x xs)
    obtain u where first: "exec (through ge p (VBool x)) s (VBool (f x)) u"
      and q: "quiet s u" and fn': "rel_rc (bool_fn ge) u F (VRc h) f"
      by (rule bool_shared_invoke[OF Cons.prems])
    have "agrees_on {p} s u" by (rule quiet_agrees[OF q]) (simp add: Cons.prems)
    then have ptr': "observes u p = ResVal (VRc h)" by (simp add: Cons.prems)
    obtain t where rest: "exec (\<lambda>k. list_v (\<lambda>x. through ge p (VBool x) k) xs) u
         (map (\<lambda>x. VBool (f x)) xs) t" "quiet u t" using Cons.IH[OF fn' ptr'] by blast
    show ?case by (rule exI[of _ t], rule conjI[OF _ quiet_trans[OF q rest(2)]],
       simp only: list.map, rule exec_list_cons, rule first, rule rest(1))
  qed
  obtain t where r: "exec (\<lambda>k. list_v (\<lambda>x. through ge p (VBool x) k) xs) s
      (map (\<lambda>x. VBool (f x)) xs) t" "quiet s t" using loop by blast
  show thesis by (rule that[OF r], rule quiet_frame[OF wf_rel_pointer[OF wf_rel_fn]], rule fn, rule r)
qed

section \<open>Calling the captured handles in evaluation order\<close>

abbreviation local_bool where
  "local_bool i \<equiv> Expr (EVar (Local i i)) (Some TyBool)"
abbreviation invoke_bool where
  "invoke_bool i e \<equiv> Expr (ECall (Expr (EVar (Local i i)) (Some (TyRc (TyDynFn [TyBool] TyBool))))
      [] [e]) (Some TyBool)"
abbreviation returns_bool where
  "returns_bool s x \<equiv> \<lambda>v t. v = VBool x \<and> quiet s t"

lemma captured_call:
  assumes lookup: "map_of (variables fr) i = Some q"
    and ptr: "observes s q = ResVal (VRc h)" and fn: "rel_rc (bool_fn ge) s K (VRc h) f"
    and arg: "tv_expr_at ge fr e s (returns_bool s x)"
  shows "tv_expr_at ge fr (invoke_bool i e) s (returns_bool s (f x))"
proof -
  obtain F v where obj: "observes s (heap_root h) = ResVal v" and r: "bool_fn ge s F v f"
    by (rule rc_functionE[OF fn]) assumption+
  have get: "exec (\<lambda>k. callable_place k q) s (heap_root h,v) s"
    by (rule rc_target[OF ptr obj]) (use r in \<open>simp add: rel_fn_def\<close>)
  have act: "reaches (apply_at ge (heap_root h) v w) u (returns_bool s (f x))"
    if a: "returns_bool s x w u" for w u
  proof -
    have qu: "quiet s u" using a by simp
    have fn': "bool_fn ge u F v f" by (rule quiet_frame[OF wf_rel_fn], rule r, rule qu)
    have "agrees_on {heap_root h} s u" by (rule quiet_agrees[OF qu]) (simp add: obj)
    then have at: "observes u (heap_root h) = ResVal v" by (simp add: obj)
    obtain t where run: "exec (apply_at ge (heap_root h) v (VBool x)) u (VBool (f x)) t"
      and qt: "quiet u t" by (rule bool_invoke[OF fn' at])
    show ?thesis using a run quiet_trans[OF qu qt] unfolding reaches_def by auto
  qed
  show ?thesis
    apply (rule expr_stepI, simp add: eval_expr_step_def Let_def tv_selectors
      del: callable_place.simps operands.simps)
    apply (rule reaches_bind, rule tv_place_var[OF lookup], rule reaches_bind)
    apply (rule reaches_from_exec[OF get], simp only: prod.case)
    apply (rule reaches_bind, simp only: reaches_operands)
    apply (rule tv_list_cons, rule reaches_weaken[OF arg], rule tv_list_nil)
    by (rule act)
qed


section \<open>A move closure with one by-value parameter\<close>

abbreviation arg_mem where "arg_mem ge s x \<equiv> parameter_memory ge TyBool (VBool x) s"
abbreviation arg_place where "arg_place s \<equiv> Place (StackSlot (Suc (length (stack_slots s)))) []"
abbreviation captures_at where
  "captures_at p fs \<equiv> map (\<lambda>(i,v). (i,subplace p (NamedField i))) fs"
abbreviation code_at where
  "code_at m theta cp i e \<equiv> ClosureCode m theta [] cp [(PVar Shared (Local i i),TyBool)] e"
abbreviation inside where
  "inside m theta i s p fs \<equiv> \<lparr>variables = (i,arg_place s) # captures_at p fs,
       lexical_module = m, tenv = theta\<rparr>"

lemma bool_arg:
  "map_of (variables fr) i = Some (arg_place s) \<Longrightarrow>
   tv_expr_at ge fr (local_bool i) (arg_mem ge s x) (returns_bool (arg_mem ge s x) x)"
  by (rule tv_var_copy[where p="arg_place s" and x="VBool x"]; simp add: parameter_memory_def read_place_def bind_v_def emit_def
       pure_v_def nth_append)

lemma after_arg:
  assumes "quiet (arg_mem ge s x) t"
  shows "quiet s (cleanup_from (length (stack_slots s)) t)"
proof -
  obtain n where h: "heap_cells t = heap_cells s" and stack:
    "stack_slots t = stack_slots s @ [StackValue (VBool x),StackValue (VBool x)] @ replicate n StackDead"
    using assms by (auto simp: quiet_def parameter_memory_def)
  have dead: "(drop_slot StackDead ^^ j) t = t" for j by (induction j) simp_all
  show ?thesis unfolding quiet_def
    apply (rule conjI)
     apply (simp add: cleanup_from_def retire_from_def stack h dead)
    by (rule exI[of _ "Suc (Suc n)"]) (simp add: cleanup_from_def retire_from_def stack dead)
qed

lemma arg_frame:
  "wf_rel R \<Longrightarrow> R s F v a \<Longrightarrow> R (arg_mem ge s x) F v a"
  apply (rule wf_frame[where s=s], assumption, assumption)
   apply (rule append_agreement[where xs="[StackValue (VBool x),StackValue (VBool x)]"])
     apply (simp_all add: parameter_memory_def mem_extends_def)
  by (meson wf_valid)

lemma arg_read:
  "observes s p = ResVal v \<Longrightarrow> observes (arg_mem ge s x) p = ResVal v"
proof -
  assume obs: "observes s p = ResVal v"
  have "agrees_on {p} s (arg_mem ge s x)"
    by (rule append_agreement[where xs="[StackValue (VBool x),StackValue (VBool x)]"])
       (simp_all add: parameter_memory_def obs)
  then show ?thesis by (simp add: obs)
qed

lemma bool_closureI:
  assumes wf: "wf B" and env: "B s F (VClosure (code_at m theta cp i e) fs)"
    and body: "\<And>u p x. B u F (VClosure (code_at m theta cp i e) fs) \<Longrightarrow>
        observes u p = ResVal (VClosure (code_at m theta cp i e) fs) \<Longrightarrow>
        tv_expr_at ge (inside m theta i u p fs) e (arg_mem ge u x)
          (returns_bool (arg_mem ge u x) (f x))"
  shows "bool_fn ge s F (VClosure (code_at m theta cp i e) fs) f"
proof -
  let ?v = "VClosure (code_at m theta cp i e) fs"
  show ?thesis unfolding rel_fn_def
    apply (intro conjI, simp, rule exI[of _ B], rule conjI[OF wf], rule conjI[OF env])
    unfolding fn_body_def
  proof (intro allI impI)
    fix u p G w x
    assume b: "B u F ?v" and read: "observes u p = ResVal ?v"
      and a: "rel_bool u G w x" and "True"
    have w: "w = VBool x" using a by (simp add: rel_scalar_def)
    have post: "mem_extends u (cleanup_from (length (stack_slots u)) t) \<and>
       agrees_on (insert p F) u (cleanup_from (length (stack_slots u)) t) \<and>
       (\<exists>H. rel_bool (cleanup_from (length (stack_slots u)) t) H y (f x) \<and>
          quiet u (cleanup_from (length (stack_slots u)) t))"
      if r: "returns_bool (arg_mem ge u x) (f x) y t" for y t
    proof -
      have q: "quiet u (cleanup_from (length (stack_slots u)) t)" using r by (blast intro: after_arg)
      show ?thesis by (intro conjI[OF quiet_extends[OF q]] conjI[OF quiet_agrees[OF q _]])
        (use wf_use(3)[OF wf b] read r q in \<open>auto simp: rel_scalar_def\<close>)
    qed
    have ok: "intact (VBool x)" by simp
    show "reaches (apply_at ge p ?v w) u (\<lambda>y t. mem_extends u t \<and> agrees_on (insert p F) u t \<and>
       (\<exists>H. rel_bool t H y (f x) \<and> quiet u t))"
      unfolding move_closure_call w
      apply (rule reaches_finish_call, rule reaches_bind)
      apply (rule reaches_from_exec, rule var_parameter[OF ok])
      apply (simp only: Let_def append.simps eval_expr_def[symmetric])
      apply (rule reaches_catch, rule reaches_weaken[OF body[OF b read]])
      by (rule post)
  qed
qed

lemma identity_callback:
  "bool_fn ge s {} (VClosure (code_at m theta cp i (local_bool i)) []) id"
  by (rule bool_closureI[where B="capture_shape (code_at m theta cp i (local_bool i)) [] []"])
     (auto simp: wf_captures capture_shape_def intro: bool_arg)

lemma capture_read:
  assumes obs: "observes s p = ResVal (VClosure d fs)" and field: "map_of fs i = Some v"
    and ok: "intact v"
  shows "observes s (subplace p (NamedField i)) = ResVal v"
proof -
  have proj: "project_value (ps @ [NamedField i]) y =
    Option.bind (project_value ps y) (\<lambda>z. field_value z (NamedField i))" for ps y
    proof (induction ps arbitrary: y)
      case Nil show ?case by (cases "field_value y (NamedField i)") simp_all
    next
      case (Cons a as) then show ?case by (cases "field_value y a") simp_all
    qed
  show ?thesis using obs
    by (cases p) (auto simp: observed_value proj field ok option_success simp del: root_value.simps)
qed


abbreviation comp_code where
  "comp_code m theta i j k \<equiv> code_at m theta False i
      (invoke_bool j (invoke_bool k (local_bool i)))"
abbreviation comp_fields where "comp_fields j k h l \<equiv> [(j,VRc h),(k,VRc l)]"

text \<open>This is the common post-capture representation. Either handle may
  have arrived by transfer or by retain. The two roots may even coincide.\<close>

theorem comp_callback:
  assumes names: "distinct [i,j,k]"
    and left: "rel_rc (bool_fn ge) s F (VRc h) f"
    and right: "rel_rc (bool_fn ge) s G (VRc l) g"
  shows "bool_fn ge s (F \<union> G) (VClosure (comp_code m theta i j k) (comp_fields j k h l)) (f \<circ> g)"
proof -
  let ?d = "comp_code m theta i j k"
  let ?fs = "comp_fields j k h l"
  let ?B = "capture_shape ?d [j,k]
      [shape_of (rel_rc (bool_fn ge)) f,shape_of (rel_rc (bool_fn ge)) g]"
  have wf: "wf ?B" by (rule wf_captures) (simp add: shape_of_wf wf_rel_pointer wf_rel_fn)
  have env: "?B s (F \<union> G) (VClosure ?d ?fs)"
    using names left right by (auto simp: capture_shape_def shape_of_def)
  show ?thesis
  proof (rule bool_closureI[where B="?B" and f="f \<circ> g" and fs="?fs" and ge=ge, OF wf env])
    fix u p x
    assume b: "?B u (F \<union> G) (VClosure ?d ?fs)" and obs: "observes u p = ResVal (VClosure ?d ?fs)"
    obtain I J where a: "rel_rc (bool_fn ge) u I (VRc h) f"
      and c: "rel_rc (bool_fn ge) u J (VRc l) g"
      using b apply (simp add: capture_shape_def shape_of_def)
      by (elim conjE exE, assumption+)
    let ?t = "arg_mem ge u x"
    have lhs: "rel_rc (bool_fn ge) ?t I (VRc h) f"
      by (rule arg_frame[OF wf_rel_pointer[OF wf_rel_fn]], rule a)
    have rhs: "rel_rc (bool_fn ge) ?t J (VRc l) g"
      by (rule arg_frame[OF wf_rel_pointer[OF wf_rel_fn]], rule c)
    have rd1: "observes ?t (subplace p (NamedField j)) = ResVal (VRc h)"
      by (rule arg_read, rule capture_read[OF obs]) simp_all
    have rd2: "observes ?t (subplace p (NamedField k)) = ResVal (VRc l)"
      by (rule arg_read, rule capture_read[OF obs]) (use names in auto)
    show "tv_expr_at ge (inside m theta i u p ?fs) (invoke_bool j (invoke_bool k (local_bool i)))
       ?t (returns_bool ?t ((f \<circ> g) x))"
      apply (simp only: comp_apply)
      apply (rule captured_call[OF _ rd1 lhs])
       using names apply (auto split: if_splits)[1]
      apply (rule captured_call[OF _ rd2 rhs])
       using names apply (auto split: if_splits)[1]
      by (rule bool_arg) simp
  qed
qed

corollary comp_many:
  assumes names: "distinct [i,j,k]"
    and left: "rel_rc (bool_fn ge) s F (VRc h) f"
    and right: "rel_rc (bool_fn ge) s G (VRc l) g"
    and cell: "at_nat (heap_cells s) b = Some (RcValue (Suc n)
       (VClosure (comp_code m theta i j k) (comp_fields j k h l)))"
    and ptr: "observes s q = ResVal (VRc b)"
  obtains t where "exec (\<lambda>fuel. list_v (\<lambda>x. through ge q (VBool x) fuel) xs) s
      (map (\<lambda>x. VBool (f (g x))) xs) t" "quiet s t"
    "rel_rc (bool_fn ge) t (insert (heap_root b) (F \<union> G)) (VRc b) (f \<circ> g)"
proof -
  have r: "rel_rc (bool_fn ge) s (insert (heap_root b) (F \<union> G)) (VRc b) (f \<circ> g)"
    unfolding rc_iff
    apply (rule exI[of _ b], rule exI[of _ n], rule exI, rule exI[of _ "F \<union> G"])
    apply (intro conjI, rule refl, rule refl, rule cell)
     apply simp
    by (rule comp_callback[OF names left right])
  show thesis by (rule repeat_shared[OF r ptr, where xs=xs]) (simp only: comp_apply, rule that, assumption+)
qed

end
