theory TV_Semantic_Props
  imports TV_Execute_Props RustLight_Semantics.RL_Validation
begin

section \<open>What successful instance checking guarantees\<close>

text \<open>This is an invariant of check_instance. It does not assert that every
  computed value has the declared type, or that rustc accepts the program.\<close>

context
begin

private lemma option_step:
  "Option.bind x f = Some y \<Longrightarrow> (\<And>a. x = Some a \<Longrightarrow> f a = Some y \<Longrightarrow> P) \<Longrightarrow> P"
  by (cases x) auto
private lemma pair_step:
  "case_prod f x = Some y \<Longrightarrow> (\<And>a b. x = (a,b) \<Longrightarrow> f a b = Some y \<Longrightarrow> P) \<Longrightarrow> P"
  by (cases x) auto
private lemma nested_pair_step:
  "case_prod f x s = Some y \<Longrightarrow> (\<And>a b. x = (a,b) \<Longrightarrow> f a b s = Some y \<Longrightarrow> P) \<Longrightarrow> P"
  by (cases x) auto
private lemma decl_step:
  "case_fn_decl f x = Some y \<Longrightarrow>
   (\<And>a b c d. x = FnDecl a b c d \<Longrightarrow> f a b c d = Some y \<Longrightarrow> P) \<Longrightarrow> P"
  by (cases x) auto
private lemma sig_step:
  "case_fn_sig f x = Some y \<Longrightarrow>
   (\<And>a b c d e. x = FnSig a b c d e \<Longrightarrow> f a b c d e = Some y \<Longrightarrow> P) \<Longrightarrow> P"
  by (cases x) auto
private lemma if_step:
  "(if c then a else None) = Some y \<Longrightarrow> (c \<Longrightarrow> a = Some y \<Longrightarrow> P) \<Longrightarrow> P"
  by (cases c) auto

lemma checked_instance_evidence:
  assumes ok: "check_instance ge m theta self f = Some (ps,r,body)"
  defines "env \<equiv> ge\<lparr>late_types := True\<rparr>"
  shows "\<exists>a v sig b. resolve_template ge m f = Some (FnDecl a v sig b) \<and>
    allowed_signature env m theta self sig \<and>
    (\<exists>shape ts. signature_at env m theta self sig = Some shape \<and>
      callable_ty shape = Some (ts,r) \<and> ground_type shape) \<and>
    (\<exists>block final. body = map_blk (fill_instance final) block \<and>
      list_all (\<lambda>(scope,x). checked_node scope (fill_instance final x) []) (instance_checks final))"
proof -
  obtain d where resolution: "resolve_template ge m f = Some d"
    using ok unfolding check_instance_def by (cases "resolve_template ge m f") auto
  obtain a v sig b where decl: "resolve_template ge m f = Some (FnDecl a v sig b)"
    using resolution by (cases d) auto
  obtain n gs args rt ws where sig: "sig = FnSig n gs args rt ws" by (cases sig) auto
  show ?thesis
    apply (rule exI[of _ a], rule exI[of _ v], rule exI[of _ sig], rule exI[of _ b])
    apply (rule conjI[OF decl])
    using ok
    unfolding check_instance_def decl sig env_def
    apply (simp only: Option.bind.simps check_specialization.simps Let_def fn_decl.case fn_sig.case)
    apply (elim option_step pair_step nested_pair_step decl_step sig_step if_step)
    by (auto simp only: option.inject prod.inject; blast)
qed

section \<open>Specialization changes types, not the callee or operand order\<close>

lemma spec_trait_call:
  "map_expr (spec_node rho) (Expr (ETraitCall tr t n ts es) out) =
    Expr (ETraitCall tr (spec_ty rho t) n (map (spec_ty rho) ts)
      (map (map_expr (spec_node rho)) es)) (map_option (spec_ty rho) out)"
  by (simp add: Let_def)

lemma spec_function_item:
  "map_expr (spec_node rho) (Expr (EPath path ts) out) =
    Expr (EPath path (map (spec_ty rho) ts)) (map_option (spec_ty rho) out)"
  by (simp add: Let_def)

lemma spec_clone_receiver:
  "map_expr (spec_node rho) (Expr (EMethod e n [] [] (Some target)) (Some t)) =
    Expr (EMethod (map_expr (spec_node rho) e) n [] [] (Some target)) (Some (spec_ty rho t))"
  by (simp add: Let_def)

lemma spec_closure_body:
  "map_expr (spec_node rho) (Expr (EClosure mv args rt e) out) =
    Expr (EClosure mv (map (map_prod id (map_option (spec_ty rho))) args)
      (map_option (spec_ty rho) rt) (map_expr (spec_node rho) e)) (map_option (spec_ty rho) out)"
  by (simp add: Let_def)

lemma spec_let:
  "spec_block rho (Body (SLet p ann init # ss) tail) =
    (case spec_block rho (Body ss tail) of Body rest e \<Rightarrow>
       Body (SLet p (map_option (spec_ty rho) ann) (map_option (map_expr (spec_node rho)) init) # rest) e)"
  by (simp add: spec_block_def)

lemma spec_checks_concrete:
  "(scope,x) \<in> set (instance_checks (spec_state rho s)) \<Longrightarrow> given_bounds scope = []"
  by (auto simp: spec_state_def split: prod.splits)

text \<open>The arguments are looked up by binder identity. In particular the
  order of the method and impl bindings in theta need not be the order of
  declaration. The signature check is part of the result, not an axiom.\<close>
lemma specialize_from_template:
  fixes a v n gs args rt ws source rigid actual
  defines "f \<equiv> FnDecl a v (FnSig n gs args rt ws) source"
      and "rho \<equiv> zip (map snd rigid) actual"
  assumes concrete: "theta \<noteq> []"
      and binders: "rigid_params ge (outer @ gs) = Some rigid"
      and types: "ty_map_options (map_of theta) (map fst rigid) = Some actual"
      and typed: "infer_template (template_engine f) ge m outer bounds owner f =
                    Some (params,r,template,s)"
  shows "specialize ge m outer bounds owner theta self f =
    (if signature_at ge m theta self (FnSig n gs args rt ws) =
        Some (spec_ty rho (TyDynFn (map snd params) r))
     then Some (spec_block rho template, spec_state rho s) else None)"
  unfolding f_def rho_def
  by (simp only: specialize.simps Let_def concrete if_False binders types typed[unfolded f_def]
        Option.bind.simps prod.case; cases "signature_at ge m theta self (FnSig n gs args rt ws)"; simp)

lemma pending_assignment_panic:
  assumes rhs: "execute (eval_expr k ge fr e) s = (ResVal v,t)"
    and lhs: "execute (eval_place k ge fr l) t = (ResPanic,u)"
  shows "execute (eval_expr (Suc k) ge fr (Expr (EAssign l e) (Some TyUnit))) s =
      (ResPanic,drop_value v u)"
  using rhs lhs
  by (simp add: eval_expr_def eval_place_def eval_step_def eval_expr_step_def
        bind_v_def protect_operand_def pure_v_def emit_def Let_def)

lemma specialize_generic:
  assumes args: "theta \<noteq> []"
    and target: "specialize ge m outer bounds owner theta self f = Some (block,st)"
  obtains ps r template s rho where
      "infer_template (template_engine f) ge m outer bounds owner f = Some (ps,r,template,s)"
      "block = spec_block rho template" "st = spec_state rho s"
proof -
  obtain a v sig b where d: "f = FnDecl a v sig b" by (cases f) auto
  obtain n gs xs t ws where e: "sig = FnSig n gs xs t ws" by (cases sig) auto
  from target show thesis
    unfolding d e specialize.simps
    apply (simp only: Let_def args if_False)
    apply (elim option_step pair_step if_step)
    apply (rule that[unfolded d e])
      by auto
qed

lemma specialization_uses_no_assumptions:
  assumes args: "theta \<noteq> []"
    and target: "specialize ge m outer bounds owner theta self f = Some (block,st)"
    and use: "(scope,x) \<in> set (instance_checks st)"
  shows "given_bounds scope = []"
proof -
  obtain rho s where "st = spec_state rho s"
    by (rule specialize_generic[OF args target]) auto
  with use show ?thesis by (auto intro: spec_checks_concrete)
qed

text \<open>The block returned to run_body comes from the checked template.
  The witness includes the actual rechecked uses, even for local functions.
  It does not assume that the concrete body can be inferred a second time.\<close>
lemma checked_generic_body:
  assumes ok: "check_specialization ge m outer bounds owner theta self f = Some (ps,r,body)"
    and generic: "theta \<noteq> []"
  obtains params ret template s rho where
    "infer_template (template_engine f) ge m outer bounds owner f = Some (params,ret,template,s)"
    "body = map_blk (fill_instance (spec_state rho s)) (spec_block rho template)"
    "\<And>scope x. (scope,x) \<in> set (instance_checks (spec_state rho s)) \<Longrightarrow>
       given_bounds scope = [] \<and> checked_node scope (fill_instance (spec_state rho s) x) []"
proof -
  obtain block final where prepared: "specialize ge m outer bounds owner theta self f = Some (block,final)"
    and out: "body = map_blk (fill_instance final) block"
    and checks: "list_all (\<lambda>(scope,x). checked_node scope (fill_instance final x) []) (instance_checks final)"
    using ok
    apply (cases f)
    apply (simp only: check_specialization.simps Let_def)
    apply (elim option_step pair_step if_step)
    by auto
  obtain params ret template s rho where
    typed: "infer_template (template_engine f) ge m outer bounds owner f = Some (params,ret,template,s)"
    and b: "block = spec_block rho template" and st: "final = spec_state rho s"
    by (rule specialize_generic[OF generic prepared]) auto
  show thesis
    apply (rule that[OF typed out[unfolded b st]])
    using checks[unfolded st] by (auto simp: list_all_iff intro: spec_checks_concrete)
qed

end

lemma checked_definitions_no_assumptions:
  assumes "check_definitions ge"
  shows "given_bounds ge = [] \<and> list_all (check_impl_definitions ge) (impl_table ge)"
  using assms by (simp add: check_definitions_def)

lemma checked_trait_available:
  assumes "checked_node ge (Expr (ETraitCall tr t n ts es) ann) children"
  shows "(\<exists>u. ann = Some u \<and> ground_type u) \<and>
     method_available ge tr t n ts \<and> list_all id children"
  using assms by (auto split: option.splits)

lemma checked_trait_node:
  assumes "given_bounds ge = []"
      and "checked_node ge (Expr (ETraitCall tr t n ts es) ann) children"
  shows "(\<exists>u. ann = Some u \<and> ground_type u) \<and>
     method_instance ge tr t n ts \<noteq> None \<and> list_all id children"
  using assms by (auto simp: method_available_def split: option.splits)

lemma checked_entry_prepared:
  assumes raw: "\<not> bodies_elaborated ge"
      and ok: "prepare_instance ge p ts = Some (scope,m,theta,ps,r,b)"
  shows "prepare_call ge p ts = Some (scope,m,theta,ps,b)"
  by (simp add: prepare_call_def linked_context_def raw ok)

lemma failed_instance_stuck:
  assumes raw: "\<not> bodies_elaborated ge" and found: "function_context ge p \<noteq> None"
      and fail: "prepare_instance ge p ts = None"
  shows "execute (eval_call_with_types (Suc k) ge p ts xs) s = (ResStuck,s)"
  by (simp add: eval_call_with_types_def eval_step_def eval_call_step_def
        prepare_call_def linked_context_def raw found fail finish_call_def emit_def)

lemma method_checked_dispatch:
  assumes target: "method_instance ge tr t n ts = Some (m,theta,f)"
      and body: "check_method_instance (ge\<lparr>block_functions := []\<rparr>) tr t m theta f = Some (ps,r,b)"
  shows "invoke_method k ev ge tr t n ts xs =
    finish_call (run_body k ev (ge\<lparr>block_functions := []\<rparr>) m theta ps b xs)"
  by (simp add: invoke_method_def target body)

lemma method_rejection_preserves_memory:
  assumes rejected: "method_instance ge tr t n ts = None \<or>
    (\<exists>m theta f. method_instance ge tr t n ts = Some (m,theta,f) \<and>
        check_method_instance (ge\<lparr>block_functions := []\<rparr>) tr t m theta f = None)"
  shows "execute (invoke_method k ev ge tr t n ts xs) s = (ResStuck,s)"
  using rejected by (auto simp: invoke_method_def bind_v_def pure_v_def emit_def)

section \<open>Fresh allocations and shared closure calls\<close>

lemma stack_allocation_fresh:
  assumes "execute (alloc_slot x) s = (ResVal p,t)"
  shows "p = Place (StackSlot (length (stack_slots s))) [] \<and>
    at_nat (stack_slots t) (length (stack_slots s)) = Some x \<and>
    take (length (stack_slots s)) (stack_slots t) = stack_slots s \<and>
    heap_cells t = heap_cells s"
  using assms by (auto simp: alloc_slot_def)

lemma heap_allocation_fresh:
  assumes "execute (alloc_heap c) s = (ResVal h,t)"
  shows "at_nat (heap_cells s) h = None \<and> at_nat (heap_cells t) h = Some c \<and>
    take h (heap_cells t) = heap_cells s \<and> stack_slots t = stack_slots s"
  using assms by (auto simp: alloc_heap_def)

lemma move_capture_uses_transfer:
  "(case capture_mode True uses x of None \<Rightarrow> transfer ge t p
       | Some m \<Rightarrow> pure_v (VRef m p)) = transfer ge t p"
  by (simp add: capture_mode_def)

lemma move_capture_places:
  "capture_places p [] fs = Some (map (\<lambda>(i,v). (i,subplace p (NamedField i))) fs)"
  unfolding capture_places_def by (induction fs) (auto split: prod.splits)

lemma move_capture_lookup:
  assumes "map_of fs i = Some v"
  shows "map_of (map (\<lambda>(j,x). (j,subplace p (NamedField j))) fs) i =
    Some (subplace p (NamedField i))"
  using assms by (induction fs) (auto split: prod.splits if_splits)

lemma callable_place_read_only:
  "snd (execute (callable_place k p) s) = s"
proof (induction k arbitrary: p)
  case 0 then show ?case by (simp add: emit_def)
next
  case (Suc k)
  obtain a where rd: "execute (read_place p) s = (a,s)"
    by (metis read_place_state prod.collapse)
  show ?case using Suc.IH
    by (cases a) (auto simp: rd bind_v_def pure_v_def emit_def split: option.splits)
qed

lemma rc_closure_target:
  assumes ptr: "execute (read_place p) s = (ResVal (VRc h),s)"
      and obj: "execute (read_place (Place (HeapCell h) [])) s = (ResVal (VClosure d fs),s)"
  shows "execute (callable_place (Suc (Suc k)) p) s =
     (ResVal (Place (HeapCell h) [],VClosure d fs),s)"
  by (simp add: ptr obj bind_v_def pure_v_def emit_def)

lemma move_closure_call:
  "apply_value k prev ge p (VClosure (ClosureCode m theta [] cp ps b) fs) xs =
   finish_call (do {
     args \<leftarrow> bind_args k ge ps xs;
     let captures = map (\<lambda>(i,v). (i,subplace p (NamedField i))) fs;
     let fr = \<lparr>variables = args @ captures, lexical_module = m, tenv = theta\<rparr>;
     catch_return (eval_expr_at prev ge fr b) })"
  by (simp add: apply_value_def move_capture_places)

lemma closure_new_slots_dead:
  assumes call: "execute (apply_value k prev ge p (VClosure d fs) xs) s = (ResVal v,t)"
      and start: "length (stack_slots s) \<le> i" and stop: "i < length (stack_slots t)"
  shows "at_nat (stack_slots t) i = Some StackDead"
proof -
  obtain m theta borrowed cp ps b where d: "d = ClosureCode m theta borrowed cp ps b" by (cases d) auto
  obtain u where t: "t = retire_from (length (stack_slots s)) u"
    using finish_callE[OF call[unfolded d apply_value_def rval.case closure_code.case]]
    by (auto simp: cleanup_from_def)
  show ?thesis using stop by (simp only: t retire_shape retire_after[OF start])
qed



section \<open>Every field constructed by a move closure is stored by value\<close>

context
begin

private definition outputs where
  "outputs P a \<longleftrightarrow> (\<forall>s v t. execute a s = (ResVal v,t) \<longrightarrow> P v)"

private lemma out_seq:
  "outputs Q a \<Longrightarrow> (\<And>x. Q x \<Longrightarrow> outputs P (f x)) \<Longrightarrow> outputs P (bind_v a f)"
  unfolding outputs_def bind_v_def by (fastforce split: prod.splits outcome.splits)

private lemma out_next:
  "(\<And>x. outputs P (f x)) \<Longrightarrow> outputs P (bind_v a f)"
  unfolding outputs_def bind_v_def by (fastforce split: prod.splits outcome.splits)

private lemma out_list:
  assumes "\<And>x. outputs P (f x)"
  shows "outputs (list_all P) (list_v f xs)"
proof (induction xs)
  case Nil then show ?case by (simp add: outputs_def pure_v_def emit_def)
next
  case (Cons x xs)
  show ?case unfolding list_v.simps
    by (rule out_seq[OF assms], rule out_seq[OF Cons.IH]) (simp add: outputs_def pure_v_def emit_def)
qed

private lemma out_value: "P x \<Longrightarrow> outputs P (pure_v x)"
  by (simp add: outputs_def pure_v_def emit_def)
private lemma out_stuck: "outputs P (emit ResStuck)"
  by (simp add: outputs_def emit_def)

private lemma no_borrow_ids:
  "list_all (\<lambda>x. fst (snd x) = None) xs \<Longrightarrow>
    [i. ((i,v),mode,c) \<leftarrow> xs, mode \<noteq> None] = []"
  by (induction xs) (auto split: prod.splits)

lemma move_closure_layout:
  assumes created: "execute (closure_value ge fr True args rt body) s = (ResVal v,t)"
  shows "\<exists>cp ps b fs. v = VClosure (ClosureCode (lexical_module fr) (tenv fr) [] cp ps b) fs"
proof -
  let ?P = "\<lambda>v. \<exists>cp ps b fs. v = VClosure (ClosureCode (lexical_module fr) (tenv fr) [] cp ps b) fs"
  have "outputs ?P (closure_value ge fr True args rt body)"
    unfolding closure_value_def Let_def
    apply (rule out_next)
    apply (rule out_next)
    apply (rule out_seq[where Q="list_all (\<lambda>x. fst (snd x) = None)"])
     apply (rule out_list)
     apply (simp add: capture_mode_def split: prod.split ident.split)
     apply (intro allI impI conjI out_stuck out_next out_value; simp)
    apply (rule out_value)
    by (simp only: no_borrow_ids; blast)
  with created show ?thesis unfolding outputs_def by blast
qed

end


section \<open>Executable validation observes the very same call\<close>

text \<open>The observation includes an internal diagnostic on model memory.
  It is not a measurement of the native program's heap.\<close>

lemma validation_timeout_tag:
  "r = ResTimeout \<Longrightarrow> fst (observe r) = 14"
  by (simp add: observe_def)

lemma validation_observation_stable:
  assumes more: "k \<le> l" and complete: "fst (observe_call k ge name) \<noteq> 14"
  shows "observe_call l ge name = observe_call k ge name"
proof (cases "lookup_symbol (symbols ge) (import_octets name)")
  case None then show ?thesis by (simp add: observe_call_def)
next
  case (Some n)
  note sym = Some
  show ?thesis
  proof (cases "prepare_instance ge [n] []")
    case None then show ?thesis by (simp add: observe_call_def sym)
  next
    case (Some data)
    obtain r s where run: "execute (eval_call_with_types (Suc k) ge [n] [] []) empty_memory = (r,s)"
      by (cases "execute (eval_call_with_types (Suc k) ge [n] [] []) empty_memory") auto
    have completed: "r \<noteq> ResTimeout"
      using complete by (auto simp: observe_call_def sym Some run observe_def split: prod.splits)
    have later: "execute (eval_call_with_types (Suc l) ge [n] [] []) empty_memory = (r,s)"
      using eval_call_with_types_mono[OF Suc_le_mono[THEN iffD2, OF more]] run completed
      unfolding action_mono_def by blast
    show ?thesis by (simp add: observe_call_def sym Some run later)
  qed
qed

lemma validation_batch_stable:
  assumes ok: "validate_batch k files names = Some results"
      and greater: "k \<le> l"
      and complete: "\<forall>row \<in> set results. fst row \<noteq> 14"
  shows "validate_batch l files names = Some results"
proof -
  obtain c where parsed: "parse_crate (map (map_prod (map import_octets) import_octets) files) = Some c"
    using ok by (auto simp: validate_batch_def Let_def bind_eq_Some_conv)
  show ?thesis
  proof (cases "check_definitions (build_genv c)")
    case False
    with parsed ok show ?thesis by (simp add: validate_batch_def)
  next
    case True
    have result: "results = map (observe_call (nat_of_integer k) (build_genv c)) names"
      using ok True parsed by (simp add: validate_batch_def)
    have larger: "nat_of_integer k \<le> nat_of_integer l" using greater by (simp add: nat_of_integer_def integer_less_eq_iff)
    have "map (observe_call (nat_of_integer l) (build_genv c)) names =
        map (observe_call (nat_of_integer k) (build_genv c)) names"
      by (rule map_cong[OF refl], rule validation_observation_stable[OF larger]) (use complete result in auto)
    then show ?thesis by (simp add: validate_batch_def parsed result True)
  qed
qed

lemma validation_library_stable:
  assumes "validate_library_batch k files names = Some results" "k \<le> l"
      and "\<forall>row \<in> set results. fst row \<noteq> 14"
  shows "validate_library_batch l files names = Some results"
  using assms unfolding validate_library_batch_def by (rule validation_batch_stable)

lemma validation_definition_gate:
  assumes parsed: "parse_crate (map (map_prod (map import_octets) import_octets) files) = Some c"
      and row: "validate_batch k files names = Some results"
      and observed: "\<exists>r \<in> set results. fst r \<noteq> 18"
  shows "check_definitions (build_genv c)"
  using assms by (cases "check_definitions (build_genv c)") (auto simp: validate_batch_def Let_def)

lemma validation_stack_retired:
  assumes call: "execute (eval_call_with_types k ge p ts xs) empty_memory = (ResVal v,t)"
  shows "list_all ((=) StackDead) (stack_slots t)"
proof -
  have empty: "length (stack_slots empty_memory) = 0" by (simp add: empty_memory_def)
  have slot: "stack_slots t ! i = StackDead" if "i < length (stack_slots t)" for i
    using instance_new_slots_dead[OF call _ that] that by (simp add: empty)
  show ?thesis using slot by (auto simp: list_all_iff in_set_conv_nth)
qed

lemma validation_bool_exact:
  "observe r = (1,if b then 1 else 0) \<longleftrightarrow> r = ResVal (VBool b)"
  by (cases b; cases r) (auto simp: observe_def split: rval.splits int_ty.splits if_splits)

lemma validation_panic_exact:
  "observe r = (0,0) \<longleftrightarrow> r = ResPanic"
  by (cases r) (auto simp: observe_def split: rval.splits int_ty.splits if_splits)

lemma validation_int_exact:
  "observe r = observe (ResVal (VInt tag i)) \<longleftrightarrow> r = ResVal (VInt tag i)"
  by (cases tag; cases r) (auto simp: observe_def split: rval.splits int_ty.splits if_splits)


lemma validation_row_exact:
  assumes sym: "lookup_symbol (symbols ge) (import_octets name) = Some n"
      and prepared: "prepare_instance ge [n] [] = Some data"
      and obs: "\<And>out. (observe out = (tag,value)) = (out = expected)"
  shows "observe_call k ge name = (tag,value,clean) \<longleftrightarrow>
     (\<exists>s. execute (eval_call_with_types (Suc k) ge [n] [] []) empty_memory = (expected,s) \<and>
          clean = (list_all ((=) StackDead) (stack_slots s) \<and> list_all ((=) HeapDead) (heap_cells s)))"
proof -
  obtain r s where run: "execute (eval_call_with_types (Suc k) ge [n] [] []) empty_memory = (r,s)"
    by (cases "execute (eval_call_with_types (Suc k) ge [n] [] []) empty_memory") auto
  obtain a b where ob: "observe r = (a,b)" by (cases "observe r") auto
  have eq: "(a = tag \<and> b = value) = (r = expected)" using obs[of r] ob by simp
  show ?thesis by (auto simp: observe_call_def sym prepared run ob; use eq in blast)
qed

text \<open>Running independent shards of a batch must preserve the order and
  multiplicity of observations. A reported scalar or panic has a witness
  in the checked execution semantics of the very same input files.\<close>

lemma validation_batch_length:
  assumes "validate_batch k files names = Some rows"
  shows "length rows = length names"
  using assms by (auto simp: validate_batch_def Let_def bind_eq_Some_conv split: if_splits)

lemma validation_batch_append:
  "validate_batch k files (xs @ ys) =
    (do { rs \<leftarrow> validate_batch k files xs;
          ss \<leftarrow> validate_batch k files ys;
          Some (rs @ ss) })"
  by (cases "parse_crate (map (map_prod (map import_octets) import_octets) files)")
     (simp_all add: validate_batch_def Let_def split: if_splits)

lemma validation_call_witness:
  assumes batch: "validate_batch k files names = Some rows"
      and index: "i < length names"
      and row: "rows ! i = (tag,value,clean)"
      and tag: "tag < 14"
      and decode: "\<And>out. (observe out = (tag,value)) = (out = expected)"
  obtains c n data s where
    "parse_crate (map (map_prod (map import_octets) import_octets) files) = Some c"
    "check_definitions (build_genv c)"
    "lookup_symbol (symbols (build_genv c)) (import_octets (names ! i)) = Some n"
    "prepare_instance (build_genv c) [n] [] = Some data"
    "execute (eval_call_with_types (Suc (nat_of_integer k)) (build_genv c) [n] [] [])
        empty_memory = (expected,s)"
    "clean = (list_all ((=) StackDead) (stack_slots s) \<and> list_all ((=) HeapDead) (heap_cells s))"
proof -
  obtain c where parsed: "parse_crate (map (map_prod (map import_octets) import_octets) files) = Some c"
    using batch by (auto simp: validate_batch_def Let_def bind_eq_Some_conv)
  let ?ge = "build_genv c"
  have different: "tag \<noteq> 18" "tag \<noteq> 17" using tag by auto
  have member: "(tag,value,clean) \<in> set rows"
    using validation_batch_length[OF batch] index row by (metis nth_mem)
  have checked: "check_definitions ?ge"
    by (rule validation_definition_gate[OF parsed batch]) (rule bexI[OF _ member], simp add: different)
  have at: "observe_call (nat_of_integer k) ?ge (names ! i) = (tag,value,clean)"
    using batch parsed checked index row by (auto simp: validate_batch_def Let_def)
  obtain n where sym: "lookup_symbol (symbols ?ge) (import_octets (names ! i)) = Some n"
    using at different by (cases "lookup_symbol (symbols ?ge) (import_octets (names ! i))")
      (auto simp: observe_call_def)
  obtain data where prep: "prepare_instance ?ge [n] [] = Some data"
    using at different by (cases "prepare_instance ?ge [n] []")
      (auto simp: observe_call_def sym)
  from validation_row_exact[OF sym prep decode, THEN iffD1, OF at] obtain s where
    run: "execute (eval_call_with_types (Suc (nat_of_integer k)) ?ge [n] [] [])
      empty_memory = (expected,s)"
      and clean: "clean = (list_all ((=) StackDead) (stack_slots s) \<and> list_all ((=) HeapDead) (heap_cells s))"
    by blast
  show thesis by (rule that[OF parsed checked sym prep run clean])
qed

lemma checked_entry_run:
  assumes raw: "\<not> bodies_elaborated ge"
      and prepared: "prepare_instance ge p ts = Some (scope,m,theta,ps,r,b)"
  shows "eval_call_with_types (Suc k) ge p ts xs =
    finish_call (run_body k (eval_fuel k) scope m theta ps b xs)"
  by (rule eval_call_with_types_prepared[OF checked_entry_prepared[OF raw prepared]])

lemma move_expr_layout:
  assumes "execute (eval_expr (Suc k) ge fr (Expr (EClosure True args rt body) (Some T))) s =
             (ResVal v,t)"
  shows "\<exists>cp ps b fs. v = VClosure (ClosureCode (lexical_module fr) (tenv fr) [] cp ps b) fs"
  using assms by (simp add: eval_expr_def eval_step_def eval_expr_step_def
    ) (blast intro: move_closure_layout)

section \<open>Closed validation, after catching a panic\<close>

lemma closed_observation:
  assumes raw: "observe_call k ge name = (tag,v,b)"
  shows "\<exists>c. observe_closed k ge name = (tag,v,c) \<and> (tag \<noteq> 0 \<longrightarrow> c = b)"
proof (cases "lookup_symbol (symbols ge) (import_octets name)")
  case None
  with raw show ?thesis by (rule_tac x=b in exI) (auto simp: observe_call_def observe_closed_def)
next
  case (Some n)
  note sym = Some
  show ?thesis
  proof (cases "prepare_instance ge [n] []")
    case None
    with raw sym show ?thesis by (rule_tac x=b in exI) (auto simp: observe_call_def observe_closed_def)
  next
    case (Some entry)
    obtain out s where run: "execute (eval_call_with_types (Suc k) ge [n] [] []) empty_memory = (out,s)"
      by fastforce
    obtain a d where pair: "observe out = (a,d)" by fastforce
    have obs: "tag = a \<and> v = d \<and> b = (list_all ((=) StackDead) (stack_slots s) \<and> list_all ((=) HeapDead) (heap_cells s))"
      using raw by (simp add: observe_call_def sym Some run pair)
    show ?thesis
    proof (cases "out = ResPanic")
      case True
      have "a = 0" using pair True by (simp add: observe_def)
      then show ?thesis using obs True pair by (auto simp: observe_closed_def sym Some unwind_boundary_def run)
    next
      case False
      have "execute (unwind_boundary (eval_call_with_types (Suc k) ge [n] [] [])) empty_memory = (out,s)"
        by (cases out) (auto simp: unwind_boundary_def run False)
      with obs show ?thesis by (rule_tac x=b in exI) (auto simp: observe_closed_def sym Some pair)
    qed
  qed
qed


text \<open>The caller's slot and allocation survive. The callee's live box is released.
  An unreachable allocation stays visible to the leak detector. A pending Rc
  drops one handle, not both. These are concrete checks on the actual store.\<close>

lemma unwind_caller_box:
  "execute (unwind_boundary (Action (\<lambda>_. (ResPanic,
       \<lparr>stack_slots = [StackValue (VBox 0), StackValue (VBox 1)],
        heap_cells = [BoxValue VUnit, BoxValue VUnit]\<rparr>))))
       \<lparr>stack_slots = [StackValue (VBox 0)], heap_cells = [BoxValue VUnit]\<rparr>
    = (ResPanic :: unit outcome,
       \<lparr>stack_slots = [StackValue (VBox 0), StackDead], heap_cells = [BoxValue VUnit, HeapDead]\<rparr>)"
  by eval

lemma unwind_orphan_visible:
  "execute (unwind_boundary (Action (\<lambda>_. (ResPanic,
       \<lparr>stack_slots = [], heap_cells = [BoxValue VUnit]\<rparr>)))) empty_memory
    = (ResPanic :: unit outcome, \<lparr>stack_slots = [], heap_cells = [BoxValue VUnit]\<rparr>)"
  by eval

lemma unwind_pending_rc:
  "execute (protect_operand (VRc 0) (emit ResPanic))
       \<lparr>stack_slots = [StackValue (VRc 0)], heap_cells = [RcValue 2 VUnit]\<rparr>
    = (ResPanic :: unit outcome, \<lparr>stack_slots = [StackValue (VRc 0)], heap_cells = [RcValue 1 VUnit]\<rparr>)"
  by eval

end
