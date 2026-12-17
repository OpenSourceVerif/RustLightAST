theory TV_Trait_Test
  imports TV_Operations
begin

section \<open>Static target chosen for each required call at the specialized type\<close>

datatype (plugins del: quickcheck_full_exhaustive quickcheck_narrowing) method_slot = OneFn | ZeroFn
type_synonym methods = "method_slot \<Rightarrow> path_id"
type_synonym 'a method_post = "'a \<Rightarrow> memory \<Rightarrow> rval \<Rightarrow> memory \<Rightarrow> bool"

definition method_partial :: "genv \<Rightarrow> path_id \<Rightarrow> 'a method_post \<Rightarrow> 'a \<Rightarrow> bool" where
  "method_partial ge p Q a \<longleftrightarrow> (\<forall>s k r t. run_action (eval_call k ge p []) s = (r,t)
                             \<longrightarrow> safe_outcome (Q a s) r t)"

definition partial_methods :: "genv \<Rightarrow> methods \<Rightarrow> 'a::zero_neq_one method_post \<Rightarrow> bool" where
  "partial_methods ge D Q \<longleftrightarrow> method_partial ge (D OneFn) Q 1 \<and> method_partial ge (D ZeroFn) Q 0"

text \<open>A resolved indirect dependency becomes an ordinary direct call.\<close>
definition direct where
  "direct ty p = Expr (ECall (Expr (EPath (PathRef p (Some p)) []) (Some (TyDynFn [] ty))) [] [])
        (Some ty)"

lemma direct_run:
  assumes link: "function_context ge p \<noteq> None"
  shows "run_action (eval_expr (Suc (Suc k)) ge fr (direct ty p)) s =
         run_action (eval_call (Suc k) ge p []) s"
proof -
  obtain g m f where E: "function_context ge p = Some (g,m,f)" using link by auto
  show ?thesis by (simp add: eval_expr_def timeout_evaluator_def eval_call_def eval_step_def direct_def eval_expr_step_def
     bind_v_def pure_v_def emit_def E Let_def eval_path_def)
qed

lemma direct_safe:
  assumes ok: "method_partial ge p Q a" and link: "function_context ge p \<noteq> None"
      and run: "run_action (eval_expr n ge fr (direct ty p)) s = (r,t)"
  shows "safe_outcome (Q a s) r t"
proof (cases n)
  case 0 with run show ?thesis by (simp add: eval_expr_def timeout_evaluator_def emit_def)
next
  case (Suc m)
  show ?thesis
  proof (cases m)
    case 0 with Suc run show ?thesis by (simp add: eval_expr_def timeout_evaluator_def eval_step_def direct_def
      eval_expr_step_def bind_v_def emit_def pure_v_def Let_def link)
  next
    case (Suc k)
    have "n = Suc (Suc k)" using \<open>n = Suc m\<close> Suc by simp
    with run have "run_action (eval_call (Suc k) ge p []) s = (r,t)" by (simp add: direct_run[OF link])
    with ok show ?thesis unfolding method_partial_def by blast
  qed
qed

lemma of_bool_selected:
  assumes ok: "partial_methods ge D Q" and link: "\<And>i. function_context ge (D i) \<noteq> None"
      and run: "run_action (eval_expr n ge fr (direct ty (D (if b then OneFn else ZeroFn)))) s = (r,t)"
  shows "safe_outcome (Q (of_bool b) s) r t"
  using run ok unfolding partial_methods_def by (cases b; simp; meson direct_safe link)

section \<open>Concrete specialized methods corresponding to Arith.rs\<close>

abbreviation nat_ty where "nat_ty \<equiv> TyAdt (PathRef [0] (Some [0])) []"
abbreviation vr where "vr n \<equiv> PathRef [0,n] (Some [0,n])"
abbreviation zval where "zval \<equiv> VCtor [0] 1 []"
abbreviation oval where "oval s \<equiv> VCtor [0] 2 [VBox (length (heap_cells s))]"
abbreviation extended where "extended s \<equiv> s\<lparr>heap_cells := heap_cells s @ [Alive zval]\<rparr>"
definition zexpr where "zexpr = Expr (EPath (vr 1) []) (Some nat_ty)"
definition oexpr where
  "oexpr = Expr (ECtor (vr 2) [] [Expr (EBoxNew None zexpr) (Some (TyBox nat_ty))]) (Some nat_ty)"
definition mfn where "mfn n e = FnDecl [] Pub (FnSig n [] [] (Some nat_ty) []) (Body [] (Some e))"
definition envN where
  "envN = linked_genv (Crate (SymTab (map source_bytes [''Nat'', ''ZeroNata'', ''Suc'', ''zero'', ''one'']))
       [Module [] [IEnum [Derive [DClone]] Pub 0 [] [] [(1,FUnit),(2,FTuple [(Priv,TyBox nat_ty)])],
          IFn (mfn 3 zexpr), IFn (mfn 4 oexpr)]])"
fun nat_methods where "nat_methods ZeroFn = [3]" | "nat_methods OneFn = [4]"

definition resultN :: "nat method_post" where
  "resultN n s v t \<longleftrightarrow> (n = 0 \<and> v = zval \<and> t = s) \<or> (n = 1 \<and> v = oval s \<and> t = extended s)"

lemma ids:
  "(2::ast_index) \<noteq> 1" "(3::ast_index) \<noteq> 4" "(4::ast_index) \<noteq> 3" "(1::ast_index) \<noteq> 2"
  by code_simp+

lemma nat_link: "function_context envN (nat_methods i) \<noteq> None"
  by (cases i; simp add: function_context_def envN_def linked_genv_def mfn_def Let_def ids)
lemma run_zero: "run_action (eval_call 3 envN [3] []) s = (ResVal zval,s)"
  by (simp add: eval_call_def numeral_eq_Suc eval_step_def finish_call_def cleanup_from_def retire_from_def eval_call_step_def prepare_call_def run_body_def bind_args_def eval_block_step_def scoped_def
    eval_expr_step_def zexpr_def envN_def linked_genv_def linked_context_def eval_path_def mfn_def function_context_def ids
    bind_v_def catch_return_def pure_v_def emit_def Let_def)
lemma run_one: "run_action (eval_call 5 envN [4] []) s = (ResVal (oval s),extended s)"
  by (simp add: eval_call_def numeral_eq_Suc eval_step_def finish_call_def cleanup_from_def retire_from_def eval_call_step_def prepare_call_def run_body_def bind_args_def eval_block_step_def scoped_def
    eval_expr_step_def zexpr_def oexpr_def envN_def linked_genv_def linked_context_def eval_path_def mfn_def function_context_def ids
    bind_v_def catch_return_def alloc_heap_def pure_v_def emit_def Let_def)

lemma method_by_run:
  assumes good: "\<And>s. run_action (eval_call n ge p []) s = (ResVal (v s),t s)"
      and post: "\<And>s. Q a s (v s) (t s)"
  shows "method_partial ge p Q a"
proof (unfold method_partial_def, intro allI impI)
  fix s k r u assume E: "run_action (eval_call k ge p []) s = (r,u)"
  show "safe_outcome (Q a s) r u"
    by (rule mono_safe_witness[where A="\<lambda>k. eval_call k ge p []", OF _ good _ _ E])
      (auto simp: post intro: eval_call_mono)
qed

theorem nat_partial_methods: "partial_methods envN nat_methods resultN"
proof -
  have Z: "method_partial envN [3] resultN 0"
    by (rule method_by_run[where v="\<lambda>_. zval" and t=id and n=3]) (simp_all add: run_zero resultN_def)
  have O: "method_partial envN [4] resultN 1"
    by (rule method_by_run[where v="\<lambda>s. oval s" and t="\<lambda>s. extended s" and n=5]) (simp_all add: run_one resultN_def)
  show ?thesis using Z O by (simp add: partial_methods_def)
qed

fun swapped where "swapped OneFn = [3]" | "swapped ZeroFn = [4]"
lemma swapped_links: "function_context envN (swapped i) \<noteq> None"
  using nat_link[of OneFn] nat_link[of ZeroFn] by (cases i) simp_all

theorem wrong_target_rejected: "\<not> partial_methods envN swapped resultN"
proof
  assume h: "partial_methods envN swapped resultN"
  then have no: "method_partial envN [3] resultN 1" by (simp add: partial_methods_def)
  have "safe_outcome (resultN 1 empty_memory) (ResVal zval) empty_memory"
    using no run_zero[of empty_memory] unfolding method_partial_def by blast
  then show False by (simp add: resultN_def ids)
qed

text \<open>Both calls return the same concrete object in the same memory.\<close>
lemma collapsed_cannot_refine:
  fixes R :: "rval \<Rightarrow> 'a::zero_neq_one \<Rightarrow> bool"
  assumes single: "\<And>v a b. R v a \<Longrightarrow> R v b \<Longrightarrow> a = b"
  shows "\<not> (R v (of_bool True) \<and> R v (of_bool False))"
  using single[of v 1 0] by auto

section \<open>Both arms of the resolved match in of_bool with arbitrary remaining arms\<close>

definition bool_arms where
  "bool_arms ty D rest =
    Arm (PLit (LBool True)) None (direct ty (D OneFn)) #
    Arm (PLit (LBool False)) None (direct ty (D ZeroFn)) # rest"

lemma direct_scope:
  assumes link: "function_context ge p \<noteq> None"
  shows "run_action (local_scope (eval_expr n ge fr (direct ty p))) s =
    run_action (eval_expr n ge fr (direct ty p)) s"
proof (cases n)
  case 0 then show ?thesis by (simp add: scoped_def eval_expr_def timeout_evaluator_def emit_def)
next
  case (Suc m)
  show ?thesis
  proof (cases m)
    case 0 with Suc show ?thesis by (simp add: scoped_def eval_expr_def timeout_evaluator_def eval_step_def direct_def
      eval_expr_step_def bind_v_def emit_def pure_v_def Let_def link)
  next
    case (Suc k)
    have n: "n = Suc (Suc k)" using \<open>n = Suc m\<close> Suc by simp
    have no_escape: "\<And>v. run_action (eval_call (Suc k) ge p []) s \<noteq> (ResReturn v,t)"
                  "run_action (eval_call (Suc k) ge p []) s \<noteq> (ResBreak,t)"
                  "run_action (eval_call (Suc k) ge p []) s \<noteq> (ResContinue,t)" for t
      by (auto simp: eval_call_def eval_step_def finish_call_def eval_call_step_def run_body_def
        link catch_return_def emit_def split: option.splits prod.splits outcome.splits)
    show ?thesis by (auto simp: n scoped_def Let_def direct_run[OF link] cleanup_returned no_escape
      split: prod.splits outcome.splits)
  qed
qed

lemma arm_reduction:
  assumes link: "function_context ge (D (if b then OneFn else ZeroFn)) \<noteq> None"
    and read: "run_action (read_place p) s = (ResVal (VBool b),s)"
  shows "run_action (eval_arms (Suc (Suc (Suc k))) ge fr p TyBool (bool_arms ty D rest)) s =
    run_action (eval_expr (if b then Suc (Suc k) else Suc k) ge fr
       (direct ty (D (if b then OneFn else ZeroFn)))) s"
proof -
  have eq: "run_action (eval_arms (Suc (Suc (Suc k))) ge fr p TyBool (bool_arms ty D rest)) s =
    run_action (local_scope (eval_expr (if b then Suc (Suc k) else Suc k) ge fr
       (direct ty (D (if b then OneFn else ZeroFn))))) s"
    by (cases b; simp add: eval_arms_def eval_expr_def timeout_evaluator_def eval_step_def eval_arms_step_def scoped_def
      bool_arms_def read bind_v_def pure_v_def emit_def commit_bindings_def literal_val_def Let_def)
  show ?thesis by (simp only: eq direct_scope[OF link])
qed

theorem of_bool_match:
  assumes ok: "partial_methods ge D Q"
      and link: "\<And>i. function_context ge (D i) \<noteq> None"
      and read: "run_action (read_place p) s = (ResVal (VBool b),s)"
      and obs: "run_action (eval_arms k ge fr p TyBool (bool_arms ty D rest)) s = (r,t)"
  shows "safe_outcome (Q (of_bool b) s) r t"
proof (cases "r = ResTimeout")
  case True then show ?thesis by simp
next
  case False
  have mono: "action_mono (eval_arms k ge fr p TyBool (bool_arms ty D rest))
       (eval_arms (Suc (Suc (Suc k))) ge fr p TyBool (bool_arms ty D rest))"
    by (rule eval_arms_mono) simp
  have big: "run_action (eval_arms (Suc (Suc (Suc k))) ge fr p TyBool (bool_arms ty D rest)) s = (r,t)"
    using mono obs False unfolding action_mono_def by blast
  show ?thesis by (rule of_bool_selected[OF ok link big[unfolded arm_reduction[where D=D and b=b, OF link read]]])
qed
lemmas of_bool_nat = of_bool_match[OF nat_partial_methods nat_link, where ty=nat_ty]

lemma swapped_wrong_normal_result:
  assumes read: "run_action (read_place p) s = (ResVal (VBool True),s)"
  shows "run_action (eval_arms 5 envN fr p TyBool (bool_arms nat_ty swapped rest)) s = (ResVal zval,s)"
      and "\<not> resultN (of_bool True) s zval s"
proof -
  have n: "(5::nat) = Suc (Suc (Suc (Suc (Suc 0))))" by simp
  have L: "function_context envN [3] \<noteq> None" using nat_link[of ZeroFn] by simp
  have selected: "function_context envN (swapped (if True then OneFn else ZeroFn)) \<noteq> None"
    using L by simp
  show "run_action (eval_arms 5 envN fr p TyBool (bool_arms nat_ty swapped rest)) s = (ResVal zval,s)"
    by (simp only: n arm_reduction[where D=swapped and b=True, OF selected read] if_True swapped.simps direct_run[OF L])
       (use run_zero[of s] in \<open>simp add: numeral_eq_Suc\<close>)
  show "\<not> resultN (of_bool True) s zval s" by (simp add: resultN_def ids)
qed

section \<open>What a permitted panic means for an unimplemented method\<close>

definition stub_env where
  "stub_env = linked_genv (Crate (SymTab (map source_bytes [''Nat'', ''ZeroNata'', ''Suc'', ''zero'', ''one'']))
       [Module [] [IEnum [Derive [DClone]] Pub 0 [] [] [(1,FUnit),(2,FTuple [(Priv,TyBox nat_ty)])],
          IFn (mfn 4 (Expr (EPanic None) (Some TyNever)))]])"

lemma panic_run: "run_action (eval_call 3 stub_env [4] []) s = (ResPanic,s)"
  by (simp add: eval_call_def numeral_eq_Suc eval_step_def finish_call_def cleanup_from_def retire_from_def eval_call_step_def prepare_call_def run_body_def bind_args_def eval_block_step_def scoped_def
    eval_expr_step_def stub_env_def linked_genv_def linked_context_def eval_path_def mfn_def function_context_def
    bind_v_def catch_return_def pure_v_def emit_def Let_def)

theorem panic_meets_any_post: "method_partial stub_env [4] Q a"
proof (unfold method_partial_def, intro allI impI)
  fix s k r t assume obs: "run_action (eval_call k stub_env [4] []) s = (r,t)"
  show "safe_outcome (Q a s) r t"
    by (rule mono_safe_witness[where A="\<lambda>n. eval_call n stub_env [4] []", OF _ panic_run _ _ obs])
      (auto intro: eval_call_mono)
qed

theorem panic_has_no_normal_result:
  "\<not> (\<exists>n v t. run_action (eval_call n stub_env [4] []) s = (ResVal v,t))"
proof
  assume "\<exists>n v t. run_action (eval_call n stub_env [4] []) s = (ResVal v,t)"
  then obtain n v t where E: "run_action (eval_call n stub_env [4] []) s = (ResVal v,t)" by blast
  have "safe_outcome (\<lambda>_ _. False) (ResVal v) t"
    using E panic_meets_any_post[where Q="\<lambda>(_::unit) _ _ _. False" and a="()"] unfolding method_partial_def by blast
  then show False by simp
qed

section \<open>Normal termination for the selected methods and both callers\<close>

definition method_spec :: "'a method_post \<Rightarrow> (unit,'a) fn_spec" where
  "method_spec Q = \<lparr>fn_domain = (\<lambda>_. True), input_rel = (\<lambda>_ xs _. xs = []),
     output_rel = (\<lambda>a _ s. Q a s), effects = (\<lambda>_ _ _ _ _. True)\<rparr>"

definition method_total where
  "method_total ge p Q a \<longleftrightarrow> selected_method ge (Some p) (\<lambda>xs _. xs = [])
      (\<lambda>_::unit. a) (method_spec Q)"

lemma method_total_iff:
  "method_total ge p Q a \<longleftrightarrow> function_context ge p \<noteq> None \<and>
       (\<forall>s. tv_call_at ge p [] s (Q a s))"
  by (auto simp: method_total_def selected_method_def validates_entry_def target_covered_def
    method_spec_def fn_pre_def fn_refinement_def fn_post_def[abs_def])

definition implements :: "genv \<Rightarrow> methods \<Rightarrow> 'a::zero_neq_one method_post \<Rightarrow> bool" where
  "implements ge D Q \<longleftrightarrow> method_total ge (D OneFn) Q 1 \<and> method_total ge (D ZeroFn) Q 0"

lemma method_total_partial:
  "method_total ge p Q a \<Longrightarrow> method_partial ge p Q a"
  unfolding method_total_iff method_partial_def
  by (intro allI impI, rule reaches_safe[where A="\<lambda>k. eval_call k ge p []"],
      erule eval_call_mono, blast, assumption)

theorem nat_implements: "implements envN nat_methods resultN"
proof -
  have z: "tv_call_at envN [3] [] s (resultN 0 s)" for s
    by (rule reaches_from_run, rule runs_monoI[where n=3])
       (auto simp: run_zero resultN_def intro: eval_call_mono)
  have one: "tv_call_at envN [4] [] s (resultN 1 s)" for s
    by (rule reaches_from_run, rule runs_monoI[where n=5])
       (auto simp: run_one resultN_def intro: eval_call_mono)
  show ?thesis using nat_link[of OneFn] nat_link[of ZeroFn]
    by (simp only: implements_def method_total_iff nat_methods.simps z one, blast)
qed

theorem swapped_rejected:
  "\<not> implements envN swapped resultN"
  using wrong_target_rejected unfolding implements_def partial_methods_def
  by (blast intro: method_total_partial)

theorem panic_rejected:
  "\<not> method_total stub_env [4] Q a"
  unfolding method_total_iff reaches_def
  using panic_has_no_normal_result[of empty_memory] by (blast dest: runsE)

theorem of_bool_total:
  assumes ok: "implements ge D Q"
    and read: "run_action (read_place p) s = (ResVal (VBool b),s)"
  shows "tv_arms_at ge fr p TyBool (bool_arms ty D rest) s (Q (of_bool b) s)"
proof -
  let ?path = "D (if b then OneFn else ZeroFn)"
  have call: "method_total ge ?path Q (of_bool b)"
    using ok by (cases b; simp add: implements_def)
  then have link: "function_context ge ?path \<noteq> None"
    and success: "tv_call_at ge ?path [] s (Q (of_bool b) s)"
    unfolding method_total_iff by blast+
  obtain n v t where result: "\<forall>k\<ge>n. run_action (eval_call k ge ?path []) s = (ResVal v,t)"
    and post: "Q (of_bool b) s v t" using success unfolding reaches_def runs_def by blast
  have run: "run_action (eval_arms (Suc (Suc (Suc (Suc n)))) ge fr p TyBool
       (bool_arms ty D rest)) s = (ResVal v,t)"
    unfolding arm_reduction[where D=D and b=b, OF link read]
    using result link by (cases b) (simp_all add: direct_run)
  show ?thesis by (rule reaches_from_run, rule runs_monoI[where n="Suc (Suc (Suc (Suc n)))"], rule run, erule eval_arms_mono, rule post)
qed

lemmas of_bool_nat_total = of_bool_total[OF nat_implements, where ty=nat_ty]

end
