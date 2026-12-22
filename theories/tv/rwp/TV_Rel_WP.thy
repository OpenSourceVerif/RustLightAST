theory TV_Rel_WP
imports "RustLight_TV.TV_Next"
begin

text \<open>e is the value of the open HOL term. The initial store is frozen at entry.
  Normal termination is eventual success for all sufficiently large fuel.\<close>
definition total_wp where "total_wp A Q s \<longleftrightarrow> reaches A s Q"
definition rwp where "rwp e A Q s \<longleftrightarrow> total_wp A (Q s e) s"
definition rel_hoare where
 "rel_hoare P e A Q \<longleftrightarrow> (\<forall>s. P s \<longrightarrow> (\<exists>v t. runs A s v t \<and> Q s e v t))"

lemma rel_iff: "rel_hoare P e A Q \<longleftrightarrow> (\<forall>s. P s \<longrightarrow> rwp e A Q s)"
 unfolding rel_hoare_def rwp_def total_wp_def reaches_def by simp
lemma weakest: "rel_hoare P e A Q \<Longrightarrow> P s \<Longrightarrow> rwp e A Q s"
 by (simp add: rel_iff)
lemma rel_intro: "(\<And>s. P s \<Longrightarrow> rwp e A Q s) \<Longrightarrow> rel_hoare P e A Q"
 by (simp add: rel_iff)
lemma wp_sound: "reaches A s (Q s e) \<Longrightarrow> rwp e A Q s"
 by (simp add: rwp_def total_wp_def)
lemma wp_elim: "rwp e A Q s \<Longrightarrow> reaches A s (Q s e)"
 by (simp add: rwp_def total_wp_def)
lemma rwp_bind:
 "total_wp A (\<lambda>x t. total_wp (\<lambda>k. B k x) (Q s e) t) s \<Longrightarrow>
  rwp e (\<lambda>k. bind_v (A k) (B k)) Q s"
 unfolding rwp_def total_wp_def by (rule reaches_bind)
lemma rel_bind:
 assumes a: "rel_hoare P e A R"
     and b: "\<And>s x t. P s \<Longrightarrow> R s e x t \<Longrightarrow> rwp (f e) (\<lambda>k. B k x) (\<lambda>_. Q s) t"
 shows "rel_hoare P (f e) (\<lambda>k. bind_v (A k) (B k)) Q"
 apply (rule rel_intro, rule rwp_bind)
 unfolding total_wp_def
 apply (rule reaches_weaken[OF wp_elim[OF weakest[OF a]]], assumption)
 using b unfolding rwp_def total_wp_def by blast
text \<open>Instantiate the recursive or callee specification. Its precondition
  must hold in the actual intermediate store, and every permitted result
  must establish the continuation.\<close>
lemma wp_spec:
 assumes spec: "rel_hoare P e A R"
     and pre: "P s"
     and post: "\<And>v t. R s e v t \<Longrightarrow> Q v t"
 shows "reaches A s Q"
 by (rule reaches_weaken[OF wp_elim[OF weakest[OF spec pre]] post])
lemma rel_api:
 "fn_refinement g path f S \<longleftrightarrow>
  (\<forall>x vs. rel_hoare (fn_pre S x vs) (f x) (\<lambda>k. eval_call k g path vs)
     (\<lambda>s y. fn_post S x y vs s))"
 unfolding fn_refinement_def rel_hoare_def reaches_def by simp
lemma rel_entry:
 "target_covered C S \<Longrightarrow>
  (\<And>x vs. rel_hoare (fn_pre S x vs) (f x) (\<lambda>k. eval_call k g path vs)
       (\<lambda>s y. fn_post S x y vs s)) \<Longrightarrow> validates_entry g path C f S"
 by (simp add: validates_entry_def rel_api)

text \<open>Proved sufficient rules. No axiom about which branch is taken.\<close>
definition choose_wp where "choose_wp b L R \<longleftrightarrow> (if b then L else R)"
lemma chooseI: "(b \<Longrightarrow> L) \<Longrightarrow> (\<not>b \<Longrightarrow> R) \<Longrightarrow> choose_wp b L R"
 by (auto simp: choose_wp_def)
fun as_bool where
 "as_bool (VBool b) Q = Q b"
| "as_bool _ Q = False"
lemma boolE: "as_bool v Q \<Longrightarrow> \<exists>b. v = VBool b \<and> Q b"
 by (cases v) auto
lemma wp_or:
 "tv_expr_at g fr l s (\<lambda>v t. as_bool v (\<lambda>b. choose_wp b (Q (VBool True) t)
   (tv_expr_at g fr r t (\<lambda>w u. \<exists>c. w = VBool c \<and> Q w u)))) \<Longrightarrow>
   tv_expr_at g fr (Expr (EBinOp OpOr l r) (Some ty)) s Q"
 apply (rule tv_short_or, erule reaches_weaken)
 by (drule boolE, auto simp: choose_wp_def split: if_splits dest: boolE)
lemma wp_and:
 "tv_expr_at g fr l s (\<lambda>v t. as_bool v (\<lambda>b. choose_wp b
   (tv_expr_at g fr r t (\<lambda>w u. \<exists>c. w = VBool c \<and> Q w u)) (Q (VBool False) t))) \<Longrightarrow>
   tv_expr_at g fr (Expr (EBinOp OpAnd l r) (Some ty)) s Q"
 apply (rule tv_short_and, erule reaches_weaken)
 by (drule boolE, auto simp: choose_wp_def split: if_splits dest: boolE)
lemma wp_if:
 "tv_expr_at g fr c s (\<lambda>v u. as_bool v (\<lambda>b. choose_wp b
    (tv_block_at g fr yes (cleanup_from (length (stack_slots s)) u) Q)
    (tv_expr_at g fr no (cleanup_from (length (stack_slots s)) u) Q))) \<Longrightarrow>
  tv_expr_at g fr (Expr (EIf c yes (Some no)) (Some ty)) s Q"
 apply (rule tv_if, erule reaches_weaken)
 by (drule boolE, auto simp: choose_wp_def Let_def split: if_splits)
lemma wp_arm:
  "tv_pattern_at ge pat ty p s (\<lambda>plan t. case plan of
      None \<Rightarrow> tv_arms_at ge fr p ty rest t Q
    | Some bs \<Rightarrow> reaches (\<lambda>_. commit_bindings ge bs) t
       (\<lambda>owned u. tv_expr_at ge (enter_scope fr owned) e u
       (\<lambda>v z. Q v (cleanup_from (length (stack_slots t)) z)))) \<Longrightarrow>
    tv_arms_at ge fr p ty (Arm pat None e # rest) s Q"
  apply (rule arms_stepI, simp add: eval_arms_step_def tv_selectors, rule reaches_bind,
      erule reaches_weaken)
  subgoal for plan t apply (cases plan, simp, simp)
    apply (rule reaches_bind, rule reaches_scope, simp)
    apply (rule reaches_scope, rule reaches_bind, assumption)
    done
  done
lemma wp_many:
 assumes ctx: "prepare_call g p [] = Some (env,m,[],params,body)"
 and args: "reaches (\<lambda>k. bind_args k env params xs) s
    (\<lambda>bs t. tv_block_at env (enter_scope (empty_frame\<lparr>lexical_module := m\<rparr>) bs)
      body t (\<lambda>v u. Q v (cleanup_from (length (stack_slots s)) u)))"
 shows "tv_call_at g p xs s Q"
 apply (rule call_stepI, simp only: eval_call_step_def ctx option.case prod.case run_body_def)
 apply (rule reaches_catch, rule reaches_bind)
 using args unfolding eval_block_def by (simp add: empty_frame_def)
lemma path_direct:
  assumes lookup: "function_context ge p \<noteq> None"
    and args: "tv_args_at ge fr es s (\<lambda>vs t. tv_call_at ge p vs t Q)"
  shows "tv_expr_at ge fr
    (Expr (ECall (Expr (EPath (PathRef raw (Some p)) []) (Some ft)) [] es) (Some ty)) s Q"
proof -
  obtain env m decl where d: "function_context ge p = Some (env,m,decl)" using lookup by auto
  have funval: "tv_expr_at ge fr (Expr (EPath (PathRef raw (Some p)) []) (Some ft)) s
    (\<lambda>v t. v = VFunction p \<and> t = s)"
    by (rule expr_stepI) (simp add: eval_expr_step_def eval_path_def Let_def d)
  show ?thesis
    apply (rule expr_stepI, simp add: eval_expr_step_def Let_def tv_selectors d)
    apply (rule reaches_bind, rule reaches_weaken[OF funval], elim conjE)
    apply (simp, rule reaches_bind, simp only: reaches_operands)
    using args unfolding eval_call_def by assumption
qed
lemma all_exec:
  "(\<And>k. execute (A k) s = (ResVal v,t)) \<Longrightarrow> Q v t \<Longrightarrow> reaches A s Q"
  unfolding reaches_def runs_def by blast
end
