theory TV_Fn_Spec
  imports TV_Refine
begin

section \<open>A HOL function as the specification of a RustLight entry point\<close>

text \<open>The general record supports writeback and input-dependent effects.
  TV_Interface defines return_spec and execution_refinement for generated
  entries whose mathematical result is carried by the return value.\<close>

record ('a, 'b) fn_spec =
  fn_domain :: "'a \<Rightarrow> bool"
  input_rel :: "'a \<Rightarrow> rval list \<Rightarrow> memory \<Rightarrow> bool"
  output_rel :: "'b \<Rightarrow> rval list \<Rightarrow> memory \<Rightarrow> rval \<Rightarrow> memory \<Rightarrow> bool"
  effects :: "'a \<Rightarrow> rval list \<Rightarrow> memory \<Rightarrow> rval \<Rightarrow> memory \<Rightarrow> bool"

definition fn_pre where
  "fn_pre S x vs s \<longleftrightarrow> fn_domain S x \<and> input_rel S x vs s"

definition fn_post where
  "fn_post S x y vs s v t \<longleftrightarrow> output_rel S y vs s v t \<and> effects S x vs s v t"

definition fn_refinement where
  "fn_refinement ge p f S \<longleftrightarrow> (\<forall>x vs s. fn_pre S x vs s \<longrightarrow>
     tv_call_at ge p vs s (fn_post S x (f x) vs s))"

text \<open>Both judgments retain the actual initial state of each call.\<close>

lemma fn_refinement_iff:
  "fn_refinement ge p f S \<longleftrightarrow> (\<forall>x.
     fn_refines ge p (fn_pre S x) (fn_post S x (f x)))"
  unfolding fn_refinement_def fn_refines_def by blast

lemma fn_refinementI:
  assumes "\<And>x vs s. fn_domain S x \<Longrightarrow> input_rel S x vs s \<Longrightarrow>
    tv_call_at ge p vs s (fn_post S x (f x) vs s)"
  shows "fn_refinement ge p f S"
  unfolding fn_refinement_def fn_pre_def using assms by blast

lemma fn_refinementD:
  assumes "fn_refinement ge p f S" "fn_pre S x vs s"
  shows "tv_call_at ge p vs s (fn_post S x (f x) vs s)"
  using assms unfolding fn_refinement_def by blast

lemma fn_refinement_fuel:
  "fn_refinement ge p f S \<longleftrightarrow> (\<forall>x vs s. fn_pre S x vs s \<longrightarrow>
    (\<exists>k v t. run (eval_call k ge p vs) s = (ResVal v,t) \<and>
      fn_post S x (f x) vs s v t))"
  by (simp only: fn_refinement_def reaches_iff_ex[OF eval_call_mono])

definition partial_refinement where
  "partial_refinement ge p f S \<longleftrightarrow> (\<forall>x.
     fn_refines_safe ge p (fn_pre S x) (fn_post S x (f x)))"

lemma partial_refinement_observation:
  "partial_refinement ge p f S \<Longrightarrow> fn_pre S x vs s \<Longrightarrow>
    run (eval_call k ge p vs) s = (r,t) \<Longrightarrow>
    safe_outcome (fn_post S x (f x) vs s) r t"
  unfolding partial_refinement_def fn_refines_safe_def by blast

lemma fn_refinement_partial:
  "fn_refinement ge p f S \<Longrightarrow> partial_refinement ge p f S"
  unfolding fn_refinement_iff partial_refinement_def
  by (blast intro: fn_total_implies_safe)

text \<open>Determinism across fuel bounds makes every completed observation
  agree with the normal result. A single timeout says nothing about divergence.\<close>

lemma fn_refinement_observation:
  assumes ref: "fn_refinement ge p f S" and pre: "fn_pre S x vs s"
    and obs: "run (eval_call k ge p vs) s = (r,t)" and finished: "r \<noteq> ResTimeout"
  shows "\<exists>v. r = ResVal v \<and> fn_post S x (f x) vs s v t"
proof -
  obtain w u where run: "exec (\<lambda>k. eval_call k ge p vs) s w u"
    and post: "fn_post S x (f x) vs s w u"
    using fn_refinementD[OF ref pre] unfolding reaches_def by blast
  obtain n where stable: "\<forall>i\<ge>n. run (eval_call i ge p vs) s = (ResVal w,u)"
    using run unfolding exec_def by blast
  have "run (eval_call (max k n) ge p vs) s = (r,t)"
    using eval_call_mono[of k "max k n" ge p vs] max.cobounded1[of k n] obs finished
    unfolding action_mono_def by blast
  moreover have "run (eval_call (max k n) ge p vs) s = (ResVal w,u)"
    using stable by simp
  ultimately show ?thesis using post by auto
qed

section \<open>Interface coverage for a fixed, monomorphic entry\<close>

text \<open>The public call predicate C is supplied independently of the relations.
  It describes the calls promised normal completion, including any numeric
  bounds. Execution refinement applies to related input pairs. The legacy
  validates_entry judgment adds target coverage. Full validation also
  requires a separate proof of source coverage for the same interface.\<close>

type_synonym call_scope = "rval list \<Rightarrow> memory \<Rightarrow> bool"

definition target_covered :: "call_scope \<Rightarrow> ('a,'b) fn_spec \<Rightarrow> bool" where
  "target_covered C S \<longleftrightarrow> (\<forall>vs s. C vs s \<longrightarrow> (\<exists>x. fn_pre S x vs s))"

definition source_covered :: "call_scope \<Rightarrow> ('a,'b) fn_spec \<Rightarrow> bool" where
  "source_covered C S \<longleftrightarrow> (\<forall>x. fn_domain S x \<longrightarrow> (\<exists>vs s. C vs s \<and> input_rel S x vs s))"

definition validates_entry where
  "validates_entry ge p C f S \<longleftrightarrow> target_covered C S \<and> fn_refinement ge p f S"

lemma validates_entryI:
  "target_covered C S \<Longrightarrow> fn_refinement ge p f S \<Longrightarrow> validates_entry ge p C f S"
  unfolding validates_entry_def by blast

theorem validated_call:
  assumes entry: "validates_entry ge p C f S" and call: "C vs s"
  obtains x v t where "fn_pre S x vs s" "exec (\<lambda>k. eval_call k ge p vs) s v t"
    "output_rel S (f x) vs s v t" "effects S x vs s v t"
proof -
  obtain x where pre: "fn_pre S x vs s"
    using entry call unfolding validates_entry_def target_covered_def by blast
  have "fn_refinement ge p f S" using entry unfolding validates_entry_def by blast
  from fn_refinementD[OF this pre] pre that show thesis
    unfolding reaches_def fn_post_def by blast
qed

lemma uncovered_call:
  "C vs s \<Longrightarrow> (\<And>x. \<not> fn_pre S x vs s) \<Longrightarrow> \<not> validates_entry ge p C f S"
  unfolding validates_entry_def target_covered_def by blast

section \<open>An independently fixed public specification\<close>

text \<open>Coverage must be established for C and S, never for just the auxiliary
  specification A. The witness for an auxiliary input is chosen before
  observing the result. The two HOL functions can have different types.\<close>

definition implements_spec where
  "implements_spec g A f S \<longleftrightarrow> (\<forall>x vs s. fn_pre S x vs s \<longrightarrow>
    (\<exists>y. fn_pre A y vs s \<and> (\<forall>v t. fn_post A y (g y) vs s v t \<longrightarrow>
      fn_post S x (f x) vs s v t)))"

lemma validate_by_spec:
  assumes cover: "target_covered C S" and aux: "fn_refinement ge p g A"
    and link: "implements_spec g A f S"
  shows "validates_entry ge p C f S"
proof (rule validates_entryI[OF cover], rule fn_refinementI)
  fix x vs s
  assume "fn_domain S x" "input_rel S x vs s"
  then obtain y where pre: "fn_pre A y vs s"
    and post: "\<forall>v t. fn_post A y (g y) vs s v t \<longrightarrow> fn_post S x (f x) vs s v t"
    using link unfolding implements_spec_def fn_pre_def by blast
  show "tv_call_at ge p vs s (fn_post S x (f x) vs s)"
    by (rule reaches_weaken[OF fn_refinementD[OF aux pre]]) (use post in blast)
qed

theorem validated_all_interpretations:
  assumes entry: "validates_entry ge p C f S" and call: "C vs s"
  obtains v t where "(\<exists>x. fn_pre S x vs s)"
    "exec (\<lambda>k. eval_call k ge p vs) s v t"
    "\<And>x. fn_pre S x vs s \<Longrightarrow> output_rel S (f x) vs s v t \<and> effects S x vs s v t"
proof -
  obtain x v t where pre: "fn_pre S x vs s" and run: "exec (\<lambda>k. eval_call k ge p vs) s v t"
    using validated_call[OF entry call] by blast
  obtain k where obs: "run (eval_call k ge p vs) s = (ResVal v,t)"
    using execE[OF run] by blast
  have ref: "fn_refinement ge p f S" using entry unfolding validates_entry_def by blast
  have covered: "\<exists>z. fn_pre S z vs s" using pre by blast
  show thesis
  proof (rule that[OF covered run])
    fix y assume y: "fn_pre S y vs s"
    from fn_refinement_observation[OF ref y obs] show
      "output_rel S (f y) vs s v t \<and> effects S y vs s v t"
      by (simp add: fn_post_def)
  qed
qed

end
