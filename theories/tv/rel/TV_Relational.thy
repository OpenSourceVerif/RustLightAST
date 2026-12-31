theory TV_Relational
  imports "RustLight_TV.TV_Next" "RustLight_TV.TV_Interface"
begin

text \<open>A direct judgement. Neither intermediate assertion below has a
  continuation argument. The initial memory is available on both sides of a bind.\<close>

definition rel_hoare where
 "rel_hoare P e A Q \<longleftrightarrow> (\<forall>s. P s \<longrightarrow> (\<exists>v t. exec A s v t \<and> Q s e v t))"

lemma forward_at:
  "rel_hoare ((=) s) e A Q \<longleftrightarrow> reaches A s (Q s e)"
  by (simp add: rel_hoare_def reaches_def)

lemma forward_bind:
  assumes first: "rel_hoare P a A R"
      and suffix: "\<And>s x t. P s \<Longrightarrow> R s a x t \<Longrightarrow>
         rel_hoare ((=) t) (f a) (\<lambda>k. B k x) (\<lambda>_. Q s)"
  shows "rel_hoare P (let x = a in f x) (\<lambda>k. bind_v (A k) (B k)) Q"
proof (unfold rel_hoare_def Let_def, intro allI impI)
  fix s assume pre: "P s"
  obtain x t where a: "exec A s x t" and r: "R s a x t"
    using first pre unfolding rel_hoare_def by blast
  obtain y u where b: "exec (\<lambda>k. B k x) t y u" and q: "Q s (f a) y u"
    using suffix[OF pre r] unfolding forward_at reaches_def by blast
  show "\<exists>v t. exec (\<lambda>k. bind_v (A k) (B k)) s v t \<and> Q s (f a) v t"
    by (intro exI conjI, rule exec_bind[where f=B, OF a b], rule q)
qed

lemma forward_consequence:
  "rel_hoare P a A R \<Longrightarrow> (\<And>s. P' s \<Longrightarrow> P s) \<Longrightarrow>
   (\<And>s v t. P' s \<Longrightarrow> R s a v t \<Longrightarrow> Q s a v t) \<Longrightarrow> rel_hoare P' a A Q"
  unfolding rel_hoare_def by blast

lemma forward_rewrite:
  "rel_hoare P a A Q \<Longrightarrow> a = b \<Longrightarrow> rel_hoare P b A Q"
  by simp

lemma forward_call:
  "validates_entry g p C f S \<Longrightarrow> rel_hoare (fn_pre S x vs) (f x)
      (\<lambda>k. eval_call k g p vs) (\<lambda>s y. fn_post S x y vs s)"
  unfolding validates_entry_def fn_refinement_def fn_pre_def rel_hoare_def reaches_def by blast

theorem rel_return_iff:
  "execution_refinement call A C f I Out E \<longleftrightarrow>
   (\<forall>x vs. A x \<longrightarrow> rel_hoare (\<lambda>s. C vs s \<and> I x vs s) (f x)
      (\<lambda>k. call k vs) (\<lambda>s y v t. Out y v t \<and> E vs s v t))"
  unfolding execution_refinement_def rel_hoare_def by blast

lemma forward_interface:
  assumes total: "\<And>vs s. C vs s \<Longrightarrow> \<exists>x. I x vs s"
    and body: "\<And>x vs. rel_hoare (\<lambda>s. C vs s \<and> I x vs s) (f x)
       (\<lambda>k. eval_call k g p vs) (\<lambda>s y v t. Out y vs s v t \<and> E x vs s v t)"
  shows "validates_entry g p C f (interface C I Out E)"
  apply (rule validates_entryI)
   using total apply (auto simp: target_covered_def fn_pre_def interface_def)[1]
  apply (rule fn_refinementI)
  using body unfolding rel_hoare_def reaches_def interface_def fn_post_def
  by (simp only: fn_spec.select_convs)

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

end
