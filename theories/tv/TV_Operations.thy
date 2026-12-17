theory TV_Operations
  imports TV_Fn_Spec
begin

section \<open>Capabilities for a particular representation\<close>

definition copy_spec where
  "copy_spec ge ty R \<longleftrightarrow> copy_ty ge ty \<and>
    (\<forall>s F p a. rel_at R s F p a \<longrightarrow> (\<exists>v G.
      run_action (read_or_move ge ty p) s = (ResVal v,s) \<and> R s G v a \<and> F = insert p G))"

lemma copy_spec_iff: "copy_spec ge ty R \<longleftrightarrow> copy_ty ge ty"
  unfolding copy_spec_def by (meson copy_at)

text \<open>In the current evaluator Copy is a type test followed by read_place.
  This is a statement about that implementation, not a proof that rustc
  classifies the supplied value and type as Copy.\<close>

definition comparison_spec where
  "comparison_spec op R cmp \<longleftrightarrow> (\<forall>s F G v w x y. R s F v x \<longrightarrow> R s G w y \<longrightarrow>
    eval_bop op v w = ResVal (VBool (cmp x y)))"

abbreviation eq_spec where "eq_spec R \<equiv> comparison_spec OpEq R (=)"
abbreviation ord_spec where "ord_spec R \<equiv> comparison_spec OpLt R (<)"

lemma primitive_comparisons:
  "eq_spec rel_bool" "eq_spec (rel_int tag)"
  "ord_spec rel_bool" "ord_spec (rel_int tag)"
  by (auto simp: comparison_spec_def rel_scalar_def)

definition partial_clone where
  "partial_clone R E \<longleftrightarrow> (\<forall>s F v a k r t. R s F v a \<longrightarrow>
     run_action (clone_val k v) s = (r,t) \<longrightarrow>
     safe_outcome (\<lambda>w u. \<exists>G. R u G w a \<and> E s F G) r t)"

lemma total_clone_partial:
  "clone_rel R E \<Longrightarrow> partial_clone R E"
  unfolding partial_clone_def
  apply (intro allI impI)
  subgoal for s F v a k r t
    apply (rule reaches_safe[where A="\<lambda>k. clone_val k v" and s=s and l=k])
      apply (erule clone_val_mono)
     apply (unfold clone_rel_def reaches_def, blast)
    apply assumption
    done
  done

lemma clone_box_rc:
  assumes "wf_rel R"
  shows "clone_rel (rel_box (rel_rc R))
    (\<lambda>s F G. \<exists>h j H. F = insert (heap_root h) H \<and> G = insert (heap_root j) H \<and>
        length (heap_cells s) \<le> j)"
  by (rule clone_box_with[OF wf_rel_pointer[OF assms] clone_shared(1)[OF assms]])
     (unfold sharing_clone_def, blast)

section \<open>An explicit, closed set of target instances\<close>

text \<open>The set I is supplied by the target. The same source interpretation
  must meet the laws and the method contracts for the whole instance.
  In particular laws cannot be dropped for a class without methods.\<close>

definition validates_instances where
  "validates_instances I represents laws methods \<longleftrightarrow>
    (\<forall>i\<in>I. \<exists>a. represents i a \<and> laws a \<and> methods i a)"

lemma missing_instance:
  "i \<in> I \<Longrightarrow> (\<And>a. represents i a \<Longrightarrow> laws a \<Longrightarrow> methods i a \<Longrightarrow> False) \<Longrightarrow>
    \<not> validates_instances I represents laws methods"
  unfolding validates_instances_def by blast

definition selected_method where
  "selected_method ge path C f S \<longleftrightarrow>
    (\<exists>p. path = Some p \<and> function_context ge p \<noteq> None \<and> validates_entry ge p C f S)"

theorem validated_dispatch:
  assumes family: "validates_instances I represents laws
      (\<lambda>i a. selected_method ge (select i) (C i) (f a) (S i a))"
    and inst: "i \<in> I" and call: "C i vs s"
  obtains a p x v t where "represents i a" "laws a" "select i = Some p"
    "function_context ge p \<noteq> None" "fn_pre (S i a) x vs s"
    "runs (\<lambda>k. eval_call k ge p vs) s v t"
    "output_rel (S i a) (f a x) vs s v t" "effects (S i a) x vs s v t"
proof -
  obtain a p where facts: "represents i a" "laws a" "select i = Some p"
    "function_context ge p \<noteq> None" "validates_entry ge p (C i) (f a) (S i a)"
    using family inst unfolding validates_instances_def selected_method_def by blast
  show thesis by (rule validated_call[OF facts(5) call]) (rule that[OF facts(1-4)])
qed

end
