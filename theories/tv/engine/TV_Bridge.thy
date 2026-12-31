theory TV_Bridge
  imports RustLight_TV_Library.TV_Library RustLight_TV_Direct.TV_Forward_Method
    RustLight_TV_Direct.TV_Certificate
begin

section \<open>Derived contracts at the unmodified entry\<close>

definition tv_dead :: "memory \<Rightarrow> nat \<Rightarrow> memory" where
  "tv_dead s k = s\<lparr>stack_slots := stack_slots s @ replicate k StackDead\<rparr>"

lemma tv_dead_zero: "tv_dead s 0 = s" by (simp add: tv_dead_def)
lemma tv_dead_plus: "tv_dead (tv_dead s n) m = tv_dead s (n+m)"
  by (simp add: tv_dead_def replicate_add)

definition tv_points :: "shape \<Rightarrow> rval \<Rightarrow> bool" where
  "tv_points R v \<longleftrightarrow> (\<forall>s F w. R s F w \<longrightarrow> w=v)"
definition tv_flat :: "shape \<Rightarrow> bool" where
  "tv_flat D \<longleftrightarrow> (\<forall>s F w. D s F w \<longrightarrow> F={})"

lemma points_exact: "tv_points (p4_exact v) v"
  by (simp add: tv_points_def p4_exact_def p4_atom_def)
lemma points_pair:
  "tv_points A v \<Longrightarrow> tv_points B w \<Longrightarrow> tv_points (p4_tuple [A,B]) (VTuple [v,w])"
  by (auto simp: tv_points_def p4_tuple_def)
lemma points_wrapper:
  "tv_points A v \<Longrightarrow> tv_points (p4_ctor ge p c [A]) (VCtor (p4_path ge p) (p4_symbol ge c) [v])"
  by (auto simp: tv_points_def tv_one_field)
lemma flat_basic:
  "tv_flat p4_bool" "tv_flat (p4_exact v)" "tv_flat (p4_machine k)" "tv_flat (p4_big positive)"
  by (auto simp: tv_flat_def p4_bool_def p4_exact_def p4_machine_def p4_big_def p4_atom_def)
lemma flat_pair: "tv_flat A \<Longrightarrow> tv_flat B \<Longrightarrow> tv_flat (p4_tuple [A,B])"
  unfolding tv_flat_def p4_tuple_def by (simp only: p4_fields.simps; fastforce)
lemma flat_wrapper: "tv_flat A \<Longrightarrow> tv_flat (p4_ctor ge p c [A])"
  unfolding tv_flat_def tv_one_field by blast

inductive tv_spine :: "p4_args \<Rightarrow> p4_args \<Rightarrow> rval list \<Rightarrow> bool" where
  nil: "tv_spine [] [] []"
| cons: "tv_flat D \<Longrightarrow> tv_points R v \<Longrightarrow> tv_spine ds rs vs \<Longrightarrow>
    tv_spine ((False,D)#ds) ((False,R)#rs) (v#vs)"

lemma tv_spine_values:
  "tv_spine ds rs vs \<Longrightarrow> p4_arguments rs s ws W \<Longrightarrow> ws=vs"
proof (induction arbitrary: ws W rule: tv_spine.induct)
  case nil then show ?case by simp
next
  case (cons D R v ds rs vs)
  from cons.prems obtain x xs L H where eq: "ws=x#xs" and a: "p4_arg False R s x L"
    and b: "p4_arguments rs s xs H" unfolding p4_arguments.simps by blast
  have "x=v" using a cons.hyps(2) unfolding p4_arg_def tv_points_def by auto
  with eq cons.IH[OF b] show ?case by simp
qed

lemma tv_spine_empty:
  "tv_spine ds rs vs \<Longrightarrow> p4_arguments ds s ws W \<Longrightarrow> W=own_places {}"
proof (induction arbitrary: ws W rule: tv_spine.induct)
  case nil then show ?case by simp
next
  case (cons D R v ds rs vs)
  from cons.prems obtain x xs L H where eq: "W=join_resources L H" and a: "p4_arg False D s x L"
    and b: "p4_arguments ds s xs H" unfolding p4_arguments.simps by blast
  have "L=own_places {}" using a cons.hyps(1) unfolding p4_arg_def tv_flat_def by (simp only: if_False; blast)
  with eq cons.IH[OF b] show ?case by (simp add: join_resources_def)
qed

lemma tv_dead_frame: "p4_frame (own_places {}) s {} (tv_dead s n)"
  by (auto simp: p4_frame_def tv_dead_def resource_ok_def exclusive_def dependencies_def
    valid_footprint_def separated_def agrees_on_def)

definition tv_summary where
  "tv_summary ge p encode f result n \<longleftrightarrow>
    (\<forall>x s. tv_call_at ge p (encode x) s (\<lambda>v t. v = result (f x) \<and> t = tv_dead s n))"

lemma tv_summaryI:
  "(\<And>x s. tv_call_at ge p (encode x) s (\<lambda>v t. v = result (f x) \<and> t = tv_dead s n)) \<Longrightarrow>
    tv_summary ge p encode f result n"
  by (simp add: tv_summary_def)

lemma tv_summary_entry:
  assumes run: "tv_summary ge p encode f result n"
    and inputs: "\<And>x. tv_spine ds (ins x) (encode x)"
    and encoded: "\<And>x. tv_payload D (out (f x)) (result (f x))"
  shows "fn_refinement ge p f (p4_spec ds ins D out)"
proof (rule tv_groundI)
  fix x vs s
  assume "p4_calls ds vs s" and rel: "p4_calls (ins x) vs s"
  have vals: "vs = encode x" using rel unfolding p4_calls_def by (blast intro: tv_spine_values[OF inputs])
  have empty: "p4_arguments ds s vs W \<Longrightarrow> W=own_places {}" for W
    by (rule tv_spine_empty[OF inputs])
  have body: "tv_call_at ge p vs s (\<lambda>v t. v = result (f x) \<and> t = tv_dead s n)"
    using run unfolding tv_summary_def vals by blast
  have a: "out (f x) t {} (result (f x))" "D t {} (result (f x))" for t
    using encoded[of x] by (auto simp: tv_payload_def)
  show "tv_call_at ge p vs s (\<lambda>v t. (\<exists>H. out (f x) t H v \<and> D t H v) \<and>
    (\<forall>W. p4_arguments ds s vs W \<and> resource_ok s W \<longrightarrow> (\<exists>H. D t H v \<and> p4_frame W s H t)))"
    by (rule reaches_weaken[OF body], elim conjE, hypsubst, intro conjI allI impI)
       (blast intro: a, metis a(2) empty tv_dead_frame)
qed

end
