theory TV_Induction
  imports TV_Entries
begin

section \<open>Structural and productive representations\<close>

lemma tv_decode_lfp [tv_induction_rules]:
  assumes step: "\<And>D. tv_decodes D R \<Longrightarrow> tv_decodes (F D) R"
  shows "tv_decodes (lfp F) R"
proof -
  let ?P = "\<lambda>s H v. \<exists>x. R x s H v"
  have base: "tv_decodes ?P R" by (simp add: tv_decodes_def)
  have "F ?P \<le> ?P" using step[OF base] unfolding tv_decodes_def le_fun_def by auto
  from lfp_lowerbound[where f=F, OF this] show ?thesis unfolding tv_decodes_def le_fun_def by auto
qed

lemma tv_guard_mono [tv_datatype_rules]:
  "R \<le> S \<Longrightarrow> p4_guard b R \<le> p4_guard b S"
  unfolding le_fun_def p4_guard_def by auto

lemma tv_exists_mono [tv_datatype_rules]:
  "R \<le> S \<Longrightarrow> p4_exists R \<le> p4_exists S"
  unfolding le_fun_def p4_exists_def by fastforce

lemma tv_alt_mono [tv_datatype_rules]:
  "R \<le> S \<Longrightarrow> P \<le> Q \<Longrightarrow> p4_alt R P \<le> p4_alt S Q"
  unfolding le_fun_def p4_alt_def by auto

lemma tv_box_mono [tv_datatype_rules]:
  "R \<le> S \<Longrightarrow> p4_box R \<le> p4_box S"
  unfolding le_fun_def p4_box_def by fastforce

lemma tv_fields_mono [tv_datatype_rules]:
  "list_all2 (\<le>) rs ts \<Longrightarrow> p4_fields rs \<le> p4_fields ts"
proof (induction rule: list_all2_induct)
  case Nil then show ?case by simp
next
  case Cons then show ?case unfolding le_fun_def by fastforce
qed

lemma tv_ctor_mono [tv_datatype_rules]:
  "list_all2 (\<le>) rs ts \<Longrightarrow> p4_ctor ge p tag rs \<le> p4_ctor ge p tag ts"
  by (drule tv_fields_mono, unfold p4_ctor_def le_fun_def, fastforce)

lemma tv_tuple_mono [tv_datatype_rules]:
  "list_all2 (\<le>) rs ts \<Longrightarrow> p4_tuple rs \<le> p4_tuple ts"
  by (drule tv_fields_mono, unfold p4_tuple_def le_fun_def, fastforce)

text \<open>Only the output relation changes. The legal inputs, precondition,
  call, result layout and effects are fixed.\<close>
lemma tv_dyn_result_mono [tv_induction_rules]:
  assumes le: "out \<le> out'"
  shows "p4_dyn ge (p4_extended ds ins result out) f \<le>
         p4_dyn ge (p4_extended ds ins result out') f"
proof -
  let ?S = "\<lambda>r. p4_extended ds ins result r"
  have pre: "fn_pre (?S out') x vs u = fn_pre (?S out) x vs u" for x vs u
    by (simp add: fn_pre_def p4_extended_def return_spec_def)
  have post: "fn_post (?S out) x y vs u v t \<Longrightarrow> fn_post (?S out') x y vs u v t"
    for x y vs u v t using le
    by (fastforce simp: le_fun_def fn_post_def p4_extended_def return_spec_def)
  show ?thesis unfolding le_fun_def p4_dyn_def pre reaches_def
    by (fastforce intro: post)
qed

lemma tv_lfp_intro [tv_induction_rules]:
  "mono F \<Longrightarrow> F (lfp F) s H v \<Longrightarrow> lfp F s H v"
  by (metis lfp_unfold)

lemma tv_gfp_observe [tv_induction_rules]:
  "mono F \<Longrightarrow> gfp F x s H v \<Longrightarrow> F (gfp F) x s H v"
  by (metis gfp_unfold)

lemma tv_gfp_build [tv_induction_rules]:
  "mono F \<Longrightarrow> (\<And>x s H v. R x s H v \<Longrightarrow> F R x s H v) \<Longrightarrow> R x s H v \<Longrightarrow> gfp F x s H v"
proof -
  assume "mono F" and step: "\<And>x s H v. R x s H v \<Longrightarrow> F R x s H v" and base: "R x s H v"
  have "R \<le> F R" using step by (auto simp: le_fun_def)
  from gfp_upperbound[where f=F, OF this] base show ?thesis by (auto simp: le_fun_def)
qed

section \<open>Recursive calls with independent argument storage\<close>

theorem tv_recursive_refinement [tv_induction_rules]:
  assumes wf: "Wellfounded.wf order"
    and step: "\<And>x vs s. (\<And>y ws t. (y,x) \<in> order \<Longrightarrow> fn_pre S y ws t \<Longrightarrow>
          reaches (\<lambda>k. call k ws) t (fn_post S y (f y) ws t)) \<Longrightarrow>
        fn_pre S x vs s \<Longrightarrow> reaches (\<lambda>k. call k vs) s (fn_post S x (f x) vs s)"
  shows "p4_refine call f S"
proof (unfold p4_refine_def, intro allI impI)
  fix x vs s
  assume "fn_pre S x vs s"
  then show "reaches (\<lambda>k. call k vs) s (fn_post S x (f x) vs s)"
    proof (induction x arbitrary: vs s rule: wf_induct[OF wf])
    case (1 x)
    show ?case
    proof (rule step)
      fix y ws t
      assume a: "(y,x) \<in> order" and b: "fn_pre S y ws t"
      show "reaches (\<lambda>k. call k ws) t (fn_post S y (f y) ws t)"
        by (rule 1(1)[rule_format, OF a b])
    next
      show "fn_pre S x vs s" by (rule 1(2))
    qed
  qed
qed

text \<open>A tag and the HOL input may both affect the measure. Each
  recursive call has its own actual arguments, state and fuel threshold.\<close>
theorem tv_mutual_refinement [tv_induction_rules]:
  assumes wf: "Wellfounded.wf order"
    and step: "\<And>i x vs s. (\<And>j y ws t. ((j,y),(i,x)) \<in> order \<Longrightarrow>
        fn_pre (S j) y ws t \<Longrightarrow> reaches (\<lambda>k. call j k ws) t (fn_post (S j) y (f j y) ws t)) \<Longrightarrow>
        fn_pre (S i) x vs s \<Longrightarrow> reaches (\<lambda>k. call i k vs) s (fn_post (S i) x (f i x) vs s)"
  shows "p4_refine (call i) (f i) (S i)"
proof -
  let ?P = "\<lambda>(j,y). \<forall>ws t. fn_pre (S j) y ws t \<longrightarrow>
          reaches (\<lambda>k. call j k ws) t (fn_post (S j) y (f j y) ws t)"
  have all: "?P z" for z
  proof (induction z rule: wf_induct[OF wf])
    case (1 z)
    obtain j y where z: "z = (j,y)" by (cases z)
    show ?case unfolding z case_prod_conv
      proof (intro allI impI)
      fix ws t
      assume pre: "fn_pre (S j) y ws t"
      show "reaches (\<lambda>k. call j k ws) t (fn_post (S j) y (f j y) ws t)"
      proof (rule step[OF _ pre])
        fix m a args st
        assume smaller: "((m,a),(j,y)) \<in> order" and p: "fn_pre (S m) a args st"
        from 1[unfolded z, THEN spec, THEN mp, OF smaller] p show "reaches (\<lambda>k. call m k args) st
          (fn_post (S m) a (f m a) args st)" by simp
      qed
    qed
  qed
  show ?thesis unfolding p4_refine_def proof (rule allI)
    fix x show "\<forall>vs s. fn_pre (S i) x vs s \<longrightarrow> reaches (\<lambda>k. call i k vs) s (fn_post (S i) x (f i x) vs s)" using all[of "(i,x)"] by simp
  qed
qed

end
