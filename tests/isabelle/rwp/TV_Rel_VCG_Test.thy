theory TV_Rel_VCG_Test
imports "RustLight_TV_RWP.TV_Rel_Peano"
begin
abbreviation expr_b where "expr_b b \<equiv> Expr (ELit (LBool b)) (Some TyBool)"
abbreviation post_b where "post_b s b v t \<equiv> (v=VBool b \<and> t=s)"
abbreviation branch_b where "branch_b b x y \<equiv>
 Expr (EIf (expr_b b) (Body [] (Some (expr_b x))) (Some (expr_b y))) (Some TyBool)"
lemma if_rel:
 "rel_hoare (\<lambda>_. True) (if b then x else y)
   (\<lambda>k. eval_expr k ge fr (branch_b b x y)) post_b"
 by (rvcg; auto)
lemma and_rel:
 "rel_hoare (\<lambda>_. True) (a \<and> b)
   (\<lambda>k. eval_expr k ge fr (Expr (EBinOp OpAnd (expr_b a) (expr_b b)) (Some TyBool))) post_b"
 by (rvcg; auto)
lemma or_rel:
 "rel_hoare (\<lambda>_. True) (a \<or> b)
   (\<lambda>k. eval_expr k ge fr (Expr (EBinOp OpOr (expr_b a) (expr_b b)) (Some TyBool))) post_b"
 by (rvcg; auto)
lemma call_then_return:
 assumes spec: "rel_hoare (\<lambda>_. True) b (\<lambda>k. eval_call k ge p vs) post_b"
 shows "rel_hoare (\<lambda>_. True) b
    (\<lambda>k. bind_v (eval_call k ge p vs) (\<lambda>x. pure_v x)) post_b"
 by (rvcg spec; auto)
lemma reject_failures:
 "\<not> rwp e (\<lambda>_. emit ResPanic) Q s"
 "\<not> rwp e (\<lambda>_. emit ResTimeout) Q s"
 "\<not> rwp e (\<lambda>_. emit ResStuck) Q s"
 by (simp_all add: rwp_def total_wp_def reaches_def emit_def)
lemma rwp_unique:
 "exec A s v t \<Longrightarrow> exec A s w u \<Longrightarrow> v=w \<and> t=u"
proof -
 assume a: "exec A s v t" and b: "exec A s w u"
 obtain m n where f: "\<forall>k\<ge>m. run (A k) s = (ResVal v,t)"
    and g: "\<forall>k\<ge>n. run (A k) s = (ResVal w,u)" using a b unfolding exec_def by blast
 show ?thesis using spec[OF f, of "max m n"] spec[OF g, of "max m n"] by simp
qed
lemma reject_swapped:
 assumes "x \<noteq> y"
 shows "\<not>rwp (if b then y else x) (\<lambda>k. eval_expr k ge fr (branch_b b x y)) post_b s"
proof -
 have good: "rwp (if b then x else y) (\<lambda>k. eval_expr k ge fr (branch_b b x y)) post_b s"
   by (rule weakest[OF if_rel]) simp
 let ?A = "\<lambda>k. eval_expr k ge fr (branch_b b x y)"
 have g: "exec ?A s (VBool (if b then x else y)) s"
   using good by (simp add: rwp_def total_wp_def reaches_def)
 show ?thesis
 proof
   assume bad: "rwp (if b then y else x) ?A post_b s"
   have h: "exec ?A s (VBool (if b then y else x)) s"
     using bad by (simp add: rwp_def total_wp_def reaches_def)
   show False using rwp_unique[OF g h] assms by (cases b) auto
 qed
qed
ML \<open>
val _ = if null (Thm_Deps.all_oracles @{thms rel_iff weakest wp_sound wp_elim
 rel_api rel_entry rwp_bind rel_bind wp_spec wp_or wp_and wp_if wp_arm wp_many
 path_direct all_exec peano_layout.clone_vc call_then_return if_rel and_rel or_rel reject_swapped reject_failures})
 then writeln "PASS symbolic and negative controls" else error "oracle"
\<close>
end
