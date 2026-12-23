theory TV_Fixed_WP
imports "RustLight_TV_Direct.TV_Forward"
begin

text \<open>WP for the pure boolean fragment under the same two-arm preconditions
  as b_if, b_and and b_or. The state is fixed at the expression boundary.
  (Both arms are certified; the Rust evaluator still short-circuits.)\<close>
definition require_bit where
 "require_bit g fr s e Q \<longleftrightarrow> tv_expr_at g fr e s
   (\<lambda>v t. t = s \<and> (\<exists>b. v = VBool b \<and> Q b))"
lemma wp_rep:
 "require_bit g fr s e Q \<longleftrightarrow> (\<exists>b. bval g fr s e b \<and> Q b)"
 unfolding require_bit_def bval_iff reaches_def by blast
lemma wp_start:
 "require_bit g fr s e (\<lambda>x. x = b) \<Longrightarrow> bval g fr s e b"
 unfolding wp_rep by simp
lemma wp_read:
 "map_of (variables fr) i = Some p \<Longrightarrow> run (read_place p) s = (ResVal (VBool b),s) \<Longrightarrow>
  Q b \<Longrightarrow> require_bit g fr s (Expr (EVar (Local n i)) (Some TyBool)) Q"
 unfolding wp_rep by (blast intro: b_copy)
lemma wp_duplicate:
 "map_of (variables fr) i = Some p \<Longrightarrow> run (read_place p) s = (ResVal (VBool b),s) \<Longrightarrow>
  Q b \<Longrightarrow> require_bit g fr s (Expr (EMethod (Expr (EVar (Local n i)) (Some TyBool))
    SYM_CLONE [] [] (Some [SYM_CLONE])) (Some TyBool)) Q"
 unfolding wp_rep by (blast intro: b_clone)
lemma wp_constant:
 "Q b \<Longrightarrow> require_bit g fr s (Expr (ELit (LBool b)) (Some TyBool)) Q"
 unfolding wp_rep by (blast intro: b_lit)
lemma wp_complement:
 "require_bit g fr s e (\<lambda>x. Q (\<not>x)) \<Longrightarrow>
   require_bit g fr s (Expr (EUnOp OpNot e) (Some TyBool)) Q"
 unfolding wp_rep by (blast intro: b_not)
lemma wp_both:
 "require_bit g fr s e (\<lambda>x. require_bit g fr s f (\<lambda>y. Q (x \<and> y))) \<Longrightarrow>
   require_bit g fr s (Expr (EBinOp OpAnd e f) (Some TyBool)) Q"
 unfolding wp_rep by (elim exE conjE, rule exI, rule conjI, rule b_and, assumption+)
lemma wp_either:
 "require_bit g fr s e (\<lambda>x. require_bit g fr s f (\<lambda>y. Q (x \<or> y))) \<Longrightarrow>
   require_bit g fr s (Expr (EBinOp OpOr e f) (Some TyBool)) Q"
 unfolding wp_rep by (elim exE conjE, rule exI, rule conjI, rule b_or, assumption+)
lemma wp_pure_block:
 "require_bit g fr s e Q \<Longrightarrow>
   require_bit g fr s (Expr (EBlock (Body [] (Some e))) (Some TyBool)) Q"
 unfolding wp_rep by (blast intro: b_block)
lemma wp_select:
 "require_bit g fr s c (\<lambda>b. require_bit g fr s e (\<lambda>x. require_bit g fr s f
    (\<lambda>y. Q (if b then x else y)))) \<Longrightarrow>
   require_bit g fr s (Expr (EIf c (Body [] (Some e)) (Some f)) (Some TyBool)) Q"
 unfolding wp_rep by (elim exE conjE, rule exI, rule conjI, rule b_if, assumption+)

end
