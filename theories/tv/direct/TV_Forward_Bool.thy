theory TV_Forward_Bool
  imports "RustLight_TV_Rel.TV_Relational"
begin

definition bval where
 "bval g fr s e b \<longleftrightarrow> rel_hoare ((=) s) b (\<lambda>k. eval_expr k g fr e)
    (\<lambda>u a v t. v = VBool a \<and> t = u)"
lemma bval_iff:
 "bval g fr s e b \<longleftrightarrow> tv_expr_at g fr e s (\<lambda>v t. v = VBool b \<and> t = s)"
 by (simp only: bval_def forward_at)

lemma b_copy:
 "map_of (variables fr) i = Some p \<Longrightarrow> run (read_place p) s = (ResVal (VBool b),s) \<Longrightarrow>
  bval g fr s (Expr (EVar (Local n i)) (Some TyBool)) b"
 unfolding bval_iff by (rule tv_var_copy, assumption, simp, assumption, simp)

lemma b_clone:
 "map_of (variables fr) i = Some p \<Longrightarrow> run (read_place p) s = (ResVal (VBool b),s) \<Longrightarrow>
  bval g fr s (Expr (EMethod (Expr (EVar (Local n i)) (Some TyBool))
    SYM_CLONE [] [] (Some [SYM_CLONE])) (Some TyBool)) b"
 unfolding bval_iff
 apply (rule tv_clone_var_exact, assumption, assumption)
 by (rule reaches_shift, simp add: reaches_constant_iff pure_v_def emit_def)

lemma b_lit: "bval g fr s (Expr (ELit (LBool b)) (Some TyBool)) b"
 unfolding bval_iff by (rule tv_lit, simp add: literal_val_def, simp)

lemma b_not:
 "bval g fr s e b \<Longrightarrow> bval g fr s (Expr (EUnOp OpNot e) (Some TyBool)) (\<not>b)"
 unfolding bval_iff by (rule tv_unop, simp, simp, erule reaches_weaken, auto)

lemma b_and:
 "bval g fr s e b \<Longrightarrow> bval g fr s f c \<Longrightarrow>
  bval g fr s (Expr (EBinOp OpAnd e f) (Some TyBool)) (b \<and> c)"
 unfolding bval_iff
 apply (rule tv_short_and, erule reaches_weaken)
 by (cases b; auto elim!: reaches_weaken)

lemma b_or:
 "bval g fr s e b \<Longrightarrow> bval g fr s f c \<Longrightarrow>
  bval g fr s (Expr (EBinOp OpOr e f) (Some TyBool)) (b \<or> c)"
 unfolding bval_iff
 apply (rule tv_short_or, erule reaches_weaken)
 by (cases b; auto elim!: reaches_weaken)

lemma b_body:
 "bval g fr s e b \<Longrightarrow>
  tv_block_at g fr (Body [] (Some e)) s (\<lambda>v t. v = VBool b \<and> t = s)"
 unfolding bval_iff eval_block_def
 apply (simp only: enter_block.simps list.map concat.simps Let_def if_True simp_thms)
 by (rule tv_block_nil, erule reaches_weaken, simp)

lemma b_block:
 "bval g fr s e b \<Longrightarrow>
  bval g fr s (Expr (EBlock (Body [] (Some e))) (Some TyBool)) b"
 unfolding bval_iff by (rule tv_block, rule b_body[unfolded bval_iff], assumption)

lemma b_if:
 assumes a: "bval g fr s e b" and x: "bval g fr s l v" and y: "bval g fr s r w"
 shows "bval g fr s (Expr (EIf e (Body [] (Some l)) (Some r)) (Some TyBool)) (if b then v else w)"
 unfolding bval_iff
 apply (rule tv_if, rule reaches_weaken[OF a[unfolded bval_iff]])
 using b_body[OF x] y[unfolded bval_iff] by (cases b; auto simp: Let_def)

definition scalar_calls :: "('a \<Rightarrow> rval list) \<Rightarrow> call_scope" where
 "scalar_calls enc vs s \<longleftrightarrow> vs \<in> range enc"
definition scalar_spec where
 "scalar_spec enc = interface (scalar_calls enc) (\<lambda>x vs _. vs = enc x)
   (\<lambda>b _ _ v _. v = VBool b)
   (\<lambda>_ vs s _ t. t = s\<lparr>stack_slots := stack_slots s @ replicate (2 * length vs) StackDead\<rparr>)"

lemma scalar_domain: "scalar_calls enc (enc x) s" by (auto simp: scalar_calls_def)

lemma scalar_entry:
 assumes body: "\<And>x s. tv_call_at g path (enc x) s (\<lambda>v t. v = VBool (f x) \<and>
     t = s\<lparr>stack_slots := stack_slots s @ replicate (2 * length (enc x)) StackDead\<rparr>)"
 shows "validates_entry g path (scalar_calls enc) f (scalar_spec enc)"
 unfolding scalar_spec_def
 apply (rule forward_interface)
  apply (auto simp: scalar_calls_def)[1]
 unfolding rel_hoare_def
 by (intro allI impI, elim conjE, hypsubst, rule body[unfolded reaches_def])

lemma scalar_call:
 assumes prep: "prepare_call ge p [] = Some (g,m,[],ps,Body [] (Some e))"
  and args: "exec (\<lambda>k. bind_args k g ps vs) s bs u"
  and expr: "bval g (enter_scope (empty_frame\<lparr>lexical_module := m\<rparr>) bs) u e b"
  and exit: "cleanup_from (length (stack_slots s)) u = t"
 shows "tv_call_at ge p vs s (\<lambda>v z. v = VBool b \<and> z = t)"
proof -
 have body: "tv_block_at g (enter_scope (empty_frame\<lparr>lexical_module := m\<rparr>) bs)
    (Body [] (Some e)) u (\<lambda>v z. v = VBool b \<and> cleanup_from (length (stack_slots s)) z = t)"
    by (rule reaches_weaken[OF b_body[OF expr]]) (simp add: exit)
 show ?thesis
  apply (rule call_stepI, simp only: eval_call_step_def prep option.case prod.case run_body_def)
  apply (rule reaches_catch, rule reaches_bind, rule reaches_from_exec[OF args])
  using body unfolding eval_block_def by (simp add: empty_frame_def)
qed

lemma execI_all: "(\<And>k. run (A k) s = (ResVal x,t)) \<Longrightarrow> exec A s x t"
  unfolding exec_def by blast

lemma b_convert: "bval g fr s e b \<Longrightarrow> b = c \<Longrightarrow> bval g fr s e c"
 by simp
end
