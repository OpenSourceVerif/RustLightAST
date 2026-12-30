theory TV_Compose
  imports TV_Bridge RustLight_TV_Automation.TV_Borrow_Call
begin

section \<open>Forward assertions from expressions and statement boundaries\<close>

definition tv_step where
  "tv_step ge fr s e a t \<longleftrightarrow>
     rel_hoare ((=) s) a (\<lambda>k. eval_expr k ge fr e) (\<lambda>_ x v u. v=x \<and> u=t)"

lemma tv_step_iff:
  "tv_step ge fr s e a t \<longleftrightarrow> tv_expr_at ge fr e s (\<lambda>v u. v=a \<and> u=t)"
  by (simp only: tv_step_def forward_at)

lemma tv_stepD:
  "tv_step ge fr s e a t \<Longrightarrow> Q a t \<Longrightarrow> tv_expr_at ge fr e s Q"
  unfolding tv_step_iff by (erule reaches_weaken, auto)

definition tv_steps where
  "tv_steps ge fr s es xs t \<longleftrightarrow> tv_args_at ge fr es s (\<lambda>vs u. vs=xs \<and> u=t)"

lemma forward_nil: "tv_steps ge fr s [] [] s"
  by (simp add: tv_steps_def)

lemma forward_cons:
  "tv_step ge fr s e x u \<Longrightarrow> tv_steps ge fr u es xs t \<Longrightarrow>
    tv_steps ge fr s (e#es) (x#xs) t"
  unfolding tv_steps_def by (rule tv_list_cons, erule tv_stepD, erule reaches_weaken, auto)

lemma forward_tuple:
  "tv_steps ge fr s es vs t \<Longrightarrow> tv_step ge fr s (Expr (ETuple es) (Some ty)) (VTuple vs) t"
  unfolding tv_step_iff tv_steps_def by (rule tv_tuple, erule reaches_weaken, auto)

lemma forward_literal:
  "literal_val ty l = ResVal x \<Longrightarrow> tv_step ge fr s (Expr (ELit l) (Some ty)) x s"
  unfolding tv_step_iff by (rule tv_lit, assumption, simp)

lemma forward_copy:
  "map_of (variables fr) uid = Some p \<Longrightarrow> copy_ty ge ty \<Longrightarrow>
   run (read_place p) s = (ResVal x,s) \<Longrightarrow>
   tv_step ge fr s (Expr (EVar (Local n uid)) (Some ty)) x s"
  unfolding tv_step_iff by (rule tv_var_copy, assumption+, simp)

lemma forward_move:
  "map_of (variables fr) uid = Some p \<Longrightarrow> moves_by_type ge ty \<Longrightarrow>
   run (move_place p) s = (ResVal x,t) \<Longrightarrow>
   tv_step ge fr s (Expr (EVar (Local n uid)) (Some ty)) x t"
  unfolding tv_step_iff by (rule tv_var_move, assumption+, simp)

lemma forward_clone:
  "map_of (variables fr) uid = Some p \<Longrightarrow> run (read_place p) s = (ResVal x,s) \<Longrightarrow>
   reaches (\<lambda>k. clone_val k x) s (\<lambda>v u. v=a \<and> u=t) \<Longrightarrow>
   tv_step ge fr s (Expr (EMethod (Expr (EVar (Local n uid)) (Some ty))
      SYM_CLONE [] [] (Some [SYM_CLONE])) (Some ty)) a t"
  unfolding tv_step_iff by (rule tv_clone_var_exact, assumption+)

lemma forward_binary:
  "op \<noteq> OpAnd \<Longrightarrow> op \<noteq> OpOr \<Longrightarrow>
   tv_step ge fr s l x u \<Longrightarrow> tv_step ge fr u r y t \<Longrightarrow> eval_bop op x y = ResVal v \<Longrightarrow>
   tv_step ge fr s (Expr (EBinOp op l r) (Some ty)) v t"
  by (unfold tv_step_iff, rule tv_binop, assumption+, erule reaches_weaken, elim conjE, hypsubst,
      erule reaches_weaken, auto)

lemma forward_not:
  "tv_step ge fr s e (VBool b) u \<Longrightarrow>
   tv_step ge fr s (Expr (EUnOp OpNot e) (Some TyBool)) (VBool (\<not>b)) u"
  by (unfold tv_step_iff, rule tv_unop, simp, simp, erule reaches_weaken, auto)

lemma forward_and:
  "tv_step ge fr s e (VBool a) u \<Longrightarrow> tv_step ge fr u f (VBool b) t \<Longrightarrow>
   tv_step ge fr s (Expr (EBinOp OpAnd e f) (Some TyBool)) (VBool (a \<and> b)) (if a then t else u)"
  by (unfold tv_step_iff, rule tv_short_and, erule reaches_weaken, elim conjE, hypsubst,
      cases a; auto elim!: reaches_weaken)

lemma forward_or:
  "tv_step ge fr s e (VBool a) u \<Longrightarrow> tv_step ge fr u f (VBool b) t \<Longrightarrow>
   tv_step ge fr s (Expr (EBinOp OpOr e f) (Some TyBool)) (VBool (a \<or> b)) (if a then u else t)"
  by (unfold tv_step_iff, rule tv_short_or, erule reaches_weaken, elim conjE, hypsubst,
      cases a; auto elim!: reaches_weaken)

lemma forward_blockD:
  "tv_step ge fr s e x u \<Longrightarrow> Q x (cleanup_from (length (stack_slots s)) u) \<Longrightarrow>
    tv_block_at ge fr (Body [] (Some e)) s Q"
  unfolding eval_block_def
  apply (simp only: enter_block.simps list.map concat.simps Let_def if_True simp_thms)
  by (rule tv_block_nil, erule tv_stepD, assumption)

lemma forward_block:
  "tv_step ge fr s e v u \<Longrightarrow> t = cleanup_from (length (stack_slots s)) u \<Longrightarrow>
    tv_step ge fr s (Expr (EBlock (Body [] (Some e))) (Some ty)) v t"
  unfolding tv_step_iff by (rule tv_block, rule forward_blockD, unfold tv_step_iff, assumption, simp)

lemma forward_if:
  assumes cond: "tv_step ge fr s c (VBool b) u"
    and scope: "w = cleanup_from (length (stack_slots s)) u"
    and left: "tv_step ge fr w l (VBool x) v"
    and right: "tv_step ge fr w r (VBool y) t"
    and then_end: "z = cleanup_from (length (stack_slots w)) v"
  shows "tv_step ge fr s (Expr (EIf c (Body [] (Some l)) (Some r)) (Some TyBool))
     (VBool (if b then x else y)) (if b then z else t)"
  unfolding tv_step_iff
  apply (rule tv_if, rule tv_stepD[OF cond])
  apply (simp only: Let_def scope[symmetric] option.case)
  by (cases b; auto intro: forward_blockD[OF left] tv_stepD[OF right] simp: then_end)

lemma forward_callee:
  assumes summary: "tv_summary ge p encode f result n"
    and link: "function_context ge p \<noteq> None"
    and args: "tv_steps ge fr s es vs u" and agree: "vs = encode x"
  shows "tv_step ge fr s
      (Expr (ECall (Expr (EPath (PathRef raw (Some p)) []) (Some ft)) [] es) (Some ty))
      (result (f x)) (tv_dead u n)"
  apply (unfold tv_step_iff, rule tv_item_call_args, simp add: link)
   apply (rule args[unfolded tv_steps_def])
  using summary unfolding tv_summary_def agree by auto

lemma forward_body:
  assumes prep: "prepare_call ge p [] = Some (g,m,[],ps,Body [] (Some e))"
    and args: "exec (\<lambda>k. bind_args k g ps vs) s bs u"
    and step: "tv_step g (enter_scope (empty_frame\<lparr>lexical_module := m\<rparr>) bs) u e a z"
    and out: "a = v"
    and clean: "cleanup_from (length (stack_slots s)) (cleanup_from (length (stack_slots u)) z) = t"
  shows "tv_call_at ge p vs s (\<lambda>v' t'. v' = v \<and> t' = t)"
proof -
  have body: "tv_block_at g (enter_scope (empty_frame\<lparr>lexical_module := m\<rparr>) bs)
    (Body [] (Some e)) u (\<lambda>r w. r = v \<and> cleanup_from (length (stack_slots s)) w = t)"
    by (rule forward_blockD[OF step], simp add: out clean)
  show ?thesis
    apply (rule call_stepI, simp only: eval_call_step_def prep option.case prod.case run_body_def)
    apply (rule reaches_catch, rule reaches_bind, rule reaches_from_exec[OF args])
    using body unfolding eval_block_def by (simp add: empty_frame_def)
qed

end
