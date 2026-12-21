theory TV_Refine
  imports TV_Place_Rel RustLight_Semantics.RL_Validation
begin

section \<open>Combining terminating executions\<close>

text \<open>A stable witness records the exact intermediate memory. Two sequential
  witnesses can therefore use the larger of their two fuel thresholds.\<close>

definition runs where
  "runs A s v t \<longleftrightarrow> (\<exists>n::nat. \<forall>k\<ge>n. execute (A k) s = (ResVal v,t))"
definition reaches where
  "reaches A s Q \<longleftrightarrow> (\<exists>v t. runs A s v t \<and> Q v t)"

lemma runs_monoI:
  assumes "execute (A n) s = (ResVal v,t)" "\<And>k. n \<le> k \<Longrightarrow> action_mono (A n) (A k)"
  shows "runs A s v t"
  using assms unfolding runs_def action_mono_def by (metis outcome.distinct)
lemma runsE: "runs A s v t \<Longrightarrow> \<exists>k. execute (A k) s = (ResVal v,t)"
  unfolding runs_def by blast
lemma runs_const[simp]: "runs (\<lambda>_. a) s v t \<longleftrightarrow> execute a s = (ResVal v,t)"
  unfolding runs_def by auto
lemma runs_shift: "runs (\<lambda>k. A (Suc k)) s v t \<Longrightarrow> runs A s v t"
  unfolding runs_def by (metis Suc_le_D Suc_le_mono)
lemma runs_bind:
  assumes "runs A s x t" "runs (\<lambda>k. f k x) t v u"
  shows "runs (\<lambda>k. bind_v (A k) (f k)) s v u"
proof -
  obtain m n where m: "\<And>k. m \<le> k \<Longrightarrow> execute (A k) s = (ResVal x,t)"
    and n: "\<And>k. n \<le> k \<Longrightarrow> execute (f k x) t = (ResVal v,u)"
    using assms unfolding runs_def by blast
  show ?thesis unfolding runs_def
    by (intro exI[of _ "max m n"] allI impI) (simp add: bind_v_def m n le_max_iff_disj max.bounded_iff)
qed

lemma reaches_bind:
  "reaches A s (\<lambda>x t. reaches (\<lambda>k. f k x) t Q) \<Longrightarrow> reaches (\<lambda>k. bind_v (A k) (f k)) s Q"
  unfolding reaches_def by (blast intro: runs_bind)
lemma reaches_shift: "reaches (\<lambda>k. A (Suc k)) s Q \<Longrightarrow> reaches A s Q"
  unfolding reaches_def by (blast intro: runs_shift)
lemma reaches_const: "execute act s = (ResVal v,t) \<Longrightarrow> Q v t \<Longrightarrow> reaches (\<lambda>_. act) s Q"
  unfolding reaches_def by auto
lemma reaches_pure[simp]: "reaches (\<lambda>_. pure_v x) s Q \<longleftrightarrow> Q x s"
  by (simp add: reaches_def pure_v_def emit_def)
lemma reaches_emit[simp]: "reaches (\<lambda>_. emit (ResVal x)) s Q \<longleftrightarrow> Q x s"
  by (simp add: reaches_def emit_def)
lemma reaches_from_run: "runs A s v t \<Longrightarrow> Q v t \<Longrightarrow> reaches A s Q"
  unfolding reaches_def by blast
lemma reaches_weaken:
  "reaches A s P \<Longrightarrow> (\<And>x t. P x t \<Longrightarrow> Q x t) \<Longrightarrow> reaches A s Q"
  unfolding reaches_def by blast

lemma runs_pure: "runs (\<lambda>_. pure_v v) s v s" by (simp add: pure_v_def emit_def)
lemma runs_list_cons:
  "runs (\<lambda>k. f k x) s v t \<Longrightarrow> runs (\<lambda>k. list_v (f k) xs) t vs u \<Longrightarrow>
   runs (\<lambda>k. list_v (f k) (x#xs)) s (v#vs) u"
  by (simp only: list_v.simps, erule runs_bind, erule runs_bind, rule runs_pure)
lemma runs_clone_frame: "runs (\<lambda>k. clone_val k v) s w t \<Longrightarrow> clone_frame s t"
  using clone_val_frame unfolding runs_def preserves_def by (metis order_refl snd_conv)
lemma clone_transport:
  "wf_rel R \<Longrightarrow> R s F v a \<Longrightarrow> clone_frame s t \<Longrightarrow> R t F v a"
  by (meson clone_agrees_places wf_frame wf_valid clone_frame_agrees valid_heap_def empty_iff)

section \<open>Operations on represented values\<close>

text \<open>A clone must terminate and preserve its mathematical value. Its effect
  relates old and new dependencies. A fresh Box may itself contain an Rc.
  No separation property follows from value representation alone.\<close>

type_synonym clone_effect = "memory \<Rightarrow> footprint \<Rightarrow> footprint \<Rightarrow> bool"

definition clone_rel :: "'a value_rel \<Rightarrow> clone_effect \<Rightarrow> bool" where
  "clone_rel R E \<longleftrightarrow> (\<forall>s F v a. R s F v a \<longrightarrow> (\<exists>w t G.
    runs (\<lambda>k. clone_val k v) s w t \<and> R t G w a \<and> E s F G))"

definition fresh_clone :: clone_effect where
  "fresh_clone s F G \<longleftrightarrow> G \<subseteq> fresh_heap s"

definition sharing_clone :: clone_effect where
  "sharing_clone s F G \<longleftrightarrow> F = G"

lemma clone_relD:
  assumes "clone_rel R E" "R s F v a"
  obtains w t G where "runs (\<lambda>k. clone_val k v) s w t" "R t G w a" "E s F G"
  using assms unfolding clone_rel_def by blast

lemma scalar_runs:
  "runs (\<lambda>k. clone_val k VUnit) s VUnit s"
  "runs (\<lambda>k. clone_val k (VBool a)) s (VBool a) s"
  "runs (\<lambda>k. clone_val k (VInt tag b)) s (VInt tag b) s"
  "runs (\<lambda>k. clone_val k (VRef Shared p)) s (VRef Shared p) s"
  by (rule runs_shift, simp add: pure_v_def emit_def)+

lemma clone_scalars: "clone_rel rel_unit fresh_clone" "clone_rel rel_bool fresh_clone"
  "clone_rel (rel_int tag) fresh_clone"
  unfolding clone_rel_def rel_scalar_def fresh_clone_def
  by (auto intro: scalar_runs)

lemma clone_rc_rel:
  assumes wf: "wf_rel R"
  shows "clone_rel (rel_rc R) sharing_clone"
proof (unfold clone_rel_def, intro allI impI)
  fix s F v a assume rep: "rel_rc R s F v a"
  then obtain h n x where v: "v = VRc h" and cell: "at_nat (heap_cells s) h = Some (RcValue (Suc n) x)"
    unfolding rc_iff by blast
  let ?t = "s\<lparr>heap_cells := (heap_cells s)[h := RcValue (Suc (Suc n)) x]\<rparr>"
  have run: "runs (\<lambda>k. clone_val k v) s v ?t"
    by (rule runs_shift) (simp add: v retain_rc_def cell del: at_nat.simps)
  have "rel_rc R ?t F v a"
    by (rule clone_transport[OF wf_rel_pointer[OF wf] rep runs_clone_frame[OF run]])
  with run show "\<exists>w t G. runs (\<lambda>k. clone_val k v) s w t \<and> rel_rc R t G w a \<and> sharing_clone s F G"
    unfolding sharing_clone_def by blast
qed

lemma clone_shared:
  "wf_rel R \<Longrightarrow> clone_rel (rel_rc R) sharing_clone"
  "clone_rel (rel_shared_ref R) sharing_clone"
  apply (rule clone_rc_rel, assumption)
  unfolding clone_rel_def sharing_clone_def rel_pointer_def by (blast intro: scalar_runs)

lemma read_heap_root:
  "at_nat (heap_cells s) h = Some (BoxValue v) \<Longrightarrow> intact v \<Longrightarrow>
   execute (read_place (heap_root h)) s = (ResVal v,s)"
  by (simp add: observes_read[symmetric] observes_heap_root)

lemma clone_box_with:
  assumes wf: "wf_rel R" and cl: "clone_rel R E"
    and lift: "\<And>s F G h j. E s F G \<Longrightarrow> length (heap_cells s) \<le> j \<Longrightarrow>
      D s (insert (heap_root h) F) (insert (heap_root j) G)"
  shows "clone_rel (rel_box R) D"
proof (unfold clone_rel_def, intro allI impI)
  fix s H v a assume "rel_box R s H v a"
  then obtain h x F where v: "v = VBox h" and H: "H = insert (heap_root h) F"
    and cell: "observes s (heap_root h) = ResVal x" and x: "R s F x a"
    unfolding box_iff by blast
  obtain y t G where run: "runs (\<lambda>k. clone_val k x) s y t" and y: "R t G y a"
    and effect: "E s F G" by (rule clone_relD[OF cl x])
  let ?j = "length (heap_cells t)"
  let ?u = "t\<lparr>heap_cells := heap_cells t @ [BoxValue y]\<rparr>"
  have alloc: "runs (\<lambda>_. alloc_heap (BoxValue y)) t ?j ?u" by (simp add: alloc_heap_def)
  have read: "runs (\<lambda>_. read_place (heap_root h)) s x s"
    using cell by (simp add: observes_read)
  have cloned: "runs (\<lambda>k. clone_val k v) s (VBox ?j) ?u"
    apply (rule runs_shift) unfolding v clone_val.simps rval.case
    by (rule runs_bind[OF read], rule runs_bind[OF run], rule runs_bind[OF alloc], rule runs_pure)
  have y': "R ?u G y a" by (rule clone_transport[OF wf y]) (auto simp: clone_frame_def nth_append)
  have box: "rel_box R ?u (insert (heap_root ?j) G) (VBox ?j) a"
    unfolding box_iff using y' wf_intact[OF wf y] by (auto simp: observes_heap_root strong_count_def)
  have "?j \<ge> length (heap_cells s)" using runs_clone_frame[OF run] by (auto simp: clone_frame_def nth_append)
  then have "D s H (insert (heap_root ?j) G)" unfolding H by (rule lift[OF effect])
  with cloned box show "\<exists>w t J. runs (\<lambda>k. clone_val k v) s w t \<and> rel_box R t J w a \<and> D s H J" by blast
qed

lemma clone_box:
  "wf_rel R \<Longrightarrow> clone_rel R fresh_clone \<Longrightarrow> clone_rel (rel_box R) fresh_clone"
  by (rule clone_box_with[where E=fresh_clone]) (auto simp: fresh_clone_def fresh_heap_def)

lemma clone_pair_with:
  assumes wf: "wf_rel R" "wf_rel T" and cl: "clone_rel R E" "clone_rel T D"
    and lift: "\<And>s t I J K L. E s I K \<Longrightarrow> clone_frame s t \<Longrightarrow> D t J L \<Longrightarrow> B s (I \<union> J) (K \<union> L)"
  shows "clone_rel (rel_pair R T) B"
proof (unfold clone_rel_def, intro allI impI)
  fix s H v a assume "rel_pair R T s H v a"
  then obtain I J x y where v: "v = VTuple [x,y]" and H: "H = I \<union> J"
    and x: "R s I x (fst a)" and y: "T s J y (snd a)" unfolding rel_pair_def by blast
  obtain x' t K where rx: "runs (\<lambda>k. clone_val k x) s x' t" and x': "R t K x' (fst a)"
    and fx: "E s I K" by (rule clone_relD[OF cl(1) x])
  have yt: "T t J y (snd a)" by (rule clone_transport[OF wf(2) y runs_clone_frame[OF rx]])
  obtain y' u L where ry: "runs (\<lambda>k. clone_val k y) t y' u" and y': "T u L y' (snd a)"
    and fy: "D t J L" by (rule clone_relD[OF cl(2) yt])
  have xu: "R u K x' (fst a)" by (rule clone_transport[OF wf(1) x' runs_clone_frame[OF ry]])
  have effect: "B s H (K \<union> L)" unfolding H by (rule lift[OF fx runs_clone_frame[OF rx] fy])
  have tup: "rel_pair R T u (K \<union> L) (VTuple [x',y']) a"
    unfolding rel_pair_def using xu y' by blast
  have run: "runs (\<lambda>k. clone_val k v) s (VTuple [x',y']) u"
    apply (rule runs_shift) unfolding v clone_val.simps rval.case
    apply (rule runs_bind)
     apply (rule runs_list_cons[where f=clone_val, OF rx], rule runs_list_cons[where f=clone_val, OF ry])
     apply (simp only: list_v.simps, rule runs_pure)
    by (rule runs_pure)
  from run effect tup show "\<exists>w t J. runs (\<lambda>k. clone_val k v) s w t \<and> rel_pair R T t J w a \<and> B s H J" by blast
qed

lemma clone_pair:
  assumes "wf_rel R" "wf_rel T" "clone_rel R fresh_clone" "clone_rel T fresh_clone"
  shows "clone_rel (rel_pair R T) fresh_clone"
  apply (rule clone_pair_with[OF assms])
  by (auto simp: fresh_clone_def fresh_heap_def clone_frame_def)

theorem clone_val_refines:
  assumes "wf_rel R" "clone_rel R E" "R s F v a"
  obtains w t G where "runs (\<lambda>k. clone_val k v) s w t" "R t G w a" "R t F v a"
    "clone_frame s t" "agrees_on F s t" "E s F G"
proof -
  obtain w t G where run: "runs (\<lambda>k. clone_val k v) s w t" and post: "R t G w a" "E s F G"
    by (rule clone_relD[OF assms(2,3)])
  have frame: "clone_frame s t" by (rule runs_clone_frame[OF run])
  show thesis by (rule that[OF run post(1) clone_transport[OF assms(1,3) frame] frame
    clone_agrees_places[OF frame wf_valid[OF assms(1,3)]] post(2)])
qed

lemma copy_at:
  assumes read: "rel_at R s F p a" and copy: "copy_ty ge ty"
  obtains v G where "execute (read_or_move ge ty p) s = (ResVal v,s)"
    "R s G v a" "F = insert p G"
  using assms that unfolding rel_at_def read_or_move_def observes_read by auto

section \<open>Total correctness and panic-tolerant contracts\<close>

abbreviation tv_expr_at where
  "tv_expr_at ge fr e \<equiv> reaches (\<lambda>k. eval_expr k ge fr e)"

abbreviation tv_place_at where
  "tv_place_at ge fr e \<equiv> reaches (\<lambda>k. eval_place k ge fr e)"

abbreviation tv_stmt_at where
  "tv_stmt_at ge fr st \<equiv> reaches (\<lambda>k. eval_stmt k ge fr st)"

abbreviation tv_body_at where
  "tv_body_at ge fr b \<equiv> reaches (\<lambda>k. eval_block_at (eval_fuel k) ge fr b)"

abbreviation tv_block_at where
  "tv_block_at ge fr b \<equiv> reaches (\<lambda>k. eval_block k ge fr b)"

abbreviation tv_call_at where
  "tv_call_at ge p xs \<equiv> reaches (\<lambda>k. eval_call k ge p xs)"

abbreviation tv_arms_at where
  "tv_arms_at ge fr p t arms \<equiv> reaches (\<lambda>k. eval_arms k ge fr p t arms)"

definition tv_ok where
  "tv_ok ge fr P e Q \<longleftrightarrow> (\<forall>s. P s \<longrightarrow> tv_expr_at ge fr e s Q)"

definition tv_block_ok where
  "tv_block_ok ge fr P b Q \<longleftrightarrow> (\<forall>s. P s \<longrightarrow> tv_block_at ge fr b s Q)"

definition tv_stmt_ok where
  "tv_stmt_ok ge fr P st Q \<longleftrightarrow> (\<forall>s. P s \<longrightarrow> tv_stmt_at ge fr st s Q)"

definition fn_refines where
  "fn_refines ge path Pre Post \<longleftrightarrow> (\<forall>xs s. Pre xs s \<longrightarrow> tv_call_at ge path xs s (Post xs s))"

fun safe_outcome where
  "safe_outcome Q (ResVal v) s = Q v s" | "safe_outcome Q ResPanic s = True"
| "safe_outcome Q ResBreak s = False" | "safe_outcome Q ResContinue s = False"
| "safe_outcome Q ResTimeout s = True" | "safe_outcome Q (ResReturn v) s = False"
| "safe_outcome Q ResStuck s = False"

definition tv_safe where
  "tv_safe ge fr P e Q \<longleftrightarrow> (\<forall>s k r t. P s \<longrightarrow> execute (eval_expr k ge fr e) s = (r,t) \<longrightarrow> safe_outcome Q r t)"
definition fn_refines_safe where
  "fn_refines_safe ge path Pre Post \<longleftrightarrow> (\<forall>xs s k r t. Pre xs s \<longrightarrow> execute (eval_call k ge path xs) s = (r,t) \<longrightarrow> safe_outcome (Post xs s) r t)"

lemma reaches_iff_ex:
  assumes "\<And>k l. k \<le> l \<Longrightarrow> action_mono (A k) (A l)"
  shows "reaches A s Q \<longleftrightarrow> (\<exists>k v t. execute (A k) s = (ResVal v,t) \<and> Q v t)"
  unfolding reaches_def by (meson assms runsE runs_monoI)

lemma tv_ok_iff:
  "tv_ok ge fr P e Q \<longleftrightarrow> (\<forall>s. P s \<longrightarrow> (\<exists>k v t. execute (eval_expr k ge fr e) s = (ResVal v,t) \<and> Q v t))"
  by (simp only: tv_ok_def reaches_iff_ex[OF eval_expr_mono])

lemma tv_block_ok_iff:
  "tv_block_ok ge fr P b Q \<longleftrightarrow> (\<forall>s. P s \<longrightarrow> (\<exists>k v t. execute (eval_block k ge fr b) s = (ResVal v,t) \<and> Q v t))"
  by (simp only: tv_block_ok_def reaches_iff_ex[OF eval_block_mono])

lemma tv_stmt_ok_iff:
  "tv_stmt_ok ge fr P st Q \<longleftrightarrow> (\<forall>s. P s \<longrightarrow> (\<exists>k v t. execute (eval_stmt k ge fr st) s = (ResVal v,t) \<and> Q v t))"
  by (simp only: tv_stmt_ok_def reaches_iff_ex[OF eval_stmt_mono])

lemma fn_refines_iff:
  "fn_refines ge p Pre Post \<longleftrightarrow> (\<forall>xs s. Pre xs s \<longrightarrow> (\<exists>k v t. execute (eval_call k ge p xs) s = (ResVal v,t) \<and> Post xs s v t))"
  by (simp only: fn_refines_def reaches_iff_ex[OF eval_call_mono])

lemma tv_okI: "(\<And>s. P s \<Longrightarrow> tv_expr_at ge fr e s Q) \<Longrightarrow> tv_ok ge fr P e Q"
  unfolding tv_ok_def by blast
lemma tv_okD: "tv_ok ge fr P e Q \<Longrightarrow> P s \<Longrightarrow> tv_expr_at ge fr e s Q"
  unfolding tv_ok_def by blast
lemma tv_stmt_okI: "(\<And>s. P s \<Longrightarrow> tv_stmt_at ge fr st s Q) \<Longrightarrow> tv_stmt_ok ge fr P st Q"
  unfolding tv_stmt_ok_def by blast
lemma tv_block_okI:
  "(\<And>s. P s \<Longrightarrow> tv_body_at (enter_block ge (lexical_module fr) b) fr b s Q) \<Longrightarrow> tv_block_ok ge fr P b Q"
  unfolding tv_block_ok_def eval_block_def by blast

lemma tv_conseq: "(\<And>s. P' s \<Longrightarrow> P s) \<Longrightarrow> tv_ok ge fr P e Q \<Longrightarrow> (\<And>v s. Q v s \<Longrightarrow> Q' v s) \<Longrightarrow> tv_ok ge fr P' e Q'"
  unfolding tv_ok_def reaches_def by blast
lemma tv_ex_pre: "(\<And>a. tv_ok ge fr (P a) e Q) \<Longrightarrow> tv_ok ge fr (\<lambda>s. \<exists>a. P a s) e Q"
  unfolding tv_ok_def by blast

section \<open>Pointwise composition rules\<close>

text \<open>The body judgment uses the environment of the current block. A suffix
  sees all block-local functions, including declarations in the consumed prefix.\<close>

lemmas bind_pure_left = bind_v_pure_left

lemma reaches_alloc_heap[simp]:
  "reaches (\<lambda>_. alloc_heap x) s Q \<longleftrightarrow> Q (length (heap_cells s)) (s\<lparr>heap_cells := heap_cells s @ [x]\<rparr>)"
  by (simp add: reaches_def alloc_heap_def)
lemma reaches_alloc_slot[simp]:
  "reaches (\<lambda>_. alloc_slot x) s Q \<longleftrightarrow> Q (Place (StackSlot (length (stack_slots s))) [])
       (s\<lparr>stack_slots := stack_slots s @ [x]\<rparr>)"
  by (simp add: reaches_def alloc_slot_def)

lemma expr_stepI:
  "reaches (\<lambda>k. eval_expr_step k (eval_fuel k) ge fr e) s Q \<Longrightarrow> tv_expr_at ge fr e s Q"
  unfolding eval_expr_def by (rule reaches_shift) (simp only: eval_fuel.simps eval_step_def evaluator.select_convs)

lemma place_stepI:
  "reaches (\<lambda>k. eval_place_step k (eval_fuel k) ge fr e) s Q \<Longrightarrow> tv_place_at ge fr e s Q"
  unfolding eval_place_def by (rule reaches_shift) (simp only: eval_fuel.simps eval_step_def evaluator.select_convs)

lemma stmt_stepI:
  "reaches (\<lambda>k. eval_stmt_step k (eval_fuel k) ge fr st) s Q \<Longrightarrow> tv_stmt_at ge fr st s Q"
  unfolding eval_stmt_def by (rule reaches_shift) (simp only: eval_fuel.simps eval_step_def evaluator.select_convs)

lemma body_stepI:
  "reaches (\<lambda>k. eval_block_step k (eval_fuel k) ge fr b) s Q \<Longrightarrow> tv_body_at ge fr b s Q"
  by (rule reaches_shift) (simp only: eval_fuel.simps eval_step_def evaluator.select_convs)

lemma arms_stepI:
  "reaches (\<lambda>k. eval_arms_step k (eval_fuel k) ge fr p t arms) s Q \<Longrightarrow> tv_arms_at ge fr p t arms s Q"
  unfolding eval_arms_def by (rule reaches_shift) (simp only: eval_fuel.simps eval_step_def evaluator.select_convs)

text \<open>The body witnesses an intermediate memory. The caller's
  postcondition observes the same return value after stack retirement.\<close>

lemma runs_call_stack:
  assumes run: "runs (\<lambda>k. eval_call k ge p vs) s v t"
  shows "keeps_dead s t"
    "\<And>i. length (stack_slots s) \<le> i \<Longrightarrow> i < length (stack_slots t) \<Longrightarrow>
        at_nat (stack_slots t) i = Some StackDead"
  using runsE[OF run] unfolding keeps_dead_def
  by (blast intro: eval_call_keeps_dead new_slots_dead)+

corollary runs_represented_after_call:
  assumes run: "runs (\<lambda>k. eval_call k ge p vs) s v t"
      and wf: "wf_rel R" and rep: "R t F w x"
  shows "no_new_stack_dependency s F"
  using runsE[OF run] wf rep by (blast intro: represented_after_call)

lemma reaches_finish_call:
  "reaches A s (\<lambda>v t. Q v (cleanup_from (length (stack_slots s)) t)) \<Longrightarrow>
   reaches (\<lambda>k. finish_call (A k)) s Q"
  unfolding reaches_def runs_def by (blast intro: finish_call_success)

lemma call_stepI:
  "reaches (\<lambda>k. eval_call_step k (eval_fuel k) ge p [] xs) s
     (\<lambda>v t. Q v (cleanup_from (length (stack_slots s)) t)) \<Longrightarrow> tv_call_at ge p xs s Q"
  unfolding eval_call_def
  apply (rule reaches_shift)
  by (simp only: eval_fuel.simps eval_step_def evaluator.select_convs, rule reaches_finish_call)

lemmas tv_selectors = eval_expr_def[symmetric] eval_place_def[symmetric] eval_stmt_def[symmetric]
  eval_arms_def[symmetric] eval_call_def[symmetric]

lemma reaches_bind_const:
  "execute a s = (ResVal x,t) \<Longrightarrow> reaches (\<lambda>k. f k x) t Q \<Longrightarrow> reaches (\<lambda>k. bind_v a (f k)) s Q"
  by (rule reaches_bind, erule reaches_const, assumption)

lemma tv_lit:
  "literal_val t l = ResVal x \<Longrightarrow> Q x s \<Longrightarrow> tv_expr_at ge fr (Expr (ELit l) (Some t)) s Q"
  by (rule expr_stepI) (simp add: Let_def eval_expr_step_def)

text \<open>For an erased callable, copyability depends on the captured value.
  The general rule covers that case without concluding a move from the
  absence of a static Copy guarantee.\<close>
lemma tv_var_transfer:
  "map_of (variables fr) uid = Some p \<Longrightarrow> reaches (\<lambda>_. transfer ge t p) s Q \<Longrightarrow>
   tv_expr_at ge fr (Expr (EVar (Local n uid)) (Some t)) s Q"
  by (rule expr_stepI) (simp add: Let_def eval_expr_step_def)

lemma transfer_copy:
  "copy_ty ge t \<Longrightarrow> transfer ge t p = read_place p"
  by (cases t) (simp_all add: read_or_move_def)

fun moves_by_type where
  "moves_by_type ge (TyDynFn _ _) = False"
| "moves_by_type ge t = (\<not> copy_ty ge t)"

lemma transfer_move:
  "moves_by_type ge t \<Longrightarrow> transfer ge t p = move_place p"
  by (cases t) (simp_all add: read_or_move_def)

lemma tv_var_copy:
  "map_of (variables fr) uid = Some p \<Longrightarrow> copy_ty ge t \<Longrightarrow> execute (read_place p) s = (ResVal x,s) \<Longrightarrow>
   Q x s \<Longrightarrow> tv_expr_at ge fr (Expr (EVar (Local n uid)) (Some t)) s Q"
  by (rule tv_var_transfer, assumption) (simp add: transfer_copy reaches_def)
lemma tv_var_move:
  "map_of (variables fr) uid = Some p \<Longrightarrow> moves_by_type ge t \<Longrightarrow> execute (move_place p) s = (ResVal x,u) \<Longrightarrow>
   Q x u \<Longrightarrow> tv_expr_at ge fr (Expr (EVar (Local n uid)) (Some t)) s Q"
  by (rule tv_var_transfer, assumption) (auto simp: transfer_move reaches_def)

lemma tv_place_var:
  "map_of (variables fr) uid = Some p \<Longrightarrow> Q p s \<Longrightarrow> tv_place_at ge fr (Expr (EVar (Local n uid)) ann) s Q"
  by (rule place_stepI) (simp add: eval_place_step_def)
lemma tv_block:
  "tv_block_at ge fr b s Q \<Longrightarrow> tv_expr_at ge fr (Expr (EBlock b) (Some t)) s Q"
  by (rule expr_stepI) (simp add: Let_def eval_expr_step_def eval_block_def)
lemma reaches_scope:
  "reaches A s (\<lambda>v t. Q v (close (length (stack_slots s)) v t)) \<Longrightarrow>
   reaches (\<lambda>k. scoped close (A k)) s Q"
  unfolding reaches_def runs_def
proof (elim exE conjE)
  fix v t n assume run: "\<forall>k\<ge>n. execute (A k) s = (ResVal v,t)"
    and post: "Q v (close (length (stack_slots s)) v t)"
  show "\<exists>v t. (\<exists>n. \<forall>k\<ge>n. execute (scoped close (A k)) s = (ResVal v,t)) \<and> Q v t"
    by (intro exI[of _ v] exI[of _ "close (length (stack_slots s)) v t"] conjI,
      rule exI[of _ n], simp add: scoped_def Let_def run, rule post)
qed

lemma tv_block_nil:
  "tv_expr_at ge fr e s (\<lambda>v t. Q v (cleanup_from (length (stack_slots s)) t)) \<Longrightarrow>
    tv_body_at ge fr (Body [] (Some e)) s Q"
  "Q VUnit s \<Longrightarrow> tv_body_at ge fr (Body [] None) s Q"
  by (rule body_stepI; simp add: eval_block_step_def tv_selectors; rule reaches_scope; simp)+
lemma tv_block_cons:
  "tv_stmt_at ge fr st s (\<lambda>fr' u. tv_body_at ge fr' (Body ss tail) u
    (\<lambda>v t. Q v (cleanup_from (length (stack_slots s)) t))) \<Longrightarrow>
   tv_body_at ge fr (Body (st#ss) tail) s Q"
  by (rule body_stepI) (simp add: eval_block_step_def tv_selectors, rule reaches_scope, rule reaches_bind, assumption)
lemma tv_stmt_expr:
  "tv_expr_at ge fr e s (\<lambda>v u. Q fr (cleanup_from (length (stack_slots s)) (drop_value v u))) \<Longrightarrow>
     tv_stmt_at ge fr (SExpr e semi) s Q"
  by (rule stmt_stepI, simp add: eval_stmt_step_def tv_selectors, rule reaches_scope, rule reaches_bind,
      erule reaches_weaken, rule reaches_bind, rule reaches_const, simp add: discard_def, simp)
 
lemma tv_binop:
  "op \<noteq> OpAnd \<Longrightarrow> op \<noteq> OpOr \<Longrightarrow>
   tv_expr_at ge fr l s (\<lambda>a u. tv_expr_at ge fr r u (\<lambda>b t. \<exists>v. eval_bop op a b = ResVal v \<and> Q v t)) \<Longrightarrow>
   tv_expr_at ge fr (Expr (EBinOp op l r) (Some ty)) s Q"
  apply (rule expr_stepI)
  apply (simp add: Let_def eval_expr_step_def tv_selectors)
  apply (rule reaches_bind)
  apply (erule reaches_weaken)
  apply (rule reaches_bind)
  apply (erule reaches_weaken)
  by auto

lemma tv_if:
  "tv_expr_at ge fr c s (\<lambda>v u. let t = cleanup_from (length (stack_slots s)) u in
    (v = VBool True \<and> tv_block_at ge fr b t Q) \<or>
    (v = VBool False \<and> (case alt of None \<Rightarrow> Q VUnit t | Some e \<Rightarrow> tv_expr_at ge fr e t Q))) \<Longrightarrow>
   tv_expr_at ge fr (Expr (EIf c b alt) (Some ty)) s Q"
  by (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors, rule reaches_bind)
     (rule reaches_scope, erule reaches_weaken, auto simp: Let_def eval_block_def split: option.splits)

lemma tv_short_and:
  "tv_expr_at ge fr l s (\<lambda>v t. (v = VBool False \<and> Q v t) \<or>
    (v = VBool True \<and> tv_expr_at ge fr r t (\<lambda>w u. \<exists>b. w = VBool b \<and> Q w u))) \<Longrightarrow>
   tv_expr_at ge fr (Expr (EBinOp OpAnd l r) (Some ty)) s Q"
  by (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors, rule reaches_bind)
     (erule reaches_weaken, elim disjE conjE, simp, simp, rule reaches_bind, erule reaches_weaken, auto)
lemma tv_short_or:
  "tv_expr_at ge fr l s (\<lambda>v t. (v = VBool True \<and> Q v t) \<or>
    (v = VBool False \<and> tv_expr_at ge fr r t (\<lambda>w u. \<exists>b. w = VBool b \<and> Q w u))) \<Longrightarrow>
   tv_expr_at ge fr (Expr (EBinOp OpOr l r) (Some ty)) s Q"
  by (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors, rule reaches_bind)
     (erule reaches_weaken, elim disjE conjE, simp, simp, rule reaches_bind, erule reaches_weaken, auto)

lemma bind_value_iff:
  "execute (bind_v a f) s = (ResVal z,u) \<longleftrightarrow>
   (\<exists>x t. execute a s = (ResVal x,t) \<and> execute (f x) t = (ResVal z,u))"
  by (auto simp: bind_v_def split: prod.splits outcome.splits)

lemma protect_normal:
  "execute (protect_operand v a) s = (ResVal x,t) \<longleftrightarrow> execute a s = (ResVal x,t)"
  by (auto simp: protect_operand_def split: prod.splits outcome.splits)

lemma operands_normal:
  "execute (operands value f es) s = (ResVal xs,t) \<longleftrightarrow>
   execute (list_v f es) s = (ResVal xs,t)"
  by (induction es arbitrary: s t xs) (simp_all only: operands.simps list_v.simps bind_value_iff protect_normal)

lemma reaches_operands[simp]:
  "reaches (\<lambda>k. operands value (f k) es) s Q \<longleftrightarrow> reaches (\<lambda>k. list_v (f k) es) s Q"
  unfolding reaches_def runs_def by (simp only: operands_normal)

lemma protect_pending_panic:
  "execute a s = (ResPanic,t) \<Longrightarrow> execute (protect_operand v a) s = (ResPanic,drop_value v t)"
  by (simp add: protect_operand_def)

lemma unwind_boundary_panic:
  "execute a s = (ResPanic,t) \<Longrightarrow>
   execute (unwind_boundary a) s = (ResPanic,cleanup_from (length (stack_slots s)) t)"
  by (simp add: unwind_boundary_def)

lemma unwind_boundary_other:
  "execute a s = (r,t) \<Longrightarrow> r \<noteq> ResPanic \<Longrightarrow> execute (unwind_boundary a) s = (r,t)"
  by (cases r) (simp_all add: unwind_boundary_def)


abbreviation tv_args_at where
  "tv_args_at ge fr es \<equiv> reaches (\<lambda>k. list_v (eval_expr k ge fr) es)"

lemma tv_tuple:
  "tv_args_at ge fr es s (\<lambda>vs t. Q (VTuple vs) t) \<Longrightarrow>
   tv_expr_at ge fr (Expr (ETuple es) (Some ty)) s Q"
  by (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors, rule reaches_bind, simp)
lemma tv_list_nil: "Q [] s \<Longrightarrow> reaches (\<lambda>k. list_v (f k) []) s Q" by simp
lemma tv_list_cons:
  "reaches (\<lambda>k. f k e) s (\<lambda>v t. reaches (\<lambda>k. list_v (f k) es) t (\<lambda>vs u. Q (v#vs) u)) \<Longrightarrow>
   reaches (\<lambda>k. list_v (f k) (e#es)) s Q"
  unfolding list_v.simps by (rule reaches_bind, erule reaches_weaken, rule reaches_bind, simp)
lemma tv_ctor:
  "resolved_path p = Some q \<Longrightarrow> tv_args_at ge fr es s
    (\<lambda>vs t. reaches (\<lambda>_. make_ctor ge q vs) t Q) \<Longrightarrow>
   tv_expr_at ge fr (Expr (ECtor p [] es) (Some ty)) s Q"
  by (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors del: make_ctor.simps, rule reaches_bind, simp only: reaches_operands)
lemma tv_call:
  "item_callee ge f \<Longrightarrow> fn_refines ge p Pre Post \<Longrightarrow> tv_expr_at ge fr f s (\<lambda>v t. v = VFunction p \<and>
    tv_args_at ge fr es t (\<lambda>xs u. Pre xs u)) \<Longrightarrow>
   (\<And>xs t v u. Pre xs t \<Longrightarrow> Post xs t v u \<Longrightarrow> Q v u) \<Longrightarrow> tv_expr_at ge fr (Expr (ECall f [] es) (Some ty)) s Q"
  apply (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors, rule reaches_bind)
  apply (erule reaches_weaken, elim conjE, simp, rule reaches_bind, simp only: reaches_operands, erule reaches_weaken)
  unfolding fn_refines_def reaches_def eval_call_def by blast


lemma tv_box_new:
  "tv_expr_at ge fr e s (\<lambda>x t. Q (VBox (length (heap_cells t))) (t\<lparr>heap_cells := heap_cells t @ [BoxValue x]\<rparr>)) \<Longrightarrow>
   tv_expr_at ge fr (Expr (EBoxNew ts e) (Some ty)) s Q"
  by (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors, rule reaches_bind,
      erule reaches_weaken, rule reaches_bind, simp)

lemma box_new_footprint:
  assumes r: "wf_rel R" "R s F v a"
  defines "h \<equiv> length (heap_cells s)" and "t \<equiv> s\<lparr>heap_cells := heap_cells s @ [BoxValue v]\<rparr>"
  shows "rel_box R t (insert (heap_root h) F) (VBox h) a" "separated {heap_root h} F"
proof -
  have "R t F v a" by (rule clone_transport[OF r]) (auto simp: clone_frame_def t_def nth_append)
  then show "rel_box R t (insert (heap_root h) F) (VBox h) a"
    using wf_intact[OF r] by (auto simp: box_iff t_def h_def observes_heap_root strong_count_def)
  show "separated {heap_root h} F" by (rule fresh_separated[OF _ wf_valid[OF r]])
    (auto simp: h_def fresh_heap_def)
qed

lemma tv_place_deref:
  "tv_place_at ge fr e s (\<lambda>p t. \<exists>v q. execute (read_place p) t = (ResVal v,t) \<and> pointer_place v = Some q \<and> Q q t) \<Longrightarrow>
   tv_place_at ge fr (Expr (EUnOp OpDeref e) ann) s Q"
  by (rule place_stepI, simp add: eval_place_step_def tv_selectors, rule reaches_bind,
      erule reaches_weaken, elim exE conjE, erule reaches_bind_const, simp)
lemma tv_borrow_var:
  "map_of (variables fr) uid = Some p \<Longrightarrow> Q (VRef mode p) s \<Longrightarrow>
   tv_expr_at ge fr (Expr (EBorrow mode (Expr (EVar (Local n uid)) ann)) (Some ty)) s Q"
  by (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors, rule reaches_bind, rule tv_place_var, simp_all)
lemma tv_deref:
  "tv_place_at ge fr e s (\<lambda>p t. \<exists>v q. execute (read_place p) t = (ResVal v,t) \<and> pointer_place v = Some q \<and>
    reaches (\<lambda>_. transfer ge ty q) t Q) \<Longrightarrow>
   tv_expr_at ge fr (Expr (EUnOp OpDeref e) (Some ty)) s Q"
  apply (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors, rule reaches_bind, rule reaches_bind)
  apply (erule reaches_weaken, elim exE conjE, erule reaches_const, simp)
  done

lemma tv_deref_box_copy:
  "copy_ty ge ty \<Longrightarrow> tv_place_at ge fr e s (\<lambda>p t. \<exists>h x. execute (read_place p) t = (ResVal (VBox h),t) \<and>
    at_nat (heap_cells t) h = Some (BoxValue x) \<and> intact x \<and> Q x t) \<Longrightarrow>
   tv_expr_at ge fr (Expr (EUnOp OpDeref e) (Some ty)) s Q"
  apply (rule tv_deref, erule reaches_weaken)
  by (fastforce simp: transfer_copy transfer_move intro: reaches_const read_heap_root)

lemma move_heap_root:
  "at_nat (heap_cells s) h = Some (BoxValue x) \<Longrightarrow> intact x \<Longrightarrow>
   execute (move_place (Place (HeapCell h) [])) s =
    (ResVal x,s\<lparr>heap_cells := (heap_cells s)[h := BoxMoved]\<rparr>)"
  by (simp add: move_place_def bind_v_def read_heap_root strong_count_def pure_v_def emit_def del: at_nat.simps)
lemma tv_deref_box_move:
  "moves_by_type ge ty \<Longrightarrow> tv_place_at ge fr e s (\<lambda>p t. \<exists>h x. execute (read_place p) t = (ResVal (VBox h),t) \<and>
    at_nat (heap_cells t) h = Some (BoxValue x) \<and> intact x \<and> Q x (t\<lparr>heap_cells := (heap_cells t)[h := BoxMoved]\<rparr>)) \<Longrightarrow>
   tv_expr_at ge fr (Expr (EUnOp OpDeref e) (Some ty)) s Q"
  apply (rule tv_deref, erule reaches_weaken)
  by (fastforce simp: transfer_copy transfer_move intro: reaches_const move_heap_root)

text \<open>Moving the contents invalidates the root. Keep only dependencies
  that are independent of that root, including its projections.\<close>

lemma moved_box_contents:
  assumes wf: "wf_rel R" and cell: "observes s (heap_root h) = ResVal x"
    and inner: "R s F x a" and sep: "separated {heap_root h} F"
    and move: "execute (move_place (heap_root h)) s = (ResVal x,t)"
  shows "R t F x a" "observes t (heap_root h) = ResStuck"
proof -
  have eq: "t = s\<lparr>heap_cells := (heap_cells s)[h := BoxMoved]\<rparr>"
    using move move_heap_root[of s h x] cell unfolding observes_heap_root
    by (auto dest: rc_read_only(4)[where fs="[]"] simp del: at_nat.simps)
  have agree: "agrees_on F s t"
  proof (unfold agrees_on_def, intro ballI)
    fix p assume "p \<in> F"
    then have "\<not> overlaps (heap_root h) p" using sep unfolding separated_def by blast
    moreover obtain a ps where p: "p = Place a ps" by (cases p) simp
    ultimately show "observes t p = observes s p \<and> shared_root t p = shared_root s p" unfolding p
      by (cases a; auto simp: eq nth_list_update strong_count_def intro!: observes_root_cong)
  qed
  show "R t F x a" by (rule wf_frame[OF wf inner agree]) (simp add: eq mem_extends_def)
  show "observes t (heap_root h) = ResStuck"
    using valid_heap_place[OF cell] by (simp add: eq observes_def read_place_def bind_v_def pure_v_def emit_def)
qed

lemma tv_deref_ref_copy:
  "copy_ty ge ty \<Longrightarrow> tv_place_at ge fr e s (\<lambda>p t. \<exists>q x. execute (read_place p) t = (ResVal (VRef mode q),t) \<and>
    execute (read_place q) t = (ResVal x,t) \<and> Q x t) \<Longrightarrow>
   tv_expr_at ge fr (Expr (EUnOp OpDeref e) (Some ty)) s Q"
  apply (rule tv_deref, erule reaches_weaken)
  by (fastforce simp: transfer_copy transfer_move intro: reaches_const)

lemma tv_clone_var:
  assumes lookup: "map_of (variables fr) uid = Some p" and read: "execute (read_place p) s = (ResVal v,s)"
    and rel: "wf_rel R" "clone_rel R E" "R s F v a"
    and post: "\<And>w t G. R t G w a \<Longrightarrow> R t F v a \<Longrightarrow> clone_frame s t \<Longrightarrow> E s F G \<Longrightarrow> Q w t"
  shows "tv_expr_at ge fr (Expr (EMethod (Expr (EVar (Local n uid)) (Some ty)) SYM_CLONE [] [] (Some [SYM_CLONE])) (Some ty)) s Q"
proof -
  obtain w t G where run: "runs (\<lambda>k. clone_val k v) s w t"
    and facts: "R t G w a" "R t F v a" "clone_frame s t" "E s F G" using clone_val_refines[OF rel] by blast
  have same: "clone_receiver k ty ty v = clone_val k v" for k by (cases k) simp_all
  have q: "Q w t" by (rule post[OF facts])
  show ?thesis
    apply (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors same, rule reaches_bind, rule reaches_bind,
      rule tv_place_var[OF lookup], rule reaches_const[OF read])
    using run q by (simp add: same reaches_def) blast
qed

text \<open>An rvalue initializer is materialized once. A dereference initializer
  instead selects the referent and binds by reading or moving from that place.\<close>

fun materializes where
  "materializes (EVar (Local n uid)) = False" | "materializes (EField e f) = False"
| "materializes (EUnOp OpDeref e) = False" | "materializes (EIndex _ _) = False" | "materializes node = True"

lemma tv_place_rvalue:
  assumes "materializes node"
    "tv_expr_at ge fr (Expr node ann) s (\<lambda>v t. reaches (\<lambda>_. alloc_slot (StackValue v)) t Q)"
  shows "tv_place_at ge fr (Expr node ann) s Q"
  apply (rule place_stepI)
  using assms by (cases node rule: materializes.cases) (simp_all add: eval_place_step_def tv_selectors reaches_bind)

lemma tv_stmt_let_var:
  assumes ty: "typeof_expr e = Some t"
    and init: "tv_place_at ge fr e s (\<lambda>p u. reaches (\<lambda>_. transfer ge t p) u
      (\<lambda>v w. reaches (\<lambda>_. alloc_slot (StackValue v)) w (\<lambda>q z. Q (enter_scope fr [(uid,q)])
        (end_let (extends_borrow e) (length (stack_slots s)) 1 z))))"
  shows "tv_stmt_at ge fr (SLet (PVar mode (Local n uid)) ann (Some e)) s Q"
proof -
  have bind: "reaches (\<lambda>k. bind_value k ge (PVar mode (Local n uid)) t p) u B"
    if "reaches (\<lambda>_. transfer ge t p) u (\<lambda>v w. reaches (\<lambda>_. alloc_slot (StackValue v)) w (\<lambda>q z. B [(uid,q)] z))"
    for p u B
    apply (rule reaches_shift, simp add: bind_value_def commit_bindings_def)
    apply (rule reaches_bind, rule reaches_bind)
    by (rule reaches_weaken[OF that], rule reaches_bind, simp)
  show ?thesis
    apply (rule stmt_stepI)
    apply (cases ann; simp add: eval_stmt_step_def tv_selectors ty)
    apply (rule reaches_bind, rule reaches_scope, rule reaches_bind, rule reaches_weaken[OF init], rule bind, simp)+
    done
qed

lemma tv_unop:
  assumes ordinary: "op \<noteq> OpDeref" "\<And>n suffix ann. op = OpNeg \<Longrightarrow> e \<noteq> Expr (ELit (LInt n suffix)) ann"
    and arg: "tv_expr_at ge fr e s (\<lambda>x t. \<exists>v. eval_uop op x = ResVal v \<and> Q v t)"
  shows "tv_expr_at ge fr (Expr (EUnOp op e) (Some ty)) s Q"
proof -
  have eq: "eval_expr_step k ev ge fr (Expr (EUnOp op e) (Some ty)) =
    bind_v (eval_expr_at ev ge fr e) (\<lambda>x. emit (eval_uop op x))" for k ev
    using ordinary by (cases op; cases e; simp add: Let_def eval_expr_step_def split: ekind.splits lit.splits; blast)
  show ?thesis by (rule expr_stepI, simp only: eq tv_selectors, rule reaches_bind,
    rule reaches_weaken[OF arg], auto)
qed

lemma tv_neg_int_literal:
  "checked_int tag (-n) = ResVal v \<Longrightarrow> Q v s \<Longrightarrow>
    tv_expr_at ge fr (Expr (EUnOp OpNeg (Expr (ELit (LInt n suffix)) ann)) (Some (TyInt tag))) s Q"
  by (rule expr_stepI) (simp add: eval_expr_step_def Let_def)

abbreviation tv_pattern_at where
  "tv_pattern_at ge pat ty p \<equiv> reaches (\<lambda>k. match_pattern k ge pat ty p)"

lemma tv_match_arm:
  "typeof_expr e = Some ty \<Longrightarrow> tv_place_at ge fr e s (\<lambda>p t. tv_arms_at ge fr p ty arms t Q) \<Longrightarrow>
    tv_expr_at ge fr (Expr (EMatch e arms) (Some u)) s Q"
  by (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors, rule reaches_bind, simp)
lemma tv_arm_miss:
  "tv_pattern_at ge pat ty p s (\<lambda>plan t. plan = None \<and> tv_arms_at ge fr p ty rest t Q) \<Longrightarrow>
    tv_arms_at ge fr p ty (Arm pat guard e # rest) s Q"
  by (rule arms_stepI, simp add: eval_arms_step_def tv_selectors, rule reaches_bind, erule reaches_weaken, simp)
lemma tv_arm_hit:
  "tv_pattern_at ge pat ty p s (\<lambda>plan t. \<exists>bs. plan = Some bs \<and>
    reaches (\<lambda>_. commit_bindings ge bs) t (\<lambda>owned u. tv_expr_at ge (enter_scope fr owned) e u
       (\<lambda>v z. Q v (cleanup_from (length (stack_slots t)) z)))) \<Longrightarrow>
    tv_arms_at ge fr p ty (Arm pat None e # rest) s Q"
  by (rule arms_stepI, simp add: eval_arms_step_def tv_selectors, rule reaches_bind, erule reaches_weaken,
      elim exE conjE, simp, rule reaches_bind, rule reaches_scope, simp, rule reaches_scope, rule reaches_bind, assumption)

lemma reaches_catch:
  "reaches A s Q \<Longrightarrow> reaches (\<lambda>k. catch_return (A k)) s Q"
  unfolding reaches_def runs_def catch_return_def by (fastforce split: prod.splits outcome.splits)

fun copies_value where
  "copies_value ge (TyDynFn _ _) x = callable_copy x"
| "copies_value ge t x = copy_ty ge t"

definition parameter_memory where
  "parameter_memory ge t x s = s\<lparr>stack_slots := stack_slots s @
    [if copies_value ge t x then StackValue x else StackMoved, StackValue x]\<rparr>"
definition parameter_frame where
  "parameter_frame m uid s = enter_scope (empty_frame\<lparr>lexical_module := m\<rparr>)
     [(uid,Place (StackSlot (Suc (length (stack_slots s)))) [])]"

lemma var_parameter:
  assumes "intact x"
  shows "runs (\<lambda>k. bind_args k ge [(PVar mode (Local n uid),t)] [x]) s
    [(uid,Place (StackSlot (Suc (length (stack_slots s)))) [])] (parameter_memory ge t x s)"
  apply (rule runs_shift)
  using assms by (cases t; simp add: runs_def bind_args_def bind_value_def commit_bindings_def read_or_move_def
    move_place_def read_place_def alloc_slot_def bind_v_def pure_v_def emit_def parameter_memory_def
    list_update_append split: if_splits)

lemma tv_prepared_one:
  assumes ctx: "prepare_call ge path [] = Some (env,m,[],[(PVar mode (Local n uid),t)],b)"
    and arg: "intact x"
    and body: "tv_block_at env (parameter_frame m uid s) b (parameter_memory env t x s)
      (\<lambda>v u. Q v (cleanup_from (length (stack_slots s)) u))"
  shows "tv_call_at ge path [x] s Q"
  apply (rule call_stepI, simp only: eval_call_step_def ctx option.case prod.case run_body_def)
  apply (rule reaches_catch, rule reaches_bind)
  apply (rule reaches_from_run)
   apply (rule var_parameter[OF arg])
  using body unfolding eval_block_def parameter_frame_def
  by (simp add: empty_frame_def)

lemma tv_fn_one:
  assumes ctx: "linked_context ge path = Some (env,m,FnDecl attrs vis (FnSig name [] [(PVar mode (Local n uid),typ)] ret []) b)"
    and ty: "decl_type env m typ = Some t" and arg: "intact x"
    and body: "tv_block_at env (parameter_frame m uid s) b (parameter_memory env t x s)
      (\<lambda>v u. Q v (cleanup_from (length (stack_slots s)) u))"
  shows "tv_call_at ge path [x] s Q"
  by (rule tv_prepared_one[OF _ arg body]) (simp add: prepare_call_def ctx ty)

lemma mono_safe_witness:
  fixes A :: "nat \<Rightarrow> 'a action"
  assumes mono: "\<And>i j. i \<le> j \<Longrightarrow> action_mono (A i) (A j)"
    and witness: "execute (A k) s = (r,t)" "r \<noteq> ResTimeout" "safe_outcome Q r t"
    and obs: "execute (A l) s = (r',t')"
  shows "safe_outcome Q r' t'"
proof (cases "r' = ResTimeout")
  case False
  have "execute (A (max k l)) s = (r,t)"
    using mono[of k "max k l", OF max.cobounded1] witness unfolding action_mono_def by blast
  moreover have "execute (A (max k l)) s = (r',t')"
    using mono[of l "max k l", OF max.cobounded2] obs False unfolding action_mono_def by blast
  ultimately show ?thesis using witness by simp
qed simp

lemma reaches_safe:
  assumes mono: "\<And>i j. i \<le> j \<Longrightarrow> action_mono (A i) (A j)" and pre: "reaches A s Q"
    and obs: "execute (A l) s = (r,t)"
  shows "safe_outcome Q r t"
proof -
  from pre obtain v u where run: "runs A s v u" and q: "Q v u" unfolding reaches_def by blast
  from runsE[OF run] obtain k where val: "execute (A k) s = (ResVal v,u)" by blast
  show ?thesis by (rule mono_safe_witness[where A=A, OF _ val _ _ obs]) (auto intro: mono simp: q)
qed

lemma total_implies_safe:
  "tv_ok ge fr P e Q \<Longrightarrow> tv_safe ge fr P e Q"
  unfolding tv_ok_def tv_safe_def by (intro allI impI, rule reaches_safe[where A="\<lambda>k. eval_expr k ge fr e"], erule eval_expr_mono, blast, assumption)
lemma fn_total_implies_safe:
  "fn_refines ge p Pre Post \<Longrightarrow> fn_refines_safe ge p Pre Post"
  unfolding fn_refines_def fn_refines_safe_def apply (intro allI impI)
  subgoal for xs s k r t by (rule reaches_safe[where A="\<lambda>k. eval_call k ge p xs"], erule eval_call_mono, blast, assumption)
  done

lemma tv_clone_var_exact:
  assumes lookup: "map_of (variables fr) uid = Some p" and read: "execute (read_place p) s = (ResVal v,s)"
    and clone: "reaches (\<lambda>k. clone_val k v) s Q"
  shows "tv_expr_at ge fr (Expr (EMethod (Expr (EVar (Local n uid)) (Some ty)) SYM_CLONE [] [] (Some [SYM_CLONE])) (Some ty)) s Q"
proof -
  have same: "clone_receiver k ty ty x = clone_val k x" for k x by (cases k) simp_all
  show ?thesis
    by (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors same, rule reaches_bind, rule reaches_bind,
        rule tv_place_var[OF lookup], rule reaches_const[OF read], simp add: same clone)
qed

lemma reaches_constant_iff:
  "reaches (\<lambda>_. a) s Q \<longleftrightarrow> (case execute a s of (ResVal v,t) \<Rightarrow> Q v t | _ \<Rightarrow> False)"
  by (auto simp: reaches_def split: prod.splits outcome.splits)

lemma clone_box_int_exact:
  assumes "at_nat (heap_cells s) h = Some (BoxValue (VInt tag a))"
    and post: "Q (VBox (length (heap_cells s))) (s\<lparr>heap_cells := heap_cells s @ [BoxValue (VInt tag a)]\<rparr>)"
  shows "reaches (\<lambda>k. clone_val k (VBox h)) s Q"
proof -
  have run: "execute (clone_val (Suc (Suc 0)) (VBox h)) s =
    (ResVal (VBox (length (heap_cells s))),s\<lparr>heap_cells := heap_cells s @ [BoxValue (VInt tag a)]\<rparr>)"
    using assms by (simp add: read_heap_root bind_v_def alloc_heap_def pure_v_def emit_def)
  show ?thesis unfolding reaches_def using runs_monoI[where A="\<lambda>k. clone_val k (VBox h)", OF run clone_val_mono] post by blast
qed

end
