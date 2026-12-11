theory TV_Refine
  imports TV_Mem_Props
begin

section \<open>Owned values and shared references\<close>

type_synonym 'a value_rel = "memory \<Rightarrow> heap_id set \<Rightarrow> rval \<Rightarrow> 'a \<Rightarrow> bool"
definition wf_rel :: "'a value_rel \<Rightarrow> bool" where
  "wf_rel R \<longleftrightarrow> (\<forall>s H v a. R s H v a \<longrightarrow> intact v \<and> valid_heap s H \<and>
    (\<forall>t. heap_agrees_on H s t \<longrightarrow> mem_extends s t \<longrightarrow> R t H v a))"
lemma wf_intact: "wf_rel R \<Longrightarrow> R s H v a \<Longrightarrow> intact v" unfolding wf_rel_def by blast
lemma wf_valid: "wf_rel R \<Longrightarrow> R s H v a \<Longrightarrow> valid_heap s H" unfolding wf_rel_def by blast
lemma wf_frame: "wf_rel R \<Longrightarrow> R s H v a \<Longrightarrow> heap_agrees_on H s t \<Longrightarrow> mem_extends s t \<Longrightarrow> R t H v a"
  unfolding wf_rel_def by blast

definition rel_unit :: "unit value_rel" where "rel_unit s H v a \<longleftrightarrow> H = {} \<and> v = VUnit"
definition rel_bool :: "bool value_rel" where "rel_bool s H v a \<longleftrightarrow> H = {} \<and> v = VBool a"
definition rel_int :: "int_ty \<Rightarrow> int value_rel" where "rel_int tag s H v a \<longleftrightarrow> H = {} \<and> v = VInt tag a"

definition rel_pair :: "'a value_rel \<Rightarrow> 'b value_rel \<Rightarrow> ('a \<times> 'b) value_rel" where
  "rel_pair R T s H v a \<longleftrightarrow> (\<exists>I J x y. H = I \<union> J \<and> I \<inter> J = {} \<and> v = VTuple [x,y] \<and>
    R s I x (fst a) \<and> T s J y (snd a))"
definition rel_box :: "'a value_rel \<Rightarrow> 'a value_rel" where
  "rel_box R s H v a \<longleftrightarrow> (\<exists>h x. v = VBox h \<and> h \<in> H \<and> at_nat (heap_cells s) h = Some (Alive x) \<and>
    R s (H - {h}) x a)"
definition rel_shared_ref :: "'a value_rel \<Rightarrow> 'a value_rel" where
  "rel_shared_ref R s H v a \<longleftrightarrow> (\<exists>p x. v = VRef Shared p \<and>
    run_action (read_place p) s = (ResVal x,s) \<and> R s H x a)"

lemma wf_scalars: "wf_rel rel_unit" "wf_rel rel_bool" "wf_rel (rel_int tag)"
  by (simp_all add: wf_rel_def rel_unit_def rel_bool_def rel_int_def valid_heap_def)

lemma wf_relI:
  assumes "\<And>s H v a. R s H v a \<Longrightarrow> intact v"
    "\<And>s H v a. R s H v a \<Longrightarrow> valid_heap s H"
    "\<And>s H v a t. R s H v a \<Longrightarrow> heap_agrees_on H s t \<Longrightarrow> mem_extends s t \<Longrightarrow> R t H v a"
  shows "wf_rel R" unfolding wf_rel_def using assms by blast

lemma wf_pair:
  assumes r: "wf_rel R" and u: "wf_rel T"
  shows "wf_rel (rel_pair R T)"
proof (rule wf_relI)
  show "\<And>s H v a. rel_pair R T s H v a \<Longrightarrow> intact v"
    unfolding rel_pair_def by (auto dest: wf_intact[OF r] wf_intact[OF u])
  show "\<And>s H v a. rel_pair R T s H v a \<Longrightarrow> valid_heap s H"
    unfolding rel_pair_def using wf_valid[OF r] wf_valid[OF u] unfolding valid_heap_def by blast
  show "\<And>s H v a t. rel_pair R T s H v a \<Longrightarrow> heap_agrees_on H s t \<Longrightarrow> mem_extends s t \<Longrightarrow> rel_pair R T t H v a"
  proof -
    fix s H v a t assume pair: "rel_pair R T s H v a" and eq: "heap_agrees_on H s t" and ext: "mem_extends s t"
    from pair obtain I J x y where parts: "H = I \<union> J" "I \<inter> J = {}" "v = VTuple [x,y]"
      "R s I x (fst a)" "T s J y (snd a)" unfolding rel_pair_def by blast
    have i: "heap_agrees_on I s t" and j: "heap_agrees_on J s t" using eq parts(1)
      unfolding heap_agrees_on_def by blast+
    from parts(1-3) wf_frame[OF r parts(4) i ext] wf_frame[OF u parts(5) j ext]
      show "rel_pair R T t H v a" unfolding rel_pair_def by blast
  qed
qed

lemma wf_box:
  assumes r: "wf_rel R"
  shows "wf_rel (rel_box R)"
proof (rule wf_relI)
  show "\<And>s H v a. rel_box R s H v a \<Longrightarrow> intact v" unfolding rel_box_def by auto
  show "\<And>s H v a. rel_box R s H v a \<Longrightarrow> valid_heap s H"
    unfolding rel_box_def using wf_valid[OF r] unfolding valid_heap_def by (auto split: if_splits; blast)
  show "\<And>s H v a t. rel_box R s H v a \<Longrightarrow> heap_agrees_on H s t \<Longrightarrow> mem_extends s t \<Longrightarrow> rel_box R t H v a"
  proof -
    fix s H v a t assume box: "rel_box R s H v a" and eq: "heap_agrees_on H s t" and ext: "mem_extends s t"
    from box obtain h x where parts: "v = VBox h" "h \<in> H" "at_nat (heap_cells s) h = Some (Alive x)"
      "R s (H - {h}) x a" unfolding rel_box_def by blast
    have cell: "at_nat (heap_cells t) h = Some (Alive x)" using parts eq unfolding heap_agrees_on_def by metis
    have sub: "heap_agrees_on (H - {h}) s t" by (rule heap_agrees_on_subset[OF _ eq]) auto
    from parts(1,2) cell wf_frame[OF r parts(4) sub ext] show "rel_box R t H v a" unfolding rel_box_def by blast
  qed
qed

lemma shared_ref_frame:
  assumes "wf_rel R" "rel_shared_ref R s H (VRef Shared p) a"
    "\<And>x. run_action (read_place p) s = (ResVal x,s) \<Longrightarrow> run_action (read_place p) t = (ResVal x,t)"
    "heap_agrees_on H s t" "mem_extends s t"
  shows "rel_shared_ref R t H (VRef Shared p) a"
proof -
  obtain x where read: "run_action (read_place p) s = (ResVal x,s)" and rx: "R s H x a"
    using assms(2) unfolding rel_shared_ref_def by auto
  from assms(3)[OF read] wf_frame[OF assms(1) rx assms(4,5)]
    show ?thesis unfolding rel_shared_ref_def by blast
qed

lemma shared_ref_root_frame:
  assumes "wf_rel R" "rel_shared_ref R s H (VRef Shared (Place root path)) a"
    "root_value s root = root_value t root" "heap_agrees_on H s t" "mem_extends s t"
  shows "rel_shared_ref R t H (VRef Shared (Place root path)) a"
  apply (rule shared_ref_frame[OF assms(1,2) _ assms(4,5)])
  using assms(3) unfolding read_place_def bind_v_def
  by (cases "Option.bind (root_value t root) (project_value path)") (auto simp: emit_def pure_v_def split: if_splits)

lemma shared_ref_stack_frame:
  assumes "wf_rel R" "rel_shared_ref R s H (VRef Shared (Place (StackSlot i) path)) a"
    "i \<in> S" "stack_agrees_on S s t" "heap_agrees_on H s t" "mem_extends s t"
  shows "rel_shared_ref R t H (VRef Shared (Place (StackSlot i) path)) a"
  apply (rule shared_ref_root_frame[OF assms(1,2) _ assms(5,6)])
  using assms(3,4) by (simp add: stack_agrees_on_def del: at_nat.simps)

section \<open>Combining terminating executions\<close>

text \<open>A stable witness records the exact intermediate memory. Two sequential
  witnesses can therefore use the larger of their two fuel thresholds.\<close>

definition runs where
  "runs A s v t \<longleftrightarrow> (\<exists>n::nat. \<forall>k\<ge>n. run_action (A k) s = (ResVal v,t))"
definition reaches where
  "reaches A s Q \<longleftrightarrow> (\<exists>v t. runs A s v t \<and> Q v t)"

lemma runs_monoI:
  assumes "run_action (A n) s = (ResVal v,t)" "\<And>k. n \<le> k \<Longrightarrow> action_mono (A n) (A k)"
  shows "runs A s v t"
  using assms unfolding runs_def action_mono_def by (metis outcome.distinct)
lemma runsE: "runs A s v t \<Longrightarrow> \<exists>k. run_action (A k) s = (ResVal v,t)"
  unfolding runs_def by blast
lemma runs_const[simp]: "runs (\<lambda>_. a) s v t \<longleftrightarrow> run_action a s = (ResVal v,t)"
  unfolding runs_def by auto
lemma runs_shift: "runs (\<lambda>k. A (Suc k)) s v t \<Longrightarrow> runs A s v t"
  unfolding runs_def by (metis Suc_le_D Suc_le_mono)
lemma runs_bind:
  assumes "runs A s x t" "runs (\<lambda>k. f k x) t v u"
  shows "runs (\<lambda>k. bind_v (A k) (f k)) s v u"
proof -
  obtain m n where m: "\<And>k. m \<le> k \<Longrightarrow> run_action (A k) s = (ResVal x,t)"
    and n: "\<And>k. n \<le> k \<Longrightarrow> run_action (f k x) t = (ResVal v,u)"
    using assms unfolding runs_def by blast
  show ?thesis unfolding runs_def
    by (intro exI[of _ "max m n"] allI impI) (simp add: bind_v_def m n le_max_iff_disj max.bounded_iff)
qed

lemma reaches_bind:
  "reaches A s (\<lambda>x t. reaches (\<lambda>k. f k x) t Q) \<Longrightarrow> reaches (\<lambda>k. bind_v (A k) (f k)) s Q"
  unfolding reaches_def by (blast intro: runs_bind)
lemma reaches_shift: "reaches (\<lambda>k. A (Suc k)) s Q \<Longrightarrow> reaches A s Q"
  unfolding reaches_def by (blast intro: runs_shift)
lemma reaches_const: "run_action act s = (ResVal v,t) \<Longrightarrow> Q v t \<Longrightarrow> reaches (\<lambda>_. act) s Q"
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
  "wf_rel R \<Longrightarrow> R s H v a \<Longrightarrow> clone_frame s t \<Longrightarrow> R t H v a"
  by (meson wf_frame wf_valid clone_frame_agrees)

definition clone_rel :: "'a value_rel \<Rightarrow> bool" where
  "clone_rel R \<longleftrightarrow> (\<forall>s H v a. R s H v a \<longrightarrow> (\<exists>w t J.
    runs (\<lambda>k. clone_val k v) s w t \<and> J \<inter> {..<length (heap_cells s)} = {} \<and> R t J w a))"

lemma scalar_runs:
  "runs (\<lambda>k. clone_val k VUnit) s VUnit s"
  "runs (\<lambda>k. clone_val k (VBool a)) s (VBool a) s"
  "runs (\<lambda>k. clone_val k (VInt tag b)) s (VInt tag b) s"
  by (rule runs_shift, simp add: pure_v_def emit_def)+

lemma clone_scalars: "clone_rel rel_unit" "clone_rel rel_bool" "clone_rel (rel_int tag)"
  unfolding clone_rel_def rel_unit_def rel_bool_def rel_int_def
  by (auto intro: scalar_runs)

lemma read_heap_root:
  "at_nat (heap_cells s) h = Some (Alive v) \<Longrightarrow> intact v \<Longrightarrow>
   run_action (read_place (Place (HeapCell h) [])) s = (ResVal v,s)"
  by (simp add: read_place_def bind_v_def emit_def pure_v_def del: at_nat.simps)

lemma clone_box:
  assumes wf: "wf_rel R" and deep: "clone_rel R"
  shows "clone_rel (rel_box R)"
proof (unfold clone_rel_def, intro allI impI)
  fix s H v a assume "rel_box R s H v a"
  then obtain h x where v: "v = VBox h" and cell: "at_nat (heap_cells s) h = Some (Alive x)"
    and x: "R s (H - {h}) x a" unfolding rel_box_def by blast
  obtain y t J where run: "runs (\<lambda>k. clone_val k x) s y t"
    and fresh: "J \<inter> {..<length (heap_cells s)} = {}" and y: "R t J y a"
    using deep x unfolding clone_rel_def by blast
  let ?j = "length (heap_cells t)"
  let ?u = "t\<lparr>heap_cells := heap_cells t @ [Alive y]\<rparr>"
  have alloc: "runs (\<lambda>_. alloc_heap y) t ?j ?u" by (simp add: alloc_heap_def)
  have read: "runs (\<lambda>_. read_place (Place (HeapCell h) [])) s x s"
    by (simp add: read_heap_root[OF cell wf_intact[OF wf x]])
  have cloned: "runs (\<lambda>k. clone_val k v) s (VBox ?j) ?u"
    apply (rule runs_shift) unfolding v clone_val.simps rval.case
    by (rule runs_bind[OF read], rule runs_bind[OF run], rule runs_bind[OF alloc], rule runs_pure)
  have valid: "valid_heap t J" by (rule wf_valid[OF wf y])
  then have j: "?j \<notin> J" by (auto simp: valid_heap_def)
  have y': "R ?u J y a" by (rule clone_transport[OF wf y]) (auto simp: clone_frame_def)
  have box: "rel_box R ?u (insert ?j J) (VBox ?j) a"
    unfolding rel_box_def using j y' by auto
  have "?j \<ge> length (heap_cells s)" using runs_clone_frame[OF run] by (auto simp: clone_frame_def)
  then have fresh_box: "insert ?j J \<inter> {..<length (heap_cells s)} = {}" using fresh by auto
  from cloned box fresh_box show "\<exists>w t J. runs (\<lambda>k. clone_val k v) s w t \<and>
    J \<inter> {..<length (heap_cells s)} = {} \<and> rel_box R t J w a" by blast
qed

lemma clone_pair:
  assumes wf: "wf_rel R" "wf_rel T" and cl: "clone_rel R" "clone_rel T"
  shows "clone_rel (rel_pair R T)"
proof (unfold clone_rel_def, intro allI impI)
  fix s H v a assume "rel_pair R T s H v a"
  then obtain I J x y where v: "v = VTuple [x,y]" and x: "R s I x (fst a)"
    and y: "T s J y (snd a)" unfolding rel_pair_def by blast
  obtain x' t I' where rx: "runs (\<lambda>k. clone_val k x) s x' t" and
    fx: "I' \<inter> {..<length (heap_cells s)} = {}" and x': "R t I' x' (fst a)"
    using x cl(1) unfolding clone_rel_def by blast
  have yt: "T t J y (snd a)" by (rule clone_transport[OF wf(2) y runs_clone_frame[OF rx]])
  obtain y' u J' where ry: "runs (\<lambda>k. clone_val k y) t y' u" and
    fy: "J' \<inter> {..<length (heap_cells t)} = {}" and y': "T u J' y' (snd a)"
    using yt cl(2) unfolding clone_rel_def by blast
  have xu: "R u I' x' (fst a)" by (rule clone_transport[OF wf(1) x' runs_clone_frame[OF ry]])
  have sep: "I' \<inter> J' = {}" using wf_valid[OF wf(1) x'] fy unfolding valid_heap_def by auto
  have fresh: "(I' \<union> J') \<inter> {..<length (heap_cells s)} = {}"
    using fx fy runs_clone_frame[OF rx] unfolding clone_frame_def by auto
  have tup: "rel_pair R T u (I' \<union> J') (VTuple [x',y']) a"
    unfolding rel_pair_def using sep xu y' by blast
  have run: "runs (\<lambda>k. clone_val k v) s (VTuple [x',y']) u"
    apply (rule runs_shift) unfolding v clone_val.simps rval.case
    apply (rule runs_bind)
     apply (rule runs_list_cons[where f=clone_val, OF rx], rule runs_list_cons[where f=clone_val, OF ry])
     apply (simp only: list_v.simps, rule runs_pure)
    by (rule runs_pure)
  from run fresh tup show "\<exists>w t J. runs (\<lambda>k. clone_val k v) s w t \<and>
    J \<inter> {..<length (heap_cells s)} = {} \<and> rel_pair R T t J w a" by blast
qed

theorem clone_val_refines:
  assumes "wf_rel R" "clone_rel R" "R s H v a"
  obtains k w t J where "run_action (clone_val k v) s = (ResVal w,t)" "mem_extends s t"
    "stack_agrees_on UNIV s t" "heap_agrees_on H s t"
    "J \<inter> {..<length (heap_cells s)} = {}" "J \<inter> H = {}" "R t J w a"
proof -
  obtain w t J where run: "runs (\<lambda>k. clone_val k v) s w t" and
    fresh: "J \<inter> {..<length (heap_cells s)} = {}" and post: "R t J w a"
    using assms unfolding clone_rel_def by blast
  have valid: "valid_heap s H" by (rule wf_valid[OF assms(1,3)])
  from runsE[OF run] clone_frame_agrees[OF runs_clone_frame[OF run] valid] fresh post
    valid show thesis using that unfolding valid_heap_def by blast
qed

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
  "fn_refines ge path Pre Post \<longleftrightarrow> (\<forall>xs s. Pre xs s \<longrightarrow> tv_call_at ge path xs s (Post xs))"

fun safe_outcome where
  "safe_outcome Q (ResVal v) s = Q v s" | "safe_outcome Q ResPanic s = True"
| "safe_outcome Q ResTimeout s = True" | "safe_outcome Q (ResReturn v) s = False"
| "safe_outcome Q ResStuck s = False"

definition tv_safe where
  "tv_safe ge fr P e Q \<longleftrightarrow> (\<forall>s k r t. P s \<longrightarrow> run_action (eval_expr k ge fr e) s = (r,t) \<longrightarrow> safe_outcome Q r t)"
definition fn_refines_safe where
  "fn_refines_safe ge path Pre Post \<longleftrightarrow> (\<forall>xs s k r t. Pre xs s \<longrightarrow> run_action (eval_call k ge path xs) s = (r,t) \<longrightarrow> safe_outcome (Post xs) r t)"

lemma reaches_iff_ex:
  assumes "\<And>k l. k \<le> l \<Longrightarrow> action_mono (A k) (A l)"
  shows "reaches A s Q \<longleftrightarrow> (\<exists>k v t. run_action (A k) s = (ResVal v,t) \<and> Q v t)"
  unfolding reaches_def by (meson assms runsE runs_monoI)

lemma tv_ok_iff:
  "tv_ok ge fr P e Q \<longleftrightarrow> (\<forall>s. P s \<longrightarrow> (\<exists>k v t. run_action (eval_expr k ge fr e) s = (ResVal v,t) \<and> Q v t))"
  by (simp only: tv_ok_def reaches_iff_ex[OF eval_expr_mono])

lemma tv_block_ok_iff:
  "tv_block_ok ge fr P b Q \<longleftrightarrow> (\<forall>s. P s \<longrightarrow> (\<exists>k v t. run_action (eval_block k ge fr b) s = (ResVal v,t) \<and> Q v t))"
  by (simp only: tv_block_ok_def reaches_iff_ex[OF eval_block_mono])

lemma tv_stmt_ok_iff:
  "tv_stmt_ok ge fr P st Q \<longleftrightarrow> (\<forall>s. P s \<longrightarrow> (\<exists>k v t. run_action (eval_stmt k ge fr st) s = (ResVal v,t) \<and> Q v t))"
  by (simp only: tv_stmt_ok_def reaches_iff_ex[OF eval_stmt_mono])

lemma fn_refines_iff:
  "fn_refines ge p Pre Post \<longleftrightarrow> (\<forall>xs s. Pre xs s \<longrightarrow> (\<exists>k v t. run_action (eval_call k ge p xs) s = (ResVal v,t) \<and> Post xs v t))"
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

lemma bind_pure_left[simp]: "bind_v (pure_v v) f = f v"
  by (cases "f v") (simp add: bind_v_def pure_v_def emit_def)
lemma reaches_alloc_heap[simp]:
  "reaches (\<lambda>_. alloc_heap x) s Q \<longleftrightarrow> Q (length (heap_cells s)) (s\<lparr>heap_cells := heap_cells s @ [Alive x]\<rparr>)"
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

lemma call_stepI:
  "reaches (\<lambda>k. eval_call_step k (eval_fuel k) ge p xs) s Q \<Longrightarrow> tv_call_at ge p xs s Q"
  unfolding eval_call_def by (rule reaches_shift) (simp only: eval_fuel.simps eval_step_def evaluator.select_convs)

lemmas tv_selectors = eval_expr_def[symmetric] eval_place_def[symmetric] eval_stmt_def[symmetric]
  eval_arms_def[symmetric] eval_call_def[symmetric]

lemma reaches_bind_const:
  "run_action a s = (ResVal x,t) \<Longrightarrow> reaches (\<lambda>k. f k x) t Q \<Longrightarrow> reaches (\<lambda>k. bind_v a (f k)) s Q"
  by (rule reaches_bind, erule reaches_const, assumption)

lemma tv_lit:
  "literal_val t l = ResVal x \<Longrightarrow> Q x s \<Longrightarrow> tv_expr_at ge fr (Expr (ELit l) (Some t)) s Q"
  by (rule expr_stepI) (simp add: Let_def eval_expr_step_def)

lemma tv_var_copy:
  "map_of (variables fr) uid = Some p \<Longrightarrow> copy_ty ge t \<Longrightarrow> run_action (read_place p) s = (ResVal x,s) \<Longrightarrow>
   Q x s \<Longrightarrow> tv_expr_at ge fr (Expr (EVar (Local n uid)) (Some t)) s Q"
  by (rule expr_stepI) (simp add: Let_def eval_expr_step_def read_or_move_def reaches_def)
lemma tv_var_move:
  "map_of (variables fr) uid = Some p \<Longrightarrow> \<not>copy_ty ge t \<Longrightarrow> run_action (move_place p) s = (ResVal x,u) \<Longrightarrow>
   Q x u \<Longrightarrow> tv_expr_at ge fr (Expr (EVar (Local n uid)) (Some t)) s Q"
  by (rule expr_stepI) (auto simp: eval_expr_step_def read_or_move_def reaches_def)

lemma tv_place_var:
  "map_of (variables fr) uid = Some p \<Longrightarrow> Q p s \<Longrightarrow> tv_place_at ge fr (Expr (EVar (Local n uid)) ann) s Q"
  by (rule place_stepI) (simp add: eval_place_step_def)
lemma tv_block:
  "tv_block_at ge fr b s Q \<Longrightarrow> tv_expr_at ge fr (Expr (EBlock b) (Some t)) s Q"
  by (rule expr_stepI) (simp add: Let_def eval_expr_step_def eval_block_def)
lemma tv_block_nil:
  "tv_expr_at ge fr e s Q \<Longrightarrow> tv_body_at ge fr (Body [] (Some e)) s Q"
  "Q VUnit s \<Longrightarrow> tv_body_at ge fr (Body [] None) s Q"
  by (rule body_stepI; simp add: eval_block_step_def tv_selectors)+
lemma tv_block_cons:
  "tv_stmt_at ge fr st s (\<lambda>fr' u. tv_body_at ge fr' (Body ss tail) u Q) \<Longrightarrow>
   tv_body_at ge fr (Body (st#ss) tail) s Q"
  by (rule body_stepI) (simp add: eval_block_step_def tv_selectors reaches_bind)
lemma tv_stmt_expr:
  "tv_expr_at ge fr e s (\<lambda>_ u. Q fr u) \<Longrightarrow> tv_stmt_at ge fr (SExpr e semi) s Q"
  by (rule stmt_stepI, simp add: eval_stmt_step_def tv_selectors, rule reaches_bind, simp)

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
  "tv_expr_at ge fr c s (\<lambda>v t. (v = VBool True \<and> tv_block_at ge fr b t Q) \<or>
    (v = VBool False \<and> (case alt of None \<Rightarrow> Q VUnit t | Some e \<Rightarrow> tv_expr_at ge fr e t Q))) \<Longrightarrow>
   tv_expr_at ge fr (Expr (EIf c b alt) (Some ty)) s Q"
  by (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors, rule reaches_bind)
     (erule reaches_weaken, auto simp: eval_block_def split: option.splits)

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
  by (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors del: make_ctor.simps, rule reaches_bind, assumption)
lemma tv_call:
  "fn_refines ge p Pre Post \<Longrightarrow> tv_expr_at ge fr f s (\<lambda>v t. v = VFunction p \<and>
    tv_args_at ge fr es t (\<lambda>xs u. Pre xs u)) \<Longrightarrow>
   (\<And>xs v u. Post xs v u \<Longrightarrow> Q v u) \<Longrightarrow> tv_expr_at ge fr (Expr (ECall f [] es) (Some ty)) s Q"
  apply (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors, rule reaches_bind)
  apply (erule reaches_weaken, elim conjE, simp, rule reaches_bind, erule reaches_weaken)
  unfolding fn_refines_def reaches_def eval_call_def by blast


lemma tv_box_new:
  "tv_expr_at ge fr e s (\<lambda>x t. Q (VBox (length (heap_cells t))) (t\<lparr>heap_cells := heap_cells t @ [Alive x]\<rparr>)) \<Longrightarrow>
   tv_expr_at ge fr (Expr (EBoxNew ts e) (Some ty)) s Q"
  by (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors, rule reaches_bind,
      erule reaches_weaken, rule reaches_bind, simp)

lemma box_new_footprint:
  assumes r: "wf_rel R" "R s H v a"
  defines "h \<equiv> length (heap_cells s)" and "t \<equiv> s\<lparr>heap_cells := heap_cells s @ [Alive v]\<rparr>"
  shows "rel_box R t (insert h H) (VBox h) a"
proof -
  have fresh: "h \<notin> H" using wf_valid[OF r] by (auto simp: h_def valid_heap_def)
  have "R t H v a" by (rule clone_transport[OF r]) (auto simp: clone_frame_def t_def)
  with fresh show ?thesis by (auto simp: rel_box_def t_def h_def)
qed

lemma tv_place_deref:
  "tv_place_at ge fr e s (\<lambda>p t. \<exists>v q. run_action (read_place p) t = (ResVal v,t) \<and> pointer_place v = Some q \<and> Q q t) \<Longrightarrow>
   tv_place_at ge fr (Expr (EUnOp OpDeref e) ann) s Q"
  by (rule place_stepI, simp add: eval_place_step_def tv_selectors, rule reaches_bind,
      erule reaches_weaken, elim exE conjE, erule reaches_bind_const, simp)
lemma tv_borrow_var:
  "map_of (variables fr) uid = Some p \<Longrightarrow> Q (VRef Shared p) s \<Longrightarrow>
   tv_expr_at ge fr (Expr (EBorrow Shared (Expr (EVar (Local n uid)) ann)) (Some ty)) s Q"
  by (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors, rule reaches_bind, rule tv_place_var, simp_all)
lemma tv_deref:
  "tv_place_at ge fr e s (\<lambda>p t. \<exists>v q. run_action (read_place p) t = (ResVal v,t) \<and> pointer_place v = Some q \<and>
    reaches (\<lambda>_. read_or_move ge ty q) t Q) \<Longrightarrow>
   tv_expr_at ge fr (Expr (EUnOp OpDeref e) (Some ty)) s Q"
  apply (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors, rule reaches_bind, rule reaches_bind)
  apply (erule reaches_weaken, elim exE conjE, erule reaches_const, simp)
  done

lemma tv_deref_box_copy:
  "copy_ty ge ty \<Longrightarrow> tv_place_at ge fr e s (\<lambda>p t. \<exists>h x. run_action (read_place p) t = (ResVal (VBox h),t) \<and>
    at_nat (heap_cells t) h = Some (Alive x) \<and> intact x \<and> Q x t) \<Longrightarrow>
   tv_expr_at ge fr (Expr (EUnOp OpDeref e) (Some ty)) s Q"
  apply (rule tv_deref, erule reaches_weaken)
  by (fastforce simp: read_or_move_def intro: reaches_const read_heap_root)

lemma move_heap_root:
  "at_nat (heap_cells s) h = Some (Alive x) \<Longrightarrow> intact x \<Longrightarrow>
   run_action (move_place (Place (HeapCell h) [])) s =
    (ResVal x,s\<lparr>heap_cells := (heap_cells s)[h := Moved]\<rparr>)"
  by (simp add: move_place_def bind_v_def read_heap_root pure_v_def emit_def del: at_nat.simps)
lemma tv_deref_box_move:
  "\<not>copy_ty ge ty \<Longrightarrow> tv_place_at ge fr e s (\<lambda>p t. \<exists>h x. run_action (read_place p) t = (ResVal (VBox h),t) \<and>
    at_nat (heap_cells t) h = Some (Alive x) \<and> intact x \<and> Q x (t\<lparr>heap_cells := (heap_cells t)[h := Moved]\<rparr>)) \<Longrightarrow>
   tv_expr_at ge fr (Expr (EUnOp OpDeref e) (Some ty)) s Q"
  apply (rule tv_deref, erule reaches_weaken)
  by (fastforce simp: read_or_move_def intro: reaches_const move_heap_root)

lemma moved_box_contents:
  assumes "wf_rel R" "rel_box R s H (VBox h) a"
    "at_nat (heap_cells s) h = Some (Alive x)"
  shows "R (s\<lparr>heap_cells := (heap_cells s)[h := Moved]\<rparr>) (H - {h}) x a"
  apply (rule wf_frame[OF assms(1)])
  using assms(2,3) apply (auto simp: rel_box_def simp del: at_nat.simps)[1]
   apply (auto simp: heap_agrees_on_def nth_list_update)
  by (simp add: mem_extends_def)
lemma tv_deref_ref_copy:
  "copy_ty ge ty \<Longrightarrow> tv_place_at ge fr e s (\<lambda>p t. \<exists>q x. run_action (read_place p) t = (ResVal (VRef Shared q),t) \<and>
    run_action (read_place q) t = (ResVal x,t) \<and> Q x t) \<Longrightarrow>
   tv_expr_at ge fr (Expr (EUnOp OpDeref e) (Some ty)) s Q"
  apply (rule tv_deref, erule reaches_weaken)
  by (fastforce simp: read_or_move_def intro: reaches_const)

lemma tv_clone_var:
  assumes lookup: "map_of (variables fr) uid = Some p" and read: "run_action (read_place p) s = (ResVal v,s)"
    and rel: "wf_rel R" "clone_rel R" "R s H v a"
    and post: "\<And>w t J. R t J w a \<Longrightarrow> R t H v a \<Longrightarrow> mem_extends s t \<Longrightarrow> stack_agrees_on UNIV s t \<Longrightarrow> heap_agrees_on H s t \<Longrightarrow>
      J \<inter> {..<length (heap_cells s)} = {} \<Longrightarrow> J \<inter> H = {} \<Longrightarrow> Q w t"
  shows "tv_expr_at ge fr (Expr (EMethod (Expr (EVar (Local n uid)) (Some ty)) SYM_CLONE [] [] (Some [SYM_CLONE])) (Some ty)) s Q"
proof -
  obtain k w t J where run: "run_action (clone_val k v) s = (ResVal w,t)" and facts:
    "mem_extends s t" "stack_agrees_on UNIV s t" "heap_agrees_on H s t"
    "J \<inter> {..<length (heap_cells s)} = {}" "J \<inter> H = {}" "R t J w a" by (rule clone_val_refines[OF rel])
  have same: "clone_receiver k ty ty v = clone_val k v" for k by (cases k) simp_all
  have q: "Q w t" by (rule post[OF facts(6) wf_frame[OF rel(1,3) facts(3,1)] facts(1-5)])
  show ?thesis
    apply (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors same, rule reaches_bind, rule reaches_bind,
      rule tv_place_var[OF lookup], rule reaches_const[OF read])
    unfolding reaches_def same using runs_monoI[where A="\<lambda>k. clone_val k v", OF run clone_val_mono] q by blast
qed

text \<open>An rvalue initializer is materialized once. A dereference initializer
  instead selects the referent and binds by reading or moving from that place.\<close>

fun materializes where
  "materializes (EVar (Local n uid)) = False" | "materializes (EField e f) = False"
| "materializes (EUnOp OpDeref e) = False" | "materializes node = True"

lemma tv_place_rvalue:
  assumes "materializes node"
    "tv_expr_at ge fr (Expr node ann) s (\<lambda>v t. reaches (\<lambda>_. alloc_slot (Alive v)) t Q)"
  shows "tv_place_at ge fr (Expr node ann) s Q"
  apply (rule place_stepI)
  using assms by (cases node rule: materializes.cases) (simp_all add: eval_place_step_def tv_selectors reaches_bind)

lemma tv_stmt_let_var:
  assumes ty: "typeof_expr e = Some t"
    and init: "tv_place_at ge fr e s (\<lambda>p u. reaches (\<lambda>_. read_or_move ge t p) u
      (\<lambda>v w. reaches (\<lambda>_. alloc_slot (Alive v)) w (\<lambda>q z. Q (enter_scope fr [(uid,q)]) z)))"
  shows "tv_stmt_at ge fr (SLet (PVar mode (Local n uid)) ann (Some e)) s Q"
proof -
  have bind: "reaches (\<lambda>k. bind_value k ge (PVar mode (Local n uid)) t p) u B"
    if "reaches (\<lambda>_. read_or_move ge t p) u (\<lambda>v w. reaches (\<lambda>_. alloc_slot (Alive v)) w (\<lambda>q z. B [(uid,q)] z))"
    for p u B
    apply (rule reaches_shift, simp add: bind_value_def commit_bindings_def)
    apply (rule reaches_bind, rule reaches_bind)
    by (rule reaches_weaken[OF that], rule reaches_bind, simp)
  show ?thesis
    apply (rule stmt_stepI)
    apply (cases ann; simp add: eval_stmt_step_def tv_selectors ty)
    apply (rule reaches_bind, rule reaches_weaken[OF init], rule reaches_bind, rule bind, simp)+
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
    reaches (\<lambda>_. commit_bindings ge bs) t (\<lambda>owned u. tv_expr_at ge (enter_scope fr owned) e u Q)) \<Longrightarrow>
    tv_arms_at ge fr p ty (Arm pat None e # rest) s Q"
  by (rule arms_stepI, simp add: eval_arms_step_def tv_selectors, rule reaches_bind, erule reaches_weaken,
      elim exE conjE, simp add: reaches_bind)

lemma reaches_catch:
  "reaches A s Q \<Longrightarrow> reaches (\<lambda>k. catch_return (A k)) s Q"
  unfolding reaches_def runs_def catch_return_def by (fastforce split: prod.splits outcome.splits)

definition parameter_memory where
  "parameter_memory ge t x s = s\<lparr>stack_slots := stack_slots s @
    [if copy_ty ge t then Alive x else Moved, Alive x]\<rparr>"
definition parameter_frame where
  "parameter_frame m uid s = enter_scope (empty_frame\<lparr>lexical_module := m\<rparr>)
     [(uid,Place (StackSlot (Suc (length (stack_slots s)))) [])]"

lemma var_parameter:
  assumes "intact x" "decl_type ge m typ = Some t"
  shows "runs (\<lambda>k. list_v (\<lambda>((pat,typ),x). do {
    t \<leftarrow> require_v (decl_type ge m typ); q \<leftarrow> alloc_slot (Alive x); bind_value k ge pat t q })
    [((PVar mode (Local n uid),typ),x)]) s
    [[(uid,Place (StackSlot (Suc (length (stack_slots s)))) [])]] (parameter_memory ge t x s)"
  apply (rule runs_shift)
  using assms by (simp add: runs_def bind_value_def commit_bindings_def read_or_move_def
    move_place_def read_place_def alloc_slot_def bind_v_def pure_v_def emit_def parameter_memory_def
    list_update_append split: if_splits)

lemma tv_fn_one:
  assumes ctx: "function_context ge path = Some (env,m,FnDecl attrs vis (FnSig name gs [(PVar mode (Local n uid),typ)] ret ws) b)"
    and ty: "decl_type env m typ = Some t" and arg: "intact x"
    and body: "tv_block_at env (parameter_frame m uid s) b (parameter_memory env t x s) Q"
  shows "tv_call_at ge path [x] s Q"
  apply (rule call_stepI, simp only: eval_call_step_def ctx option.case prod.case fn_decl.case fn_sig.case
    list.size nat.simps HOL.refl simp_thms if_False zip_Cons_Cons zip_Nil)
  apply (rule reaches_bind)
  apply (rule reaches_from_run)
   apply (rule var_parameter[OF arg ty])
  using reaches_catch[OF body] unfolding eval_block_def parameter_frame_def
  by (simp add: empty_frame_def)

lemma mono_safe_witness:
  fixes A :: "nat \<Rightarrow> 'a action"
  assumes mono: "\<And>i j. i \<le> j \<Longrightarrow> action_mono (A i) (A j)"
    and witness: "run_action (A k) s = (r,t)" "r \<noteq> ResTimeout" "safe_outcome Q r t"
    and obs: "run_action (A l) s = (r',t')"
  shows "safe_outcome Q r' t'"
proof (cases "r' = ResTimeout")
  case False
  have "run_action (A (max k l)) s = (r,t)"
    using mono[of k "max k l", OF max.cobounded1] witness unfolding action_mono_def by blast
  moreover have "run_action (A (max k l)) s = (r',t')"
    using mono[of l "max k l", OF max.cobounded2] obs False unfolding action_mono_def by blast
  ultimately show ?thesis using witness by simp
qed simp

lemma reaches_safe:
  assumes mono: "\<And>i j. i \<le> j \<Longrightarrow> action_mono (A i) (A j)" and pre: "reaches A s Q"
    and obs: "run_action (A l) s = (r,t)"
  shows "safe_outcome Q r t"
proof -
  from pre obtain v u where run: "runs A s v u" and q: "Q v u" unfolding reaches_def by blast
  from runsE[OF run] obtain k where val: "run_action (A k) s = (ResVal v,u)" by blast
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
  assumes lookup: "map_of (variables fr) uid = Some p" and read: "run_action (read_place p) s = (ResVal v,s)"
    and clone: "reaches (\<lambda>k. clone_val k v) s Q"
  shows "tv_expr_at ge fr (Expr (EMethod (Expr (EVar (Local n uid)) (Some ty)) SYM_CLONE [] [] (Some [SYM_CLONE])) (Some ty)) s Q"
proof -
  have same: "clone_receiver k ty ty x = clone_val k x" for k x by (cases k) simp_all
  show ?thesis
    by (rule expr_stepI, simp add: Let_def eval_expr_step_def tv_selectors same, rule reaches_bind, rule reaches_bind,
        rule tv_place_var[OF lookup], rule reaches_const[OF read], simp add: same clone)
qed

lemma reaches_constant_iff:
  "reaches (\<lambda>_. a) s Q \<longleftrightarrow> (case run_action a s of (ResVal v,t) \<Rightarrow> Q v t | _ \<Rightarrow> False)"
  by (auto simp: reaches_def split: prod.splits outcome.splits)

lemma clone_box_int_exact:
  assumes "at_nat (heap_cells s) h = Some (Alive (VInt tag a))"
    and post: "Q (VBox (length (heap_cells s))) (s\<lparr>heap_cells := heap_cells s @ [Alive (VInt tag a)]\<rparr>)"
  shows "reaches (\<lambda>k. clone_val k (VBox h)) s Q"
proof -
  have run: "run_action (clone_val (Suc (Suc 0)) (VBox h)) s =
    (ResVal (VBox (length (heap_cells s))),s\<lparr>heap_cells := heap_cells s @ [Alive (VInt tag a)]\<rparr>)"
    using assms by (simp add: read_heap_root bind_v_def alloc_heap_def pure_v_def emit_def)
  show ?thesis unfolding reaches_def using runs_monoI[where A="\<lambda>k. clone_val k (VBox h)", OF run clone_val_mono] post by blast
qed

end
