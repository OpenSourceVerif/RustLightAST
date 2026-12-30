theory TV_Mem_Props
  imports RustLight_Semantics.RL_Cleanup_Props
begin

section \<open>Fuel and sequential composition\<close>

definition action_mono :: "'a action \<Rightarrow> 'a action \<Rightarrow> bool" where
  "action_mono a b \<longleftrightarrow> (\<forall>s r t. run a s = (r,t) \<longrightarrow> r \<noteq> ResTimeout \<longrightarrow> run b s = (r,t))"

named_theorems tv_struct "rules for structural traversal of evaluator actions"

lemma action_mono_refl[tv_struct]: "action_mono a a"
  by (simp add: action_mono_def)

lemma timeout_mono[tv_struct]: "action_mono (emit ResTimeout) a"
  by (simp add: action_mono_def emit_def)

lemma action_mono_if[tv_struct]:
  "(b \<Longrightarrow> action_mono a a') \<Longrightarrow> (\<not>b \<Longrightarrow> action_mono c c') \<Longrightarrow>
    action_mono (if b then a else c) (if b then a' else c')"
  by simp

lemma bind_v_mono[tv_struct]:
  "action_mono a b \<Longrightarrow> (\<And>x. action_mono (f x) (g x)) \<Longrightarrow> action_mono (bind_v a f) (bind_v b g)"
  unfolding action_mono_def bind_v_def
  by (fastforce split: prod.splits outcome.splits)

lemma list_v_mono[tv_struct]:
  "(\<And>x. action_mono (f x) (g x)) \<Longrightarrow> action_mono (list_v f xs) (list_v g xs)"
  by (induction xs) (auto intro!: tv_struct)

lemma protect_operand_mono[tv_struct]:
  "action_mono a b \<Longrightarrow> action_mono (protect_operand v a) (protect_operand v b)"
  unfolding action_mono_def protect_operand_def
  by (fastforce split: prod.splits outcome.splits)

lemma operands_mono[tv_struct]:
  "(\<And>x. action_mono (f x) (g x)) \<Longrightarrow> action_mono (operands value f xs) (operands value g xs)"
  by (induction xs) (auto intro!: bind_v_mono protect_operand_mono action_mono_refl)

lemma first_plan_mono[tv_struct]:
  "(\<And>x. action_mono (f x) (g x)) \<Longrightarrow> action_mono (first_plan f xs) (first_plan g xs)"
  by (induction xs) (auto intro!: tv_struct split: option.splits)

lemma catch_return_mono[tv_struct]: "action_mono a b \<Longrightarrow> action_mono (catch_return a) (catch_return b)"
  unfolding action_mono_def catch_return_def
  by (fastforce split: prod.splits outcome.splits)

lemma scoped_mono[tv_struct]:
  "action_mono a b \<Longrightarrow> action_mono (scoped close a) (scoped close b)"
  unfolding action_mono_def scoped_def Let_def
  by (fastforce split: prod.splits outcome.splits)

lemma finish_call_mono[tv_struct]:
  "action_mono a b \<Longrightarrow> action_mono (finish_call a) (finish_call b)"
  unfolding action_mono_def finish_call_def
  by (fastforce split: prod.splits outcome.splits)

lemma fuel_pair_induct[consumes 1, case_names zero step]:
  "k \<le> l \<Longrightarrow> (\<And>l. P 0 l) \<Longrightarrow> (\<And>k l. k \<le> l \<Longrightarrow> P k l \<Longrightarrow> P (Suc k) (Suc l)) \<Longrightarrow> P k l"
  by (induction k arbitrary: l) (auto, metis Suc_le_D Suc_le_mono)

text \<open>Traverse only the outer action. A case split is needed when the next action
  depends on a constructor. Branches under a bind are visited after its continuation
  has supplied the intermediate value.\<close>

method_setup action_structure = \<open>
  Attrib.thms >> (fn extra => fn ctxt =>
    let
      fun step i = Subgoal.FOCUS (fn {context = cx, prems, concl, ...} =>
        let
          val (_, args) = Term.strip_comb (HOLogic.dest_Trueprop (Thm.term_of concl))
          val act = List.last args
          val (head, xs) = Term.strip_comb act
          fun branch () =
            let
              val name = fst (dest_Const head)
              val (scrut, simps) =
                if name = @{const_name If} then (hd xs, @{thms if_True if_False})
                else let val sugar = the (Ctr_Sugar.ctr_sugar_of_case cx name)
                     in (nth xs (length (#ctrs sugar)), #case_thms sugar) end
              val ss = put_simpset HOL_basic_ss cx addsimps simps
            in Induct.cases_tac cx false [[SOME scrut]] NONE [] 1
               THEN ALLGOALS (asm_full_simp_tac ss) end
        in FIRST [assume_tac cx 1,
          resolve_tac cx (prems @ extra @ Named_Theorems.get cx @{named_theorems tv_struct}) 1,
          fn st => (branch () st handle Option.Option => Seq.empty | TERM _ => Seq.empty)]
        end) ctxt i
    in SIMPLE_METHOD (REPEAT_DETERM (step 1)) end)
\<close>

lemma clone_val_mono[tv_struct]:
  "k \<le> l \<Longrightarrow> action_mono (clone_val k v) (clone_val l v)"
  apply (induction k l arbitrary: v rule: fuel_pair_induct)
   apply (simp only: clone_val.simps timeout_mono)
  apply (simp only: clone_val.simps case_prod_beta)
  by action_structure

lemma clone_receiver_mono[tv_struct]:
  "k \<le> l \<Longrightarrow> action_mono (clone_receiver k u t v) (clone_receiver l u t v)"
  apply (induction k l arbitrary: u v rule: fuel_pair_induct)
   apply (simp only: clone_receiver.simps timeout_mono)
  apply (simp only: clone_receiver.simps Let_def case_prod_beta)
  by (action_structure Suc_le_mono[THEN iffD2])

lemma auto_field_mono[tv_struct]:
  "k \<le> l \<Longrightarrow> action_mono (auto_field k p f) (auto_field l p f)"
  apply (induction k l arbitrary: p rule: fuel_pair_induct)
   apply (simp only: auto_field.simps timeout_mono)
  apply (simp only: auto_field.simps Let_def case_prod_beta)
  by (action_structure Suc_le_mono[THEN iffD2])

lemma match_pattern_mono[tv_struct]:
  "k \<le> l \<Longrightarrow> action_mono (match_pattern_with k ge mode pat t p) (match_pattern_with l ge mode pat t p)"
  apply (induction k l arbitrary: mode pat t p rule: fuel_pair_induct)
   apply (simp only: match_pattern_with.simps timeout_mono)
  apply (simp only: match_pattern_with.simps Let_def case_prod_beta)
  by (action_structure Suc_le_mono[THEN iffD2])

lemma bind_value_mono[tv_struct]:
  "k \<le> l \<Longrightarrow> action_mono (bind_value k ge pat t p) (bind_value l ge pat t p)"
  unfolding bind_value_def by action_structure

definition evaluator_mono where
  "evaluator_mono a next \<longleftrightarrow>
    (\<forall>ge fr e. action_mono (eval_expr_at a ge fr e) (eval_expr_at next ge fr e)) \<and>
    (\<forall>ge fr e. action_mono (eval_place_at a ge fr e) (eval_place_at next ge fr e)) \<and>
    (\<forall>ge fr b. action_mono (eval_block_at a ge fr b) (eval_block_at next ge fr b)) \<and>
    (\<forall>ge fr st. action_mono (eval_stmt_at a ge fr st) (eval_stmt_at next ge fr st)) \<and>
    (\<forall>ge p ts vs. action_mono (eval_call_at a ge p ts vs) (eval_call_at next ge p ts vs)) \<and>
    (\<forall>ge fr p t arms. action_mono (eval_arms_at a ge fr p t arms) (eval_arms_at next ge fr p t arms))"

lemma evaluator_mono_expr[tv_struct]: "evaluator_mono a next \<Longrightarrow> action_mono (eval_expr_at a ge fr e) (eval_expr_at next ge fr e)"
  by (simp add: evaluator_mono_def)

lemma evaluator_mono_place[tv_struct]: "evaluator_mono a next \<Longrightarrow> action_mono (eval_place_at a ge fr e) (eval_place_at next ge fr e)"
  by (simp add: evaluator_mono_def)

lemma evaluator_mono_block[tv_struct]: "evaluator_mono a next \<Longrightarrow> action_mono (eval_block_at a ge fr b) (eval_block_at next ge fr b)"
  by (simp add: evaluator_mono_def)

lemma evaluator_mono_stmt[tv_struct]: "evaluator_mono a next \<Longrightarrow> action_mono (eval_stmt_at a ge fr st) (eval_stmt_at next ge fr st)"
  by (simp add: evaluator_mono_def)

lemma evaluator_mono_call[tv_struct]: "evaluator_mono a next \<Longrightarrow> action_mono (eval_call_at a ge p ts vs) (eval_call_at next ge p ts vs)"
  by (simp add: evaluator_mono_def)

lemma evaluator_mono_arms[tv_struct]: "evaluator_mono a next \<Longrightarrow> action_mono (eval_arms_at a ge fr p t arms) (eval_arms_at next ge fr p t arms)"
  by (simp add: evaluator_mono_def)


lemma callable_step:
  "callable_place (Suc k) p = (do { v \<leftarrow> read_place p;
     case pointer_place v of None \<Rightarrow> pure_v (p,v) | Some q \<Rightarrow> callable_place k q })"
  by (subst callable_place.simps) simp

lemma callable_mono[tv_struct]:
  "k \<le> l \<Longrightarrow> action_mono (callable_place k p) (callable_place l p)"
  apply (induction k l arbitrary: p rule: fuel_pair_induct)
   apply (simp add: timeout_mono)
  unfolding callable_step by action_structure

lemma loop_mono[tv_struct]:
  "action_mono a b \<Longrightarrow> action_mono c d \<Longrightarrow> action_mono (run_loop_body a c) (run_loop_body b d)"
  unfolding action_mono_def run_loop_body_def
  by (fastforce split: prod.splits outcome.splits rval.splits)

lemma conditions_mono[tv_struct]:
  assumes fuel: "k \<le> l" and ev: "evaluator_mono a b"
  shows "action_mono (run_conditions k a ge fr cs) (run_conditions l b ge fr cs)"
proof (induction cs arbitrary: fr)
  case Nil show ?case by (simp add: action_mono_refl)
next
  case (Cons x cs)
  show ?case using Cons.IH fuel ev
    by (cases x, simp only: run_conditions.simps, action_structure)
qed

lemma args_mono[tv_struct]:
  "k \<le> l \<Longrightarrow> action_mono (bind_args k ge ps xs) (bind_args l ge ps xs)"
  unfolding bind_args_def case_prod_beta by action_structure

lemma body_mono[tv_struct]:
  "k \<le> l \<Longrightarrow> evaluator_mono a b \<Longrightarrow>
   action_mono (run_body k a ge m theta ps block xs) (run_body l b ge m theta ps block xs)"
  unfolding run_body_def case_prod_beta Let_def by action_structure

lemma iterate_values_mono[tv_struct]:
  "(\<And>v p. action_mono (f v p) (g v p)) \<Longrightarrow>
    action_mono (iterate_values f ps a) (iterate_values g ps a)"
  by (induction ps arbitrary: a) (auto intro!: bind_v_mono action_mono_refl)

lemma fold_bytes_mono[tv_struct]:
  "(\<And>p f args. action_mono (call p f args) (call' p f args)) \<Longrightarrow>
    action_mono (fold_bytes call vs) (fold_bytes call' vs)"
  unfolding fold_bytes_def case_prod_beta by action_structure

lemma number_operator_mono[tv_struct]:
  "(\<And>x. action_mono (sub x) (sub' x)) \<Longrightarrow> (\<And>x. action_mono (ref x) (ref' x)) \<Longrightarrow>
   action_mono (number_operator ge sub ref e t) (number_operator ge sub' ref' e t)"
  unfolding number_operator_def by action_structure

lemma eval_fuel_mono:
  "k \<le> l \<Longrightarrow> evaluator_mono (eval_fuel k) (eval_fuel l)"
proof (induction k l rule: fuel_pair_induct)
  case (zero l)
  show ?case by (simp add: evaluator_mono_def timeout_evaluator_def timeout_mono)
next
  case (step k l)
  show ?case
    unfolding eval_fuel.simps(2) evaluator_mono_def
    apply (intro conjI allI)
    unfolding eval_step_def evaluator.select_convs
      eval_expr_step_def eval_place_step_def eval_block_step_def eval_stmt_step_def eval_call_step_def eval_arms_step_def
      eval_path_def checked_index_place_def apply_value_def invoke_method_def
    apply (simp_all only: Let_def case_prod_beta)
    using step by action_structure
qed

lemma eval_expr_mono: "k \<le> l \<Longrightarrow> action_mono (eval_expr k ge fr e) (eval_expr l ge fr e)"
  unfolding eval_expr_def by (rule evaluator_mono_expr[OF eval_fuel_mono])

lemma eval_place_mono: "k \<le> l \<Longrightarrow> action_mono (eval_place k ge fr e) (eval_place l ge fr e)"
  unfolding eval_place_def by (rule evaluator_mono_place[OF eval_fuel_mono])

lemma eval_block_mono: "k \<le> l \<Longrightarrow> action_mono (eval_block k ge fr b) (eval_block l ge fr b)"
  unfolding eval_block_def by (rule evaluator_mono_block[OF eval_fuel_mono])

lemma eval_stmt_mono: "k \<le> l \<Longrightarrow> action_mono (eval_stmt k ge fr st) (eval_stmt l ge fr st)"
  unfolding eval_stmt_def by (rule evaluator_mono_stmt[OF eval_fuel_mono])

lemma eval_call_mono: "k \<le> l \<Longrightarrow> action_mono (eval_call k ge p vs) (eval_call l ge p vs)"
  unfolding eval_call_def by (rule evaluator_mono_call[OF eval_fuel_mono])

lemma eval_arms_mono: "k \<le> l \<Longrightarrow> action_mono (eval_arms k ge fr p t arms) (eval_arms l ge fr p t arms)"
  unfolding eval_arms_def by (rule evaluator_mono_arms[OF eval_fuel_mono])

section \<open>Memory extension and local frames\<close>

definition mem_extends :: "memory \<Rightarrow> memory \<Rightarrow> bool" where
  "mem_extends s t \<longleftrightarrow> length (stack_slots s) \<le> length (stack_slots t) \<and> length (heap_cells s) \<le> length (heap_cells t)"

text \<open>These bounds concern allocated indices, including retired ones.
  Readability is required separately by valid_footprint.\<close>
definition valid_stack :: "memory \<Rightarrow> slot_id set \<Rightarrow> bool" where
  "valid_stack s S \<longleftrightarrow> (\<forall>i\<in>S. i < length (stack_slots s))"
definition valid_heap :: "memory \<Rightarrow> heap_id set \<Rightarrow> bool" where
  "valid_heap s H \<longleftrightarrow> (\<forall>h\<in>H. h < length (heap_cells s))"
definition stack_agrees_on :: "slot_id set \<Rightarrow> memory \<Rightarrow> memory \<Rightarrow> bool" where
  "stack_agrees_on S s t \<longleftrightarrow> (\<forall>i\<in>S. at_nat (stack_slots t) i = at_nat (stack_slots s) i)"
definition heap_agrees_on :: "heap_id set \<Rightarrow> memory \<Rightarrow> memory \<Rightarrow> bool" where
  "heap_agrees_on H s t \<longleftrightarrow> (\<forall>h\<in>H. at_nat (heap_cells t) h = at_nat (heap_cells s) h)"

lemma mem_extends_refl[simp]: "mem_extends s s" by (simp add: mem_extends_def)
lemma mem_extends_trans[trans]: "mem_extends s t \<Longrightarrow> mem_extends t u \<Longrightarrow> mem_extends s u"
  unfolding mem_extends_def by auto

lemma stack_agrees_on_refl[simp]: "stack_agrees_on H s s" by (simp add: stack_agrees_on_def)
lemma stack_agrees_on_trans[trans]: "stack_agrees_on H s t \<Longrightarrow> stack_agrees_on H t u \<Longrightarrow> stack_agrees_on H s u"
  unfolding stack_agrees_on_def by (fastforce simp del: at_nat.simps)
lemma stack_agrees_on_subset: "G \<subseteq> H \<Longrightarrow> stack_agrees_on H s t \<Longrightarrow> stack_agrees_on G s t"
  unfolding stack_agrees_on_def by (fastforce simp del: at_nat.simps)
lemma valid_stack_subset: "G \<subseteq> H \<Longrightarrow> valid_stack s H \<Longrightarrow> valid_stack s G"
  unfolding valid_stack_def by auto
lemma valid_stack_extends: "valid_stack s H \<Longrightarrow> mem_extends s t \<Longrightarrow> valid_stack t H"
  unfolding valid_stack_def mem_extends_def by auto

lemma heap_agrees_on_refl[simp]: "heap_agrees_on H s s" by (simp add: heap_agrees_on_def)
lemma heap_agrees_on_trans[trans]: "heap_agrees_on H s t \<Longrightarrow> heap_agrees_on H t u \<Longrightarrow> heap_agrees_on H s u"
  unfolding heap_agrees_on_def by (fastforce simp del: at_nat.simps)
lemma heap_agrees_on_subset: "G \<subseteq> H \<Longrightarrow> heap_agrees_on H s t \<Longrightarrow> heap_agrees_on G s t"
  unfolding heap_agrees_on_def by (fastforce simp del: at_nat.simps)
lemma valid_heap_subset: "G \<subseteq> H \<Longrightarrow> valid_heap s H \<Longrightarrow> valid_heap s G"
  unfolding valid_heap_def by auto
lemma valid_heap_extends: "valid_heap s H \<Longrightarrow> mem_extends s t \<Longrightarrow> valid_heap t H"
  unfolding valid_heap_def mem_extends_def by auto

lemma alloc_heap_frame:
  assumes "run (alloc_heap v) s = (ResVal h,t)" "valid_heap s H"
  shows "h = length (heap_cells s)" "h \<notin> H" "mem_extends s t"
    "stack_agrees_on UNIV s t" "heap_agrees_on H s t" "heap_cells t ! h = v"
  using assms unfolding alloc_heap_def valid_heap_def mem_extends_def heap_agrees_on_def stack_agrees_on_def
  by (auto simp: nth_append)

lemma alloc_slot_frame:
  assumes "run (alloc_slot v) s = (ResVal p,t)" "valid_stack s S"
  shows "p = Place (StackSlot (length (stack_slots s))) []" "length (stack_slots s) \<notin> S"
    "mem_extends s t" "stack_agrees_on S s t" "heap_agrees_on UNIV s t"
  using assms unfolding alloc_slot_def valid_stack_def mem_extends_def heap_agrees_on_def stack_agrees_on_def
  by (auto simp: nth_append)

definition preserves :: "(memory \<Rightarrow> memory \<Rightarrow> bool) \<Rightarrow> 'a action \<Rightarrow> bool" where
  "preserves M a \<longleftrightarrow> (\<forall>s. M s (snd (run a s)))"

lemma require_state[simp]: "snd (run (require_v opt) s) = s"
  by (cases opt) (simp_all add: pure_v_def emit_def)
lemma peek_place_state[simp]: "snd (run (peek_place p) s) = s"
  by (cases p) simp
lemma read_place_state[simp]: "snd (run (read_place p) s) = s"
proof -
  obtain r where eq: "run (peek_place p) s = (r,s)"
    by (metis peek_place_state prod.collapse)
  show ?thesis by (cases r) (simp_all add: read_place_def bind_v_def eq pure_v_def emit_def)
qed

locale memory_preorder =
  fixes M :: "memory \<Rightarrow> memory \<Rightarrow> bool"
  assumes refl: "\<And>s. M s s" and trans: "\<And>s t u. M s t \<Longrightarrow> M t u \<Longrightarrow> M s u"
begin
lemma primitives:
  "preserves M (emit r)" "preserves M (pure_v v)" "preserves M (require_v opt)"
  "preserves M (peek_place p)" "preserves M (read_place p)"
  unfolding preserves_def by (cases opt; simp add: refl emit_def pure_v_def)+
lemma bind:
  assumes "preserves M a" "\<And>x. preserves M (f x)"
  shows "preserves M (bind_v a f)"
proof (unfold preserves_def, intro allI)
  fix s
  obtain r t where eq: "run a s = (r,t)" by fastforce
  have st: "M s t" using assms(1)[unfolded preserves_def, rule_format, of s] by (simp add: eq)
  have cont: "\<And>x. M s (snd (run (f x) t))"
    by (rule trans[OF st]) (use assms(2) in \<open>simp add: preserves_def\<close>)
  show "M s (snd (run (bind_v a f) s))"
    by (cases r) (simp_all add: bind_v_def eq st cont)
qed
lemma conditional:
  "(b \<Longrightarrow> preserves M a) \<Longrightarrow> (\<not>b \<Longrightarrow> preserves M c) \<Longrightarrow> preserves M (if b then a else c)"
  by simp
lemma list: "(\<And>x. preserves M (f x)) \<Longrightarrow> preserves M (list_v f xs)"
  by (induction xs) (auto intro!: bind primitives)
lemma first: "(\<And>x. preserves M (f x)) \<Longrightarrow> preserves M (first_plan f xs)"
  by (induction xs) (auto intro!: bind primitives split: option.split)
lemma catch_state: "snd (run (catch_return a) s) = snd (run a s)"
  unfolding catch_return_def by (simp split: prod.split outcome.split)
lemma catch: "preserves M a \<Longrightarrow> preserves M (catch_return a)"
  unfolding preserves_def by (simp add: catch_state)
end

lemma write_place_frame:
  "preserves (\<lambda>s t. mem_extends s t \<and> stack_agrees_on S s t \<and> heap_agrees_on H s t)
    (write_place (Place a path) v)"
  if "case a of StackSlot i \<Rightarrow> i \<notin> S | HeapCell h \<Rightarrow> h \<notin> H"
  using that by (cases a)
    (auto simp: preserves_def mem_extends_def stack_agrees_on_def heap_agrees_on_def
      nth_list_update split: option.splits if_splits)

lemma move_place_frame:
  assumes "case a of StackSlot i \<Rightarrow> i \<notin> S | HeapCell h \<Rightarrow> h \<notin> H"
  shows "preserves (\<lambda>s t. mem_extends s t \<and> stack_agrees_on S s t \<and> heap_agrees_on H s t)
    (move_place (Place a path))"
proof -
  interpret P: memory_preorder "\<lambda>s t. mem_extends s t \<and> stack_agrees_on S s t \<and> heap_agrees_on H s t"
    by unfold_locales (auto intro: mem_extends_trans stack_agrees_on_trans heap_agrees_on_trans)
  show ?thesis unfolding move_place_def by (intro P.bind P.primitives write_place_frame[OF assms])
qed

text \<open>Cloning can append allocations and retain shared handles. Every
  old cell keeps its kind and payload. Only a positive Rc count can grow.
  The stronger heap_agrees_on still compares complete cells, including counts.\<close>
definition clone_cell :: "heap_cell \<Rightarrow> heap_cell \<Rightarrow> bool" where
  "clone_cell a b \<longleftrightarrow> a = b \<or>
    (\<exists>n m v. a = RcValue (Suc n) v \<and> b = RcValue (Suc m) v \<and> n \<le> m)"

lemma clone_cell_trans: "clone_cell a b \<Longrightarrow> clone_cell b c \<Longrightarrow> clone_cell a c"
  by (auto simp: clone_cell_def intro: order_trans)

lemma clone_cell_refl[simp]: "clone_cell a a" by (simp add: clone_cell_def)

definition clone_frame where
  "clone_frame s t \<longleftrightarrow> stack_slots t = stack_slots s \<and>
    length (heap_cells s) \<le> length (heap_cells t) \<and>
    (\<forall>h<length (heap_cells s). clone_cell (heap_cells s ! h) (heap_cells t ! h))"

interpretation clone_frame: memory_preorder clone_frame
  apply unfold_locales
   apply (simp add: clone_frame_def)
  unfolding clone_frame_def by (auto; meson clone_cell_trans less_le_trans order_trans)

lemma alloc_heap_clone_frame: "preserves clone_frame (alloc_heap x)"
  by (auto simp: preserves_def clone_frame_def alloc_heap_def nth_append)

lemma retain_rc_frame: "preserves clone_frame (retain_rc h)"
  by (auto simp: preserves_def clone_frame_def retain_rc_def nth_list_update clone_cell_def
    split: if_splits heap_cell.splits nat.splits)

lemma clone_rc_other:
  assumes cell: "at_nat (heap_cells s) h = Some (RcValue (Suc n) v)"
    and run: "run (clone_val (Suc k) (VRc h)) s = (ResVal w,t)"
  shows "heap_agrees_on (- {h}) s t"
  using clone_rc_increments[OF cell run] by (auto simp: heap_agrees_on_def nth_list_update)

lemma clone_val_frame:
  "preserves clone_frame (clone_val k v)"
  apply (induction k arbitrary: v)
   apply (simp only: clone_val.simps clone_frame.primitives)
  apply (simp only: clone_val.simps)
  by (action_structure clone_frame.primitives clone_frame.bind clone_frame.list clone_frame.conditional alloc_heap_clone_frame retain_rc_frame)

lemma clone_frame_agrees:
  "clone_frame s t \<Longrightarrow> valid_heap s H \<Longrightarrow>
   mem_extends s t \<and> stack_agrees_on UNIV s t \<and>
   (\<forall>h\<in>H. root_value t (HeapCell h) = root_value s (HeapCell h) \<and>
     (strong_count t h = 0) = (strong_count s h = 0))"
proof -
  assume frame: "clone_frame s t" and valid: "valid_heap s H"
  have at: "root_value t (HeapCell h) = root_value s (HeapCell h) \<and>
      (strong_count t h = 0) = (strong_count s h = 0)" if h: "h \<in> H" for h
  proof -
    have lt: "h < length (heap_cells s)" "h < length (heap_cells t)"
      using frame valid h by (auto simp: clone_frame_def valid_heap_def)
    have "clone_cell (heap_cells s ! h) (heap_cells t ! h)" using frame lt by (simp add: clone_frame_def)
    then show ?thesis by (auto simp: clone_cell_def strong_count_def lt)
  qed
  show ?thesis by (intro conjI ballI at) (use frame in \<open>auto simp: clone_frame_def mem_extends_def stack_agrees_on_def\<close>)
qed

lemma retire_extends[simp]:
  "mem_extends s (retire_from n t) \<longleftrightarrow> mem_extends s t"
  by (simp add: mem_extends_def retire_shape)

text \<open>Stack growth alone does not preclude reviving an old index.
  Prove both properties using the same induction on the evaluator.\<close>

definition keeps_dead where
  "keeps_dead s t \<longleftrightarrow> (\<forall>i. at_nat (stack_slots s) i = Some StackDead \<longrightarrow>
                                    at_nat (stack_slots t) i = Some StackDead)"

lemma retire_keeps_dead: "keeps_dead s (retire_from n s)"
proof (unfold keeps_dead_def, intro allI impI)
  fix i assume d: "at_nat (stack_slots s) i = Some StackDead"
  show "at_nat (stack_slots (retire_from n s)) i = Some StackDead"
  proof (cases "i < n")
    case True
    then show ?thesis by (simp add: d retire_before del: at_nat.simps)
  next
    case False
    have "i < length (stack_slots s)" using d by (auto split: if_splits)
    with False show ?thesis by (simp add: retire_after del: at_nat.simps)
  qed
qed

definition evaluator_preserves where
  "evaluator_preserves M ev \<longleftrightarrow>
    (\<forall>ge fr e. preserves M (eval_expr_at ev ge fr e)) \<and>
    (\<forall>ge fr e. preserves M (eval_place_at ev ge fr e)) \<and>
    (\<forall>ge fr b. preserves M (eval_block_at ev ge fr b)) \<and>
    (\<forall>ge fr st. preserves M (eval_stmt_at ev ge fr st)) \<and>
    (\<forall>ge p ts vs. preserves M (eval_call_at ev ge p ts vs)) \<and>
    (\<forall>ge fr p t arms. preserves M (eval_arms_at ev ge fr p t arms))"

abbreviation evaluator_extends where
  "evaluator_extends \<equiv> evaluator_preserves mem_extends"

lemmas evaluator_extends_def = evaluator_preserves_def[where M=mem_extends]

lemma extends_expr_at[tv_struct]: "evaluator_preserves M ev \<Longrightarrow> preserves M (eval_expr_at ev ge fr e)"
  by (simp add: evaluator_preserves_def)
lemma extends_place_at[tv_struct]: "evaluator_preserves M ev \<Longrightarrow> preserves M (eval_place_at ev ge fr e)"
  by (simp add: evaluator_preserves_def)
lemma extends_block_at[tv_struct]: "evaluator_preserves M ev \<Longrightarrow> preserves M (eval_block_at ev ge fr b)"
  by (simp add: evaluator_preserves_def)
lemma extends_stmt_at[tv_struct]: "evaluator_preserves M ev \<Longrightarrow> preserves M (eval_stmt_at ev ge fr st)"
  by (simp add: evaluator_preserves_def)
lemma extends_call_at[tv_struct]: "evaluator_preserves M ev \<Longrightarrow> preserves M (eval_call_at ev ge p ts vs)"
  by (simp add: evaluator_preserves_def)
lemma extends_arms_at[tv_struct]: "evaluator_preserves M ev \<Longrightarrow> preserves M (eval_arms_at ev ge fr p t arms)"
  by (simp add: evaluator_preserves_def)

locale evaluator_invariant = memory_preorder M for M +
  assumes alloc_heap_ok: "\<And>x. preserves M (alloc_heap x)"
    and alloc_slot_ok: "\<And>v. preserves M (alloc_slot v)"
    and write_ok: "\<And>p v. preserves M (write_place p v)"
    and clone_ok: "\<And>s t. clone_frame s t \<Longrightarrow> M s t"
    and cleanup_ok: "\<And>n t. M t (cleanup_from n t)"
    and let_ok: "\<And>ext n b t. M t (end_let ext n b t)"
    and drop_ok: "\<And>v t. M t (drop_value v t)"
begin

lemmas [tv_struct] = primitives bind list catch first conditional alloc_heap_ok alloc_slot_ok write_ok

lemma preserve_protect[tv_struct]:
  assumes "preserves M a"
  shows "preserves M (protect_operand v a)"
proof (unfold preserves_def, intro allI)
  fix s
  obtain r t where run: "run a s = (r,t)" by fastforce
  have step: "M s t" using assms[unfolded preserves_def, rule_format, of s] by (simp add: run)
  show "M s (snd (run (protect_operand v a) s))"
    by (cases r) (simp_all add: protect_operand_def run step trans[OF step drop_ok])
qed

lemma preserve_operands[tv_struct]:
  "(\<And>x. preserves M (f x)) \<Longrightarrow> preserves M (operands value f xs)"
  by (induction xs) (auto intro!: bind primitives preserve_protect)

lemma preserve_finish_call[tv_struct]:
  assumes "preserves M a"
  shows "preserves M (finish_call a)"
proof (unfold preserves_def, intro allI)
  fix s
  obtain r t where run: "run a s = (r,t)" by fastforce
  have step: "M s t" using assms[unfolded preserves_def, rule_format, of s] by (simp add: run)
  show "M s (snd (run (finish_call a) s))"
    by (cases r) (simp_all add: finish_call_def run step trans[OF step cleanup_ok])
qed

lemma preserve_scoped:
  assumes "preserves M a" "\<And>n x t. M t (close n x t)"
  shows "preserves M (scoped close a)"
proof (unfold preserves_def, intro allI)
  fix s
  obtain r t where run: "run a s = (r,t)" by fastforce
  have step: "M s t" using assms(1)[unfolded preserves_def, rule_format, of s] by (simp add: run)
  show "M s (snd (run (scoped close a) s))"
    by (cases r) (simp_all add: scoped_def Let_def run step trans[OF step cleanup_ok] trans[OF step assms(2)])
qed

lemma preserve_scope[tv_struct]:
  "preserves M a \<Longrightarrow> preserves M (local_scope a)"
  "preserves M b \<Longrightarrow> preserves M (scoped (\<lambda>n bs. end_let ext n (length bs)) b)"
  by (rule preserve_scoped; simp add: cleanup_ok let_ok)+

lemma preserve_discard[tv_struct]: "preserves M (discard v)"
  by (simp add: preserves_def discard_def drop_ok)

lemma preserve_assignment[tv_struct]: "preserves M (assign_place p v)"
proof -
  have ok: "preserves M (do { old \<leftarrow> peek_place p; discard old; write_place p v })"
    by action_structure
  show ?thesis using ok by (auto simp: preserves_def assign_place_def refl)
qed

lemma preserve_clone[tv_struct]: "preserves M (clone_val k v)"
  using clone_val_frame[of k v] unfolding preserves_def by (blast intro: clone_ok)

lemma preserve_read_or_move[tv_struct]: "preserves M (read_or_move ge t p)"
  unfolding read_or_move_def move_place_def by action_structure
lemma preserve_receiver[tv_struct]: "preserves M (clone_receiver k u t v)"
  by (induction k arbitrary: u v) (simp only: clone_receiver.simps; action_structure)+
lemma preserve_field[tv_struct]: "preserves M (auto_field k p f)"
  by (induction k arbitrary: p) (simp only: auto_field.simps; action_structure)+
lemma preserve_pattern[tv_struct]: "preserves M (match_pattern_with k ge mode pat t p)"
  by (induction k arbitrary: mode pat t p) (simp only: match_pattern_with.simps Let_def; action_structure)+
lemma preserve_guards[tv_struct]: "preserves M (guard_env bs)"
  unfolding guard_env_def by action_structure
lemma preserve_transfer[tv_struct]: "preserves M (transfer ge t p)"
  by (cases t) (simp only: transfer.simps move_place_def; action_structure)+

lemma preserve_commit[tv_struct]: "preserves M (commit_bindings ge plan)"
  unfolding commit_bindings_def by action_structure
lemma preserve_binding[tv_struct]: "preserves M (bind_value k ge pat t p)"
  unfolding bind_value_def by action_structure
lemma preserve_ctor[tv_struct]: "preserves M (make_ctor ge p xs)"
  by (simp only: make_ctor.simps; action_structure)

lemma preserve_capture[tv_struct]: "preserves M (closure_value ge fr mv args rt body)"
  unfolding closure_value_def Let_def case_prod_beta by action_structure

lemma preserve_call_place[tv_struct]: "preserves M (callable_place k p)"
  apply (induction k arbitrary: p)
   apply (simp add: primitives)
  unfolding callable_step by action_structure

lemma preserve_loop[tv_struct]:
  assumes "preserves M body" "preserves M again"
  shows "preserves M (run_loop_body body again)"
proof (unfold preserves_def, intro allI)
  fix s
  obtain r t where eq: "run body s = (r,t)" by fastforce
  have st: "M s t" using assms(1)[unfolded preserves_def, rule_format, of s] by (simp add: eq)
  have step: "M s (snd (run again t))"
    by (rule trans[OF st]) (use assms(2) in \<open>simp add: preserves_def\<close>)
  show "M s (snd (run (run_loop_body body again) s))"
    by (cases r) (auto simp: run_loop_body_def eq st step split: rval.splits)
qed

lemma preserve_conditions[tv_struct]:
  assumes ev: "evaluator_preserves M a"
  shows "preserves M (run_conditions k a ge fr cs)"
proof (induction cs arbitrary: fr)
  case Nil show ?case by (simp add: primitives)
next
  case (Cons x cs)
  show ?case using Cons.IH ev
    by (cases x, simp only: run_conditions.simps, action_structure)
qed

lemma preserve_args[tv_struct]: "preserves M (bind_args k ge ps xs)"
  unfolding bind_args_def case_prod_beta by action_structure

lemma preserve_body[tv_struct]:
  "evaluator_preserves M a \<Longrightarrow> preserves M (run_body k a ge m theta ps block xs)"
  unfolding run_body_def case_prod_beta Let_def by action_structure

lemma preserve_iterate_values[tv_struct]:
  "(\<And>v p. preserves M (f v p)) \<Longrightarrow> preserves M (iterate_values f ps a)"
  by (induction ps arbitrary: a) (auto intro!: bind primitives)

lemma preserve_fold_base[tv_struct]: "preserves M (fold_slice_base data)"
  unfolding fold_slice_base_def by action_structure

lemma preserve_fold_bytes[tv_struct]:
  "(\<And>p f args. preserves M (call p f args)) \<Longrightarrow> preserves M (fold_bytes call vs)"
  unfolding fold_bytes_def case_prod_beta by action_structure

lemma preserve_number_arg[tv_struct]: "preserves M (number_arg ge t v)"
  unfolding number_arg_def by action_structure

lemma preserve_number_operator[tv_struct]:
  "(\<And>x. preserves M (sub x)) \<Longrightarrow> (\<And>x. preserves M (ref x)) \<Longrightarrow>
   preserves M (number_operator ge sub ref e t)"
  unfolding number_operator_def by action_structure

lemma eval_fuel_preserves: "evaluator_preserves M (eval_fuel k)"
proof (induction k)
  case 0
  show ?case by (simp add: evaluator_preserves_def timeout_evaluator_def primitives)
next
  case (Suc k)
  show ?case
    unfolding evaluator_preserves_def eval_fuel.simps(2)
    apply (intro conjI allI)
    unfolding eval_step_def evaluator.select_convs
      eval_expr_step_def eval_place_step_def eval_block_step_def eval_stmt_step_def eval_call_step_def eval_arms_step_def
      eval_path_def checked_index_place_def apply_value_def invoke_method_def
    apply (simp_all only: Let_def case_prod_beta)
    using Suc by action_structure
qed

end

lemma growth_write: "preserves mem_extends (write_place p v)"
proof -
  obtain a path where p: "p = Place a path" by (cases p) simp
  show ?thesis unfolding p by (cases a) (auto simp: preserves_def mem_extends_def split: option.split if_splits)
qed

interpretation growth: evaluator_invariant mem_extends
  apply unfold_locales
        apply simp
       apply (rule mem_extends_trans; assumption)
      apply (simp add: preserves_def alloc_heap_def mem_extends_def)
     apply (simp add: preserves_def alloc_slot_def mem_extends_def)
    apply (rule growth_write)
   apply (auto simp: clone_frame_def mem_extends_def)[1]
  by (simp_all add: mem_extends_def end_let_def Let_def)

lemma write_keeps_dead: "preserves keeps_dead (write_place p v)"
proof -
  obtain a path where p: "p = Place a path" by (cases p) simp
  show ?thesis unfolding p by (cases a)
    (auto simp: preserves_def keeps_dead_def nth_list_update split: option.splits if_splits)
qed

interpretation retirement: evaluator_invariant keeps_dead
  apply unfold_locales
        apply (simp add: keeps_dead_def)
       apply (unfold keeps_dead_def, blast)[1]
      apply (simp add: preserves_def alloc_heap_def keeps_dead_def)
     apply (auto simp: preserves_def alloc_slot_def keeps_dead_def nth_append split: if_splits)[1]
    apply (rule write_keeps_dead)
   apply (simp add: clone_frame_def keeps_dead_def)
    apply (auto simp: cleanup_from_def retire_from_def keeps_dead_def nth_append min_def split: if_splits)[1]
   apply (simp add: keeps_dead_def end_let_def Let_def scope_at del: at_nat.simps)
  by (simp add: keeps_dead_def)

section \<open>Released heap indices also stay dead\<close>

definition keeps_heap_dead where
  "keeps_heap_dead s t \<longleftrightarrow> (\<forall>j. at_nat (heap_cells s) j = Some HeapDead \<longrightarrow>
    at_nat (heap_cells t) j = Some HeapDead)"

lemma write_keeps_heap_dead: "preserves keeps_heap_dead (write_place p v)"
proof -
  obtain a path where p: "p = Place a path" by (cases p) simp
  show ?thesis unfolding p by (cases a)
    (auto simp: preserves_def keeps_heap_dead_def nth_list_update split: option.splits if_splits)
qed

lemma clone_keeps_heap_dead:
  assumes frame: "clone_frame s t"
  shows "keeps_heap_dead s t"
proof (unfold keeps_heap_dead_def, intro allI impI)
  fix h assume dead: "at_nat (heap_cells s) h = Some HeapDead"
  have lt: "h < length (heap_cells s)" "h < length (heap_cells t)"
    using dead frame by (auto simp: clone_frame_def split: if_splits)
  have "clone_cell (heap_cells s ! h) (heap_cells t ! h)" using frame lt by (simp add: clone_frame_def)
  then show "at_nat (heap_cells t) h = Some HeapDead" using dead by (auto simp: lt clone_cell_def)
qed

interpretation heap_retirement: evaluator_invariant keeps_heap_dead
  apply unfold_locales
          apply (simp add: keeps_heap_dead_def)
         apply (unfold keeps_heap_dead_def, blast)[1]
        apply (auto simp: preserves_def alloc_heap_def keeps_heap_dead_def nth_append split: if_splits)[1]
       apply (simp add: preserves_def alloc_slot_def keeps_heap_dead_def)
      apply (rule write_keeps_heap_dead)
     apply (rule clone_keeps_heap_dead, assumption)
    apply (auto simp: cleanup_from_scope keeps_heap_dead_def simp del: at_nat.simps intro: cleanup_heap_dead)[1]
   apply (auto simp: keeps_heap_dead_def end_let_def Let_def simp del: at_nat.simps intro: cleanup_heap_dead)[1]
  by (auto simp: keeps_heap_dead_def drop_value_def simp del: at_nat.simps release.simps intro: release_dead)

theorem eval_call_keeps_heap_dead:
  assumes "at_nat (heap_cells s) h = Some HeapDead" "run (eval_call k ge p vs) s = (r,t)"
  shows "at_nat (heap_cells t) h = Some HeapDead"
proof -
  have "preserves keeps_heap_dead (eval_call k ge p vs)"
    unfolding eval_call_def by (rule extends_call_at[OF heap_retirement.eval_fuel_preserves])
  then have "keeps_heap_dead s t" using assms(2) by (metis preserves_def snd_conv)
  with assms(1) show ?thesis unfolding keeps_heap_dead_def by blast
qed

lemmas eval_fuel_extends = growth.eval_fuel_preserves
lemmas eval_fuel_keeps_dead = retirement.eval_fuel_preserves

theorem eval_call_keeps_dead:
  assumes dead: "at_nat (stack_slots s) i = Some StackDead"
      and call: "run (eval_call k ge p vs) s = (r,t)"
  shows "at_nat (stack_slots t) i = Some StackDead"
proof -
  have "preserves keeps_dead (eval_call k ge p vs)"
    unfolding eval_call_def by (rule extends_call_at[OF eval_fuel_keeps_dead])
  then have "keeps_dead s t" using call by (metis preserves_def snd_conv)
  with dead show ?thesis unfolding keeps_dead_def by blast
qed

lemma eval_expr_extends: "run (eval_expr k ge fr e) s = (r,t') \<Longrightarrow> mem_extends s t'"
  unfolding eval_expr_def by (metis extends_expr_at eval_fuel_extends preserves_def snd_conv)
lemma eval_place_extends: "run (eval_place k ge fr e) s = (r,t') \<Longrightarrow> mem_extends s t'"
  unfolding eval_place_def by (metis extends_place_at eval_fuel_extends preserves_def snd_conv)
lemma eval_block_extends: "run (eval_block k ge fr b) s = (r,t') \<Longrightarrow> mem_extends s t'"
  unfolding eval_block_def by (metis extends_block_at eval_fuel_extends preserves_def snd_conv)
lemma eval_stmt_extends: "run (eval_stmt k ge fr st) s = (r,t') \<Longrightarrow> mem_extends s t'"
  unfolding eval_stmt_def by (metis extends_stmt_at eval_fuel_extends preserves_def snd_conv)
lemma eval_call_extends: "run (eval_call k ge p vs) s = (r,t') \<Longrightarrow> mem_extends s t'"
  unfolding eval_call_def by (metis extends_call_at eval_fuel_extends preserves_def snd_conv)
lemma eval_arms_extends: "run (eval_arms k ge fr p t arms) s = (r,t') \<Longrightarrow> mem_extends s t'"
  unfolding eval_arms_def by (metis extends_arms_at eval_fuel_extends preserves_def snd_conv)

lemma stack_write_heap_frame:
  "run (write_place (Place (StackSlot i) path) v) s = (r,t) \<Longrightarrow> heap_agrees_on UNIV s t"
  using write_place_frame[where a="StackSlot i" and S="{}" and H=UNIV and path=path and v=v]
  unfolding preserves_def by (metis address.simps empty_iff snd_conv)
lemma stack_move_heap_frame:
  "run (move_place (Place (StackSlot i) path)) s = (r,t) \<Longrightarrow> heap_agrees_on UNIV s t"
  using move_place_frame[where a="StackSlot i" and S="{}" and H=UNIV and path=path]
  unfolding preserves_def by (metis address.simps empty_iff snd_conv)
lemma heap_move_frame:
  "h \<notin> H \<Longrightarrow> run (move_place (Place (HeapCell h) path)) s = (r,t) \<Longrightarrow> heap_agrees_on H s t"
  using move_place_frame[where a="HeapCell h" and S="{}" and H=H and path=path]
  unfolding preserves_def by (metis address.simps snd_conv)

end
