theory TV_F1_Test
  imports TV_Fn_Spec
begin

definition f1_source where
  "f1_source = ''fn add_one(x: u32) -> u32 { x + 1 }
fn double_box(x: Box<u32>) -> u32 { let a = *x.clone(); let b = *x; a + b }
fn make_pair_box(x: Box<u32>) -> (Box<u32>, Box<u32>) { (x.clone(), x) }''"

definition f1_program where
  "f1_program = (do {
    c \<leftarrow> parse_crate [([], source_bytes f1_source)];
    let ge = build_genv c;
    r \<leftarrow> resolve_crate ge c;
    t \<leftarrow> elaborate_crate ge r;
    Some (linked_genv t) })"

definition f1_env where "f1_env = the f1_program"
definition f1_path where
  "f1_path n = [the (lookup_symbol (symbols f1_env) (source_bytes n))]"
lemma f1_loaded: "f1_program = Some f1_env" by eval

text \<open>Quote the elaborated declarations and certify the corresponding runtime
  lookup equations together. This keeps the Rust text as the sole fixture.\<close>
local_setup \<open>fn lthy =>
  let
    val names = ["add_one", "double_box", "make_pair_box"]
    val paths = map (fn n => @{term f1_path} $ HOLogic.mk_string n) names
    val lookup = @{term "linked_context f1_env"}
    val decls = HOLogic.dest_list (Code_Evaluation.dynamic_value_strict lthy
      (@{term "map (\<lambda>p. snd (snd (the (linked_context f1_env p))))"} $
        HOLogic.mk_list @{typ path_id} paths))
    fun equation (path, decl) =
      HOLogic.mk_eq (lookup $ path,
        @{term "\<lambda>d. Some (f1_env, [] :: path_id, d :: fn_decl)"} $ decl)
    val goal = HOLogic.mk_Trueprop (foldr1 HOLogic.mk_conj (map equation (paths ~~ decls)))
    val cert = Goal.prove lthy [] [] goal (fn {context, ...} =>
      CONVERSION (Code_Runtime.dynamic_holds_conv context) 1 THEN resolve_tac context [@{thm TrueI}] 1)
    val certs = [cert RS @{thm conjunct1}, cert RS @{thm conjunct2} RS @{thm conjunct1},
                 cert RS @{thm conjunct2} RS @{thm conjunct2}]
    fun note (n, th) = Local_Theory.note ((Binding.name (n ^ "_lookup"), []), [th]) #> snd
  in fold note (names ~~ certs) lthy end
\<close>

lemma parameter_types:
  "decl_type f1_env [] (TyInt U32) = Some (TyInt U32) \<and>
   decl_type f1_env [] (TyContainer [AstIndex 2] CBox (TyInt U32)) = Some (TyBox (TyInt U32))"
  by eval

abbreviation u32_rel where "u32_rel \<equiv> rel_int U32"
abbreviation box_u32 where "box_u32 \<equiv> rel_box u32_rel"
lemma box_u32_iff:
  "box_u32 s H v n \<longleftrightarrow> (\<exists>h. H = {heap_root h} \<and> v = VBox h \<and> at_nat (heap_cells s) h = Some (BoxValue (VInt U32 n)))"
  by (auto simp: box_iff rel_scalar_def observes_heap_root strong_count_def simp del: at_nat.simps)

lemma box_u32_retire:
  "box_u32 (retire_from n t) H v a \<longleftrightarrow> box_u32 t H v a"
  by (simp add: box_u32_iff retire_shape)

lemmas f1_store_simps =
  parameter_frame_def parameter_memory_def empty_frame_def read_or_move_def
  move_place_def read_place_def alloc_slot_def alloc_heap_def bind_v_def pure_v_def emit_def
  nth_append list_update_append end_let_def let_temps_def cleanup_scope_def cleanup_slot_def retire_slot_def
  drop_value_def release_one_def free_cell_def strong_count_def Let_def

lemma add_one_refines:
  assumes bounds: "0 \<le> a" "a < high_int U32"
  shows "fn_refines f1_env (f1_path ''add_one'') (\<lambda>xs s. xs = [VInt U32 a])
    (\<lambda>xs initial v s. rel_int U32 s {} v (a+1))"
  unfolding fn_refines_def
  apply (intro allI impI, hypsubst_thin, rule tv_fn_one[OF add_one_lookup conjunct1[OF parameter_types]])
   apply simp
  unfolding eval_block_def
  apply (rule tv_block_nil, rule tv_binop, simp, simp)
  apply (rule tv_var_copy)
     apply (simp add: f1_store_simps)
    apply simp
   apply (simp add: f1_store_simps)
  apply (rule tv_lit)
   apply (simp add: literal_val_def checked_int_def low_int_def high_int_def signed_ty_def)
  using bounds by (simp add: rel_scalar_def checked_int_def low_int_def signed_ty_def)

lemma double_box_refines:
  assumes bounds: "0 \<le> a" "a+a \<le> high_int U32"
  shows "fn_refines f1_env (f1_path ''double_box'') (\<lambda>xs s. \<exists>v H. xs = [v] \<and> box_u32 s H v a)
    (\<lambda>xs initial v s. u32_rel s {} v (a+a))"
proof (unfold fn_refines_def, intro allI impI)
  fix xs s assume "\<exists>v H. xs = [v] \<and> box_u32 s H v a"
  then obtain h where xs: "xs = [VBox h]" and h: "h < length (heap_cells s)"
    and cell: "heap_cells s ! h = BoxValue (VInt U32 a)" by (auto simp: box_u32_iff split: if_splits)
  show "tv_call_at f1_env (f1_path ''double_box'') xs s (\<lambda>v s. u32_rel s {} v (a+a))"
    unfolding xs
    apply (rule tv_fn_one[OF double_box_lookup conjunct2[OF parameter_types]], simp)
    unfolding eval_block_def
    apply (simp only: enter_block.simps List.map_filter_simps Let_def if_True simp_thms)
    apply (rule tv_block_cons, rule tv_stmt_let_var, simp)
    apply (rule tv_place_deref, rule tv_place_rvalue, simp)
    apply (rule tv_clone_var_exact[unfolded SYM_CLONE_def zero_ast_index_def])
      apply (simp add: f1_store_simps)
     apply (simp add: f1_store_simps)
    apply (rule clone_box_int_exact)
     apply (simp add: h cell f1_store_simps)
    apply (simp add: reaches_constant_iff f1_store_simps h cell less_SucI[OF h])
    apply (rule tv_block_cons, rule tv_stmt_let_var, simp, rule tv_place_deref, rule tv_place_var)
     apply (simp add: f1_store_simps)
    apply (simp add: reaches_constant_iff f1_store_simps h cell less_SucI[OF h])
    apply (rule tv_block_nil, rule tv_binop, simp, simp)
    apply (rule tv_var_copy, simp add: f1_store_simps, simp, simp add: f1_store_simps)
    apply (rule tv_var_copy, simp add: f1_store_simps, simp, simp add: f1_store_simps)
    using bounds by (simp add: rel_scalar_def checked_int_def low_int_def signed_ty_def)
qed

lemma make_pair_box_refines:
  "fn_refines f1_env (f1_path ''make_pair_box'') (\<lambda>xs s. \<exists>v. xs = [v] \<and> box_u32 s H v a)
    (\<lambda>xs initial v s. \<exists>J w x. xs = [x] \<and> v = VTuple [w,x] \<and> box_u32 s J w a \<and> box_u32 s H x a \<and>
       separated J H \<and> fresh_clone initial H J \<and> rel_pair box_u32 box_u32 s (J \<union> H) v (a,a))"
proof (unfold fn_refines_def, intro allI impI)
  fix xs s assume "\<exists>v. xs = [v] \<and> box_u32 s H v a"
  then obtain h where xs: "xs = [VBox h]" and H: "H = {heap_root h}" and cell:
    "at_nat (heap_cells s) h = Some (BoxValue (VInt U32 a))" unfolding box_u32_iff by blast
  let ?u = "parameter_memory f1_env (TyBox (TyInt U32)) (VBox h) s"
  let ?i = "Suc (length (stack_slots s))"
  have arg: "box_u32 ?u H (VBox h) a" using H cell
    by (simp add: box_u32_iff parameter_memory_def del: at_nat.simps)
  have wf: "wf_rel box_u32" by (rule wf_rel_pointer[OF wf_scalars(3)])
  have cl: "clone_rel box_u32 fresh_clone" by (rule clone_box[OF wf_scalars(3) clone_scalars(3)])
  show "tv_call_at f1_env (f1_path ''make_pair_box'') xs s
    (\<lambda>v t. \<exists>J w x. xs = [x] \<and> v = VTuple [w,x] \<and> box_u32 t J w a \<and> box_u32 t H x a \<and>
       separated J H \<and> fresh_clone s H J \<and> rel_pair box_u32 box_u32 t (J \<union> H) v (a,a))"
    unfolding xs
    apply (rule tv_fn_one[OF make_pair_box_lookup conjunct2[OF parameter_types]], simp)
    unfolding eval_block_def
    apply (simp only: enter_block.simps List.map_filter_simps Let_def if_True simp_thms)
    apply (rule tv_block_nil, rule tv_tuple, rule tv_list_cons)
    apply (rule tv_clone_var[unfolded SYM_CLONE_def zero_ast_index_def, OF _ _ wf cl arg])
      apply (simp add: f1_store_simps)
     apply (simp add: f1_store_simps)
    subgoal for w t J
    proof -
      assume w: "box_u32 t J w a" and orig: "box_u32 t H (VBox h) a"
        and frame: "clone_frame ?u t" and fresh: "fresh_clone ?u H J"
      have agree: "stack_agrees_on UNIV ?u t" using frame by (simp add: clone_frame_def stack_agrees_on_def)
      have sep: "separated J H" using fresh wf_valid[OF wf arg] unfolding fresh_clone_def by (rule fresh_separated)
      have new: "fresh_clone s H J" using fresh by (simp add: fresh_clone_def fresh_heap_def parameter_memory_def)
      have slot: "at_nat (stack_slots t) ?i = Some (StackValue (VBox h))"
      proof -
        have "at_nat (stack_slots t) ?i = at_nat (stack_slots ?u) ?i"
          using agree unfolding stack_agrees_on_def by blast
        then show ?thesis by (simp add: parameter_memory_def nth_append)
      qed
      let ?z = "t\<lparr>stack_slots := (stack_slots t)[?i := StackMoved]\<rparr>"
      have move: "execute (move_place (Place (StackSlot ?i) [])) t = (ResVal (VBox h),?z)"
        by (simp add: move_place_def bind_v_def read_place_def slot pure_v_def emit_def del: at_nat.simps)
      have w': "box_u32 ?z J w a" and x': "box_u32 ?z H (VBox h) a"
        using w orig by (simp_all add: box_u32_iff)
      have stk: "stack_slots t = stack_slots s @ [StackMoved,StackValue (VBox h)]"
        using frame by (simp add: clone_frame_def parameter_memory_def)
      have settled: "cleanup_from (length (stack_slots ?u)) ?z = ?z"
        by (rule cleanup_unchanged) (simp add: stk parameter_memory_def)
      have fin: "cleanup_from (length (stack_slots s)) ?z = retire_from (length (stack_slots s)) ?z"
        by (simp add: cleanup_from_def stk list_update_append)
      show ?thesis
        apply (rule tv_list_cons, rule tv_var_move)
           apply (simp add: parameter_frame_def empty_frame_def)
          apply simp
         apply (rule move)
        apply (rule tv_list_nil)
        using sep new w' x' unfolding rel_pair_def by (auto simp: settled fin box_u32_retire)
    qed
    done
qed

lemma literal_one: "literal_val (TyInt U32) (LInt 1 None) = ResVal (VInt U32 1)"
  by (simp add: literal_val_def checked_int_def low_int_def high_int_def signed_ty_def)

lemma checked_u32_safe:
  "safe_outcome (\<lambda>v t. u32_rel t {} v z) (checked_int U32 z) s"
  "checked_int U32 z \<noteq> ResTimeout"
  by (simp_all add: checked_int_def rel_scalar_def)

text \<open>The same arithmetic specification holds up to panic at the overflowing
  endpoint. A single non-timeout observation determines every other
  non-timeout observation by fuel monotonicity.\<close>

lemma add_one_safe:
  "fn_refines_safe f1_env (f1_path ''add_one'') (\<lambda>xs s. xs = [VInt U32 a])
     (\<lambda>xs initial v t. u32_rel t {} v (a+1))"
proof (unfold fn_refines_safe_def, intro allI impI)
  fix xs s k r t assume xs: "xs = [VInt U32 a]"
    and obs: "execute (eval_call k f1_env (f1_path ''add_one'') xs) s = (r,t)"
  let ?u = "parameter_memory f1_env (TyInt U32) (VInt U32 a) s"
  have run: "execute (eval_call (Suc (Suc (Suc (Suc 0)))) f1_env (f1_path ''add_one'') xs) s =
      (checked_int U32 (a+1),if checked_int U32 (a+1) = ResPanic then ?u
       else retire_from (length (stack_slots s)) ?u)"
    unfolding xs
    by (simp add: eval_call_def eval_step_def finish_call_def cleanup_from_def retire_from_def eval_call_step_def prepare_call_def run_body_def bind_args_def add_one_lookup
      Let_def eval_block_step_def scoped_def eval_expr_step_def conjunct1[OF parameter_types] literal_one
      bind_value_def commit_bindings_def catch_return_def f1_store_simps checked_int_def split: if_splits)
  show "safe_outcome (\<lambda>v t. u32_rel t {} v (a+1)) r t"
    by (rule mono_safe_witness[where A="\<lambda>k. eval_call k f1_env (f1_path ''add_one'') xs", OF _ run _ _ obs])
       (auto intro: eval_call_mono simp: checked_u32_safe)
qed

lemma add_one_expression_safe:
  assumes body: "linked_context f1_env (f1_path ''add_one'') =
      Some (ge,m,FnDecl attrs vis sig (Body [] (Some e)))"
  shows "tv_safe ge (parameter_frame m (AstIndex 0) s)
    (\<lambda>t. t = parameter_memory ge (TyInt U32) (VInt U32 a) s) e
    (\<lambda>v t. u32_rel t {} v (a+1))"
proof (unfold tv_safe_def, intro allI impI)
  fix u k r t assume pre: "u = parameter_memory ge (TyInt U32) (VInt U32 a) s"
    and obs: "execute (eval_expr k ge (parameter_frame m (AstIndex 0) s) e) u = (r,t)"
  have run: "execute (eval_expr (Suc (Suc 0)) ge (parameter_frame m (AstIndex 0) s) e) u =
    (checked_int U32 (a+1),u)"
    using body unfolding add_one_lookup
    by (auto simp: pre eval_expr_def eval_step_def eval_expr_step_def Let_def literal_one f1_store_simps)
  show "safe_outcome (\<lambda>v t. u32_rel t {} v (a+1)) r t"
    by (rule mono_safe_witness[where A="\<lambda>k. eval_expr k ge (parameter_frame m (AstIndex 0) s) e", OF _ run _ _ obs])
       (auto intro: eval_expr_mono simp: checked_u32_safe)
qed

section \<open>A public Box interface with independent value and allocation effects\<close>

definition pair_box_calls :: call_scope where
  "pair_box_calls vs s \<longleftrightarrow> (\<exists>h n. vs = [VBox h] \<and> 0 \<le> n \<and> n \<le> high_int U32 \<and>
    at_nat (heap_cells s) h = Some (BoxValue (VInt U32 n)))"

definition pair_box_spec :: "(int,int \<times> int) fn_spec" where
  "pair_box_spec = \<lparr>fn_domain = (\<lambda>n. 0 \<le> n \<and> n \<le> high_int U32),
    input_rel = (\<lambda>n vs s. \<exists>v H. vs = [v] \<and> box_u32 s H v n),
    output_rel = (\<lambda>z vs s v t. \<exists>F. rel_pair box_u32 box_u32 t F v z),
    effects = (\<lambda>n vs s v t. \<exists>H J w x. vs = [x] \<and> v = VTuple [w,x] \<and>
       box_u32 s H x n \<and> box_u32 t H x n \<and> box_u32 t J w n \<and> separated J H \<and>
       fresh_clone s H J)\<rparr>"

lemma pair_box_covered: "target_covered pair_box_calls pair_box_spec"
  by (auto simp: target_covered_def pair_box_calls_def pair_box_spec_def fn_pre_def box_u32_iff
       simp del: at_nat.simps)

lemma pair_box_source_covered: "source_covered pair_box_calls pair_box_spec"
proof (unfold source_covered_def, intro allI impI)
  fix n assume "fn_domain pair_box_spec n"
  then show "\<exists>vs s. pair_box_calls vs s \<and> input_rel pair_box_spec n vs s"
    by (intro exI[of _ "[VBox 0]"] exI[of _ "empty_memory\<lparr>heap_cells := [BoxValue (VInt U32 n)]\<rparr>"])
       (auto simp: pair_box_calls_def pair_box_spec_def box_u32_iff)
qed

theorem make_pair_box_validated:
  "validates_entry f1_env (f1_path ''make_pair_box'') pair_box_calls (\<lambda>x. (x,x)) pair_box_spec"
proof (rule validates_entryI[OF pair_box_covered], rule fn_refinementI)
  fix a vs s assume "fn_domain pair_box_spec a" "input_rel pair_box_spec a vs s"
  then obtain x H where vs: "vs = [x]" and box: "box_u32 s H x a"
    by (auto simp: pair_box_spec_def)
  have call: "tv_call_at f1_env (f1_path ''make_pair_box'') vs s
     (\<lambda>v t. \<exists>J w y. vs = [y] \<and> v = VTuple [w,y] \<and> box_u32 t J w a \<and> box_u32 t H y a \<and>
       separated J H \<and> fresh_clone s H J \<and> rel_pair box_u32 box_u32 t (J \<union> H) v (a,a))"
    using make_pair_box_refines[where H=H and a=a, unfolded fn_refines_def, rule_format, of vs s]
      vs box by blast
  show "tv_call_at f1_env (f1_path ''make_pair_box'') vs s (fn_post pair_box_spec a (a,a) vs s)"
  proof (rule reaches_weaken[OF call])
    fix v t assume "\<exists>J w y. vs = [y] \<and> v = VTuple [w,y] \<and> box_u32 t J w a \<and> box_u32 t H y a \<and>
       separated J H \<and> fresh_clone s H J \<and> rel_pair box_u32 box_u32 t (J \<union> H) v (a,a)"
    then obtain J w where eq: "v = VTuple [w,x]" "box_u32 t J w a" "box_u32 t H x a"
      "separated J H" "fresh_clone s H J" "rel_pair box_u32 box_u32 t (J \<union> H) v (a,a)"
      using vs by auto
    show "fn_post pair_box_spec a (a,a) vs s v t"
      unfolding fn_post_def pair_box_spec_def fn_spec.select_convs
      apply (intro conjI)
       apply (rule exI[of _ "J \<union> H"], rule eq(6))
      apply (rule exI[of _ H], rule exI[of _ J], rule exI[of _ w], rule exI[of _ x])
      by (simp add: eq vs box)
  qed
qed

end
