theory TV_Spec_Test
  imports "RustLight_TV.TV_Call_Rules" "RustLight_TV.TV_Place_Rel"
begin

section \<open>One mathematical successor, two calling conventions\<close>

definition successor :: "int \<Rightarrow> int" where "successor a = a + 1"

abbreviation uint where "uint \<equiv> VInt U32"
abbreviation slot where "slot i \<equiv> Place (StackSlot i) []"

text \<open>The frame condition concerns only pre-existing caller slots. The
  evaluator appends slots for parameters and local bindings.\<close>

definition caller_frame :: "slot_id set \<Rightarrow> memory \<Rightarrow> memory \<Rightarrow> bool" where
  "caller_frame W s t \<longleftrightarrow> mem_extends s t \<and> heap_cells t = heap_cells s \<and>
     stack_agrees_on ({..<length (stack_slots s)} - W) s t"

lemma caller_frame_retire[simp]:
  "caller_frame W s (retire_from (length (stack_slots s)) t) \<longleftrightarrow> caller_frame W s t"
  by (simp add: caller_frame_def stack_agrees_on_def retire_before retire_shape
        Ball_def del: at_nat.simps)

lemma parameter_preserves[simp]:
  "caller_frame {} s (parameter_memory ge ty v s)"
  by (auto simp: caller_frame_def parameter_memory_def stack_agrees_on_def
       mem_extends_def nth_append)

lemma cleanup_scalar_parameters[simp]:
  "owners v = [] \<Longrightarrow> cleanup_from (length (stack_slots s)) (parameter_memory ge ty v s) =
   retire_from (length (stack_slots s)) (parameter_memory ge ty v s)"
  by (simp add: cleanup_from_def parameter_memory_def split: if_splits)

lemma caller_frame_trans:
  "caller_frame {} s t \<Longrightarrow> caller_frame {} t u \<Longrightarrow> caller_frame {} s u"
  unfolding caller_frame_def
  apply (elim conjE, intro conjI)
    apply (erule mem_extends_trans, assumption)
   apply simp
  apply (erule stack_agrees_on_trans)
  apply (rule stack_agrees_on_subset[where H="{..<length (stack_slots t)} - {}"])
   defer
   apply assumption
  by (auto simp: mem_extends_def)

definition value_spec :: "(int \<Rightarrow> bool) \<Rightarrow> (int,int) fn_spec" where
  "value_spec D = \<lparr> fn_domain = D,
    input_rel = (\<lambda>a vs s. vs = [uint a]),
    output_rel = (\<lambda>y vs s v t. v = uint y),
    effects = (\<lambda>a vs s v t. caller_frame {} s t) \<rparr>"

definition stack_spec :: "(int \<Rightarrow> bool) \<Rightarrow> (int,int) fn_spec" where
  "stack_spec D = \<lparr> fn_domain = D,
    input_rel = (\<lambda>a vs s. \<exists>i. vs = [VRef Mut (slot i)] \<and>
       rel_at (rel_scalar uint) s {slot i} (slot i) a),
    output_rel = (\<lambda>y vs s v t. v = VUnit \<and> (\<exists>i. vs = [VRef Mut (slot i)] \<and>
       rel_at (rel_scalar uint) t {slot i} (slot i) y)),
    effects = (\<lambda>a vs s v t. \<exists>i. vs = [VRef Mut (slot i)] \<and> caller_frame {i} s t) \<rparr>"

definition value_calls :: "(int \<Rightarrow> bool) \<Rightarrow> call_scope" where
  "value_calls D vs s \<longleftrightarrow> (\<exists>a. vs = [uint a] \<and> D a)"

definition stack_calls :: "(int \<Rightarrow> bool) \<Rightarrow> call_scope" where
  "stack_calls D vs s \<longleftrightarrow> (\<exists>i a. vs = [VRef Mut (slot i)] \<and> i < length (stack_slots s)
      \<and> stack_slots s ! i = StackValue (uint a) \<and> D a)"

lemma observes_slot:
  "observes s (slot i) = ResVal (uint a) \<longleftrightarrow>
    i < length (stack_slots s) \<and> stack_slots s ! i = StackValue (uint a)"
  by (cases "stack_slots s ! i")
     (auto simp: observes_def read_place_def bind_v_def pure_v_def emit_def split: if_splits)

lemma value_coverage:
  "target_covered (value_calls D) (value_spec D)"
  "source_covered (value_calls D) (value_spec D)"
  by (auto simp: target_covered_def source_covered_def value_calls_def
        value_spec_def fn_pre_def)

lemma stack_coverage:
  "target_covered (stack_calls D) (stack_spec D)"
  "source_covered (stack_calls D) (stack_spec D)"
proof -
  show "target_covered (stack_calls D) (stack_spec D)"
    unfolding target_covered_def stack_calls_def fn_pre_def stack_spec_def
    by (auto simp: observes_slot)
  show "source_covered (stack_calls D) (stack_spec D)"
    unfolding source_covered_def
  proof (intro allI impI)
    fix a assume "fn_domain (stack_spec D) a"
    then show "\<exists>vs s. stack_calls D vs s \<and> input_rel (stack_spec D) a vs s"
      by (intro exI[of _ "[VRef Mut (slot 0)]"]
                exI[of _ "empty_memory\<lparr>stack_slots := [StackValue (uint a)]\<rparr>"])
         (simp add: stack_spec_def stack_calls_def observes_slot)
  qed
qed

abbreviation succ_domain where "succ_domain a \<equiv> 0 \<le> a \<and> a < high_int U32"

section \<open>Shapes of the elaborated declarations\<close>

abbreviation uty where "uty \<equiv> TyInt U32"
abbreviation mty where "mty \<equiv> TyRef None Mut uty"
abbreviation number where "number i \<equiv> Expr (ELit (LInt i None)) (Some uty)"
abbreviation local_u where "local_u x i \<equiv> Expr (EVar (Local x i)) (Some uty)"

definition unary_decl where
  "unary_decl name x i b = FnDecl [] Priv
    (FnSig name [] [(PVar Shared (Local x i), uty)] (Some uty) []) (Body [] (Some b))"

definition inc_decl where
  "inc_decl name x i = unary_decl name x i
    (Expr (EBinOp OpAdd (local_u x i) (number 1)) (Some uty))"

definition bump_decl where
  "bump_decl name x i = FnDecl [] Priv
    (FnSig name [] [(PVar Shared (Local x i), mty)] None [])
    (Body [SExpr (Expr (EAssignOp OpAdd
      (Expr (EUnOp OpDeref (Expr (EVar (Local x i)) (Some mty))) (Some uty))
      (number 1)) (Some TyUnit)) True] None)"

lemmas call_store_simps = parameter_frame_def parameter_memory_def empty_frame_def
  read_place_def bind_v_def pure_v_def emit_def nth_append list_update_append

lemma literal_u32:
  "literal_val uty (LInt 1 None) = ResVal (uint 1)"
  "literal_val uty (LInt 0 None) = ResVal (uint 0)"
  by (simp_all add: literal_val_def checked_int_def low_int_def signed_ty_def high_int_def)

lemma checked_succ:
  "0 \<le> a \<Longrightarrow> a < high_int U32 \<Longrightarrow> eval_bop OpAdd (uint a) (uint 1) = ResVal (uint (successor a))"
  by (simp add: successor_def checked_int_def low_int_def signed_ty_def)

theorem by_value_correct:
  assumes ctx: "linked_context ge p = Some (ge,[],inc_decl name x i)"
    and ty: "decl_type ge [] uty = Some uty"
  shows "validates_entry ge p (value_calls succ_domain) successor (value_spec succ_domain)"
  apply (rule validates_entryI[OF value_coverage(1)], rule fn_refinementI)
  apply (simp add: value_spec_def fn_post_def)
  apply (rule tv_fn_one[OF ctx[unfolded inc_decl_def unary_decl_def] ty], simp)
  unfolding eval_block_def
  apply (rule tv_block_nil, rule tv_binop, simp, simp)
  apply (rule tv_var_copy, simp add: call_store_simps, simp, simp add: call_store_simps)
  apply (rule tv_lit[OF literal_u32(1)])
  by (auto simp: fn_post_def checked_int_def low_int_def signed_ty_def successor_def)

abbreviation bump_memory where
  "bump_memory ge i s \<equiv> parameter_memory ge mty (VRef Mut (slot i)) s"

abbreviation written_memory where
  "written_memory ge i s y \<equiv> (bump_memory ge i s)\<lparr>stack_slots :=
    (stack_slots (bump_memory ge i s))[i := StackValue (uint y)]\<rparr>"

lemma store_parameter_result:
  assumes i: "i < length (stack_slots s)" and cell: "stack_slots s ! i = StackValue (uint a)"
  shows "run (read_place (slot i)) (bump_memory ge i s) = (ResVal (uint a),bump_memory ge i s)"
    "run (write_place (slot i) (uint y)) (bump_memory ge i s) = (ResVal (),written_memory ge i s y)"
    "observes (written_memory ge i s y) (slot i) = ResVal (uint y)"
    "caller_frame {i} s (written_memory ge i s y)"
  using i cell by (auto simp: call_store_simps observes_slot
    caller_frame_def mem_extends_def stack_agrees_on_def nth_list_update)

theorem by_mut_ref_correct:
  assumes ctx: "linked_context ge p = Some (ge,[],bump_decl name x uid)"
    and ty: "decl_type ge [] mty = Some mty"
  shows "validates_entry ge p (stack_calls succ_domain) successor (stack_spec succ_domain)"
proof (rule validates_entryI[OF stack_coverage(1)], rule fn_refinementI)
  fix a vs s
  assume dom: "fn_domain (stack_spec succ_domain) a" and pre: "input_rel (stack_spec succ_domain) a vs s"
  obtain i where vs: "vs = [VRef Mut (slot i)]" and cell:
    "i < length (stack_slots s)" "stack_slots s ! i = StackValue (uint a)"
    using pre by (auto simp: stack_spec_def observes_slot)
  have add_ok: "eval_bop OpAdd (uint a) (uint 1) = ResVal (uint (successor a))"
    using dom by (intro checked_succ) (simp_all add: stack_spec_def)
  let ?m = "parameter_memory ge mty (VRef Mut (slot i)) s"
  let ?t = "?m\<lparr>stack_slots := (stack_slots ?m)[i := StackValue (uint (successor a))]\<rparr>"
  have wr: "run (write_place (slot i) (uint (successor a))) ?m = (ResVal (),?t)"
    by (rule store_parameter_result(2)[OF cell])
  have post: "fn_post (stack_spec succ_domain) a (successor a) vs s VUnit (retire_from (length (stack_slots s)) ?t)"
    using store_parameter_result(3,4)[OF cell, where ge=ge and y="successor a"]
    by (simp add: fn_post_def stack_spec_def vs retire_observation[OF observes_slot[THEN iffD2, OF conjI[OF cell]]])
  show "tv_call_at ge p vs s (fn_post (stack_spec succ_domain) a (successor a) vs s)"
    unfolding vs
    apply (rule tv_fn_one[OF ctx[unfolded bump_decl_def] ty], simp)
    unfolding eval_block_def
    apply (simp add: Let_def)
    apply (rule tv_block_cons, rule tv_stmt_expr, rule tv_assign_op, rule tv_lit[OF literal_u32(1)])
    apply (rule tv_place_deref, rule tv_place_var, simp add: parameter_frame_def empty_frame_def)
    apply (rule exI[of _ "VRef Mut (slot i)"], rule exI[of _ "slot i"], intro conjI)
      apply (simp add: call_store_simps)
     apply simp
    apply (rule exI[of _ "uint a"], rule exI[of _ "uint (successor a)"], rule exI[of _ ?t], intro conjI)
       apply (rule store_parameter_result(1)[OF cell])
      apply (rule add_ok)
     apply (rule wr)
    apply (rule tv_block_nil)
    using post cell by (simp add: vs parameter_memory_def cleanup_from_def list_update_append retire_from_def)
qed

end
