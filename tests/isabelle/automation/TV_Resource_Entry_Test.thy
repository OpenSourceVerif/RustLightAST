theory TV_Resource_Entry_Test
imports "RustLight_TV_Automation.TV_Resource_Entry"
begin

text \<open>One formal, arbitrary initial memory, one fresh box. Both the
  old heap and the retirement of the argument slots are observable.\<close>
definition incoming_bit where
  "incoming_bit (x::bool) vs (s::memory) \<longleftrightarrow> vs = [VBool x]"

text \<open>No coverage theorem is registered here. The input excludes the
  empty argument list although the target scope also admits that list.\<close>
lemma no_bit_for_empty:
  "\<not> (\<exists>x. incoming_bit x [] s)"
  by (simp add: incoming_bit_def)

lemma missing_target:
  "\<not> target_covered (\<lambda>_ _. True) (interface (\<lambda>_ _. True) incoming_bit Out E)"
  unfolding target_covered_def fn_pre_def interface_def
  by (simp only: fn_spec.select_convs simp_thms) (meson no_bit_for_empty)

lemma bit_refinement_only:
  assumes prep: "prepare_call g p [] = Some (env,m,[],
    [(PVar Shared (Local n i),TyBool)],Body [] (Some (Expr
       (ELit (LBool True)) (Some TyBool))))"
  shows "fn_refinement g p (\<lambda>_::bool. True)
    (interface (\<lambda>_ _. True) incoming_bit
      (\<lambda>b _ _ v _. v = VBool b) (\<lambda>_ _ _ _ _. True))"
  apply (resource_entry prep)
  apply (resource_bind incoming_bit_def)
  apply (rule tv_block_nil(1))
  by (rule tv_lit, simp_all add: literal_val_def)

context
begin
declare incoming_bit_def[tv_entry_input]

lemma box_refinement_only:
  assumes prep: "prepare_call g p [] = Some (env,m,[],
    [(PVar Shared (Local n i),TyBool)],Body [] (Some (Expr
       (EBoxNew None (Expr (ELit (LBool True)) (Some TyBool))) (Some (TyBox TyBool)))))"
  shows "fn_refinement g p (\<lambda>_. True)
    (interface (\<lambda>_ _. True) incoming_bit
      (\<lambda>b _ s v t. v=VBox (length (heap_cells s)) \<and>
        heap_cells t = heap_cells s @ [BoxValue (VBool b)])
      (\<lambda>_ _ s _ t. stack_slots t = stack_slots s @ [StackDead,StackDead]))"
  apply (resource_start prep)
  apply (rule tv_lit, simp add: literal_val_def)
  by (simp add: cleanup_from_def retire_from_def parameter_memory_def numeral_eq_Suc)
end

context
begin
lemma bit_cover[tv_entry_cover]:
  "scalar_calls (\<lambda>b. [VBool b]) vs s \<Longrightarrow> \<exists>x. incoming_bit x vs s"
  by (auto simp: scalar_calls_def incoming_bit_def)
declare incoming_bit_def[tv_entry_input]

lemma resource_box_test:
  assumes prep: "prepare_call g p [] = Some (env,m,[],
    [(PVar Shared (Local n i),TyBool)],Body [] (Some (Expr
       (EBoxNew None (Expr (ELit (LBool True)) (Some TyBool))) (Some (TyBox TyBool)))))"
  shows "validates_entry g p (scalar_calls (\<lambda>b. [VBool b])) (\<lambda>_. True)
    (interface (scalar_calls (\<lambda>b. [VBool b])) incoming_bit
      (\<lambda>b _ s v t. v=VBox (length (heap_cells s)) \<and>
        heap_cells t = heap_cells s @ [BoxValue (VBool b)])
      (\<lambda>_ _ s _ t. stack_slots t = stack_slots s @ [StackDead,StackDead]))"
  apply (resource_start prep)
  apply (rule tv_lit, simp add: literal_val_def)
  by (simp add: cleanup_from_def retire_from_def parameter_memory_def numeral_eq_Suc)
end

end
