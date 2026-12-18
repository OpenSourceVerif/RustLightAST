theory TV_Recursive_Test
  imports TV_Spec_Test
begin

section \<open>Recursion with no fixed fuel bound\<close>

definition countdown_decl where
  "countdown_decl name x i = unary_decl name x i
    (Expr (EIf (Expr (EBinOp OpEq (local_u x i) (number 0)) (Some TyBool))
       (Body [] (Some (number 1)))
       (Some (Expr (EBlock (Body [] (Some
         (Expr (ECall (Expr (EVar (Global name [name])) (Some (TyDynFn [uty] uty))) []
            [Expr (EBinOp OpSub (local_u x i) (number 1)) (Some uty)])
          (Some uty))))) (Some uty)))) (Some uty))"

abbreviation u32_domain where "u32_domain a \<equiv> 0 \<le> a \<and> a \<le> high_int U32"

lemma countdown_stack:
  assumes ctx: "linked_context ge [name] = Some (ge,[],countdown_decl name x i)"
    and ty: "decl_type ge [] uty = Some uty"
    and bound: "int n \<le> high_int U32"
  shows "tv_call_at ge [name] [uint (int n)] s (\<lambda>v t. v = uint 1 \<and> (\<exists>m.
    t = s\<lparr>stack_slots := stack_slots s @ replicate m StackDead\<rparr>))"
  using bound
proof (induction n arbitrary: s)
  case 0
  show ?case
    apply (rule tv_fn_one[OF ctx[unfolded countdown_decl_def unary_decl_def] ty], simp)
    unfolding eval_block_def
    apply (rule tv_block_nil, rule tv_if, rule tv_binop, simp, simp)
    apply (rule tv_var_copy, simp add: call_store_simps, simp, simp add: call_store_simps)
    apply (rule tv_lit[OF literal_u32(2)])
    apply (simp add: eval_block_def Let_def)
    apply (rule tv_block_nil, rule tv_lit[OF literal_u32(1)])
    by (simp add: cleanup_from_def parameter_memory_def retire_from_def numeral_eq_Suc, rule exI[of _ "Suc (Suc 0)"], simp)
next
  case (Suc n)
  let ?m = "parameter_memory ge uty (uint (int (Suc n))) s"
  have smaller: "int n \<le> high_int U32" using Suc.prems by linarith
  have rec: "tv_call_at ge [name] [uint (int n)] ?m
     (\<lambda>v t. v = uint 1 \<and> (\<exists>m. t = ?m\<lparr>stack_slots := stack_slots ?m @ replicate m StackDead\<rparr>))"
    by (rule Suc.IH[OF smaller])
  have lookup: "function_context ge [name] \<noteq> None" using ctx by (auto simp: linked_context_def split: if_splits)
  show ?case
    apply (rule tv_fn_one[OF ctx[unfolded countdown_decl_def unary_decl_def] ty], simp)
    unfolding eval_block_def
    apply (rule tv_block_nil, rule tv_if, rule tv_binop, simp, simp)
    apply (rule tv_var_copy, simp add: call_store_simps, simp, simp add: call_store_simps)
    apply (rule tv_lit[OF literal_u32(2)])
    apply (simp add: Let_def)
    apply (rule tv_block)
    unfolding eval_block_def
    apply (simp add: Let_def)
    apply (rule tv_block_nil, rule tv_direct_call[OF lookup])
    apply (rule tv_list_cons, rule tv_binop, simp, simp)
    apply (rule tv_var_copy, simp add: call_store_simps, simp, simp add: call_store_simps)
    apply (rule tv_lit[OF literal_u32(1)])
    apply (simp add: smaller checked_int_def low_int_def signed_ty_def)
    apply (rule reaches_weaken[OF rec[simplified]], elim conjE exE)
    subgoal for v t m
      by (simp add: parameter_memory_def cleanup_from_def retire_from_def numeral_eq_Suc
          del: fold_replicate, rule exI[of _ "Suc (Suc m)"], simp)
    done
qed

lemma countdown_call:
  assumes ctx: "linked_context ge [name] = Some (ge,[],countdown_decl name x i)"
    and ty: "decl_type ge [] uty = Some uty"
    and bound: "int n \<le> high_int U32"
  shows "tv_call_at ge [name] [uint (int n)] s (\<lambda>v t. v = uint 1 \<and> caller_frame {} s t)"
  apply (rule reaches_weaken[OF countdown_stack[OF ctx ty bound]])
  by (auto simp: caller_frame_def mem_extends_def stack_agrees_on_def nth_append)

theorem countdown_correct:
  assumes ctx: "linked_context ge [name] = Some (ge,[],countdown_decl name x i)"
    and ty: "decl_type ge [] uty = Some uty"
  shows "validates_entry ge [name] (value_calls u32_domain) (\<lambda>_. 1) (value_spec u32_domain)"
proof (rule validates_entryI[OF value_coverage(1)], rule fn_refinementI)
  fix a vs s
  assume d: "fn_domain (value_spec u32_domain) a" and vs: "input_rel (value_spec u32_domain) a vs s"
  have bounds: "0 \<le> a" "int (nat a) \<le> high_int U32" using d by (simp_all add: value_spec_def)
  with countdown_call[OF ctx ty bounds(2), of s] vs
  show "tv_call_at ge [name] vs s (fn_post (value_spec u32_domain) a 1 vs s)"
    by (simp add: fn_post_def[abs_def] value_spec_def)
qed

text \<open>Changing just the numeric domain to include MAX admits a concrete
  panic. One completed panic contradicts total correctness at any fuel.\<close>

lemma overflow_witness:
  assumes ctx: "linked_context ge p = Some (ge,[],inc_decl name x i)"
    and ty: "decl_type ge [] uty = Some uty"
  shows "fst (execute (eval_call (Suc (Suc (Suc (Suc 0)))) ge p
    [uint (high_int U32)]) s) = ResPanic"
  by (simp add: eval_call_def eval_step_def finish_call_def cleanup_from_def eval_call_step_def prepare_call_def run_body_def bind_args_def ctx inc_decl_def
       unary_decl_def ty Let_def eval_block_step_def scoped_def eval_expr_step_def literal_u32
       bind_value_def commit_bindings_def catch_return_def read_or_move_def
       alloc_slot_def call_store_simps checked_int_def)

lemma rejects_overflow:
  assumes ctx: "linked_context ge p = Some (ge,[],inc_decl name x i)"
    and ty: "decl_type ge [] uty = Some uty"
  shows "\<not> validates_entry ge p (value_calls u32_domain) successor (value_spec u32_domain)"
proof
  assume ok: "validates_entry ge p (value_calls u32_domain) successor (value_spec u32_domain)"
  let ?a = "high_int U32"
  let ?k = "Suc (Suc (Suc (Suc 0)))"
  have ref: "fn_refinement ge p successor (value_spec u32_domain)"
    using ok unfolding validates_entry_def by blast
  have pre: "fn_pre (value_spec u32_domain) ?a [uint ?a] empty_memory"
    by (simp add: fn_pre_def value_spec_def high_int_def low_int_def signed_ty_def)
  obtain t where panic: "execute (eval_call ?k ge p [uint ?a]) empty_memory = (ResPanic,t)"
    using overflow_witness[OF ctx ty, of empty_memory] by (cases "execute (eval_call ?k ge p [uint ?a]) empty_memory") auto
  from fn_refinement_observation[OF ref pre panic] show False by simp
qed

lemma rejects_wrong_calling_convention:
  "\<not> target_covered (stack_calls succ_domain) (value_spec succ_domain)"
proof -
  let ?s = "empty_memory\<lparr>stack_slots := [StackValue (uint 0)]\<rparr>"
  have "stack_calls succ_domain [VRef Mut (slot 0)] ?s"
    by (simp add: stack_calls_def high_int_def low_int_def signed_ty_def)
  then show ?thesis unfolding target_covered_def
    by (auto simp: fn_pre_def value_spec_def)
qed

end
