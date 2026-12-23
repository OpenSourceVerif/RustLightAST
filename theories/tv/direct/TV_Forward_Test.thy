theory TV_Forward_Test
imports TV_Forward_Method TV_Certificate TV_Box_Ownership
begin

text \<open>Run the two methods on an open environment, with only the elaborated
  body available. The same mathematical term is used at the public boundary.\<close>
abbreviation flag_args where "flag_args \<equiv> (\<lambda>(a,b). [VBool a,VBool b])"
abbreviation flag_var where "flag_var name i \<equiv> Expr (EVar (Local name (AstIndex i))) (Some TyBool)"
definition flag_source where "flag_source a b = (if a then \<not>b else b)"
abbreviation flag_body where "flag_body a b \<equiv>
  Body [] (Some (Expr (EIf (flag_var a 0)
      (Body [] (Some (Expr (EUnOp OpNot (flag_var b 1)) (Some TyBool))))
      (Some (Expr (EBlock (Body [] (Some (flag_var b 1)))) (Some TyBool)))) (Some TyBool)))"
context
 fixes ge :: genv and p m :: path_id and a b :: sym_id
 assumes prep: "prepare_call ge p [] = Some (ge,m,[],
    [(PVar Shared (Local a (AstIndex 0)),TyBool),
     (PVar Shared (Local b (AstIndex 1)),TyBool)],flag_body a b)"
begin
lemma target_flag:
 "validates_entry ge p (scalar_calls flag_args) (\<lambda>(a,b). flag_source a b) (scalar_spec flag_args)"
 by (tv_target prep flag_source_def)
lemma pair_flag:
 "validates_entry ge p (scalar_calls flag_args) (\<lambda>(a,b). flag_source a b) (scalar_spec flag_args)"
 by (tv_pair prep flag_source_def)
end

lemma bind_demo:
 assumes a: "rel_hoare P b A (\<lambda>s x v t. v = VBool x \<and> s = t)"
 shows "rel_hoare P (let x = b in \<not>x)
   (\<lambda>k. bind_v (A k) (\<lambda>v. emit (eval_uop OpNot v))) (\<lambda>s x v t. v = VBool x \<and> s = t)"
 apply (rule forward_bind[OF a])
 by (auto simp: forward_at)
ML \<open>
val _ = TV_Certificate.symbolic @{thms target_flag pair_flag bind_demo forward_bind forward_call
  forward_interface forward_consequence forward_rewrite b_clone b_copy b_not b_if b_and b_or
  b_block b_lit scalar_call scalar_entry peano_layout.n_clone peano_layout.n_move
  peano_layout.n_box peano_layout.n_ctor peano_layout.n_boxed_ctor peano_layout.retire_owned
  peano_layout.unary_call peano_layout.unary_entry ctor_exclusive box_exclusive bit_exclusive}
\<close>
end
