theory TV_Forward_Test
imports "RustLight_TV_Direct.TV_Forward_Match" "RustLight_TV_Direct.TV_Forward_Method" "RustLight_TV_Direct.TV_Certificate" "RustLight_TV_Direct.TV_Box_Ownership"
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

text \<open>Either a direct place or a temporary can be tested. The unselected
  arms are arbitrary and never reached after the two literal patterns.\<close>
definition pick_bit where
 "pick_bit b = (case b of True \<Rightarrow> True | False \<Rightarrow> False)"
abbreviation pick_args where "pick_args \<equiv> (\<lambda>x. [VBool x])"
abbreviation pick_body where
 "pick_body e rest \<equiv> Body [] (Some (Expr (EMatch e
   (Arm (PLit (LBool True)) None (Expr (ELit (LBool True)) (Some TyBool)) #
    Arm (PLit (LBool False)) None (Expr (ELit (LBool False)) (Some TyBool)) # rest)) (Some TyBool)))"
context
 fixes ge :: genv and p q m :: path_id and i :: sym_id and rest :: "arm list"
 assumes local_bit: "prepare_call ge p [] = Some (ge,m,[],
    [(PVar Shared (Local i (AstIndex 0)),TyBool)],pick_body (flag_var i 0) rest)"
 and clone_bit: "prepare_call ge q [] = Some (ge,m,[],
    [(PVar Shared (Local i (AstIndex 0)),TyBool)],
    pick_body (Expr (EMethod (flag_var i 0) (AstIndex 0) [] [] (Some [AstIndex 0])) (Some TyBool)) rest)"
begin
lemma match_copy:
 "validates_entry ge p (scalar_calls pick_args) pick_bit (case_spec pick_args 0)"
 by (tv_match_target local_bit pick_bit_def)
lemma match_clone:
 "validates_entry ge q (scalar_calls pick_args) pick_bit (case_spec pick_args 1)"
 by (tv_match_pair clone_bit pick_bit_def)
end

lemma bind_demo:
 assumes a: "rel_hoare P b A (\<lambda>s x v t. v = VBool x \<and> s = t)"
 shows "rel_hoare P (let x = b in \<not>x)
   (\<lambda>k. bind_v (A k) (\<lambda>v. emit (eval_uop OpNot v))) (\<lambda>s x v t. v = VBool x \<and> s = t)"
 apply (rule forward_bind[OF a])
 by (auto simp: forward_at)
ML \<open>
val _ = TV_Certificate.symbolic @{thms target_flag pair_flag match_copy match_clone bit_select return_case return_call bind_demo forward_bind forward_call
  forward_interface forward_consequence forward_rewrite b_clone b_copy b_not b_if b_and b_or
  b_block b_lit scalar_call scalar_entry peano_layout.n_clone peano_layout.n_move
  peano_layout.n_box peano_layout.n_ctor peano_layout.n_boxed_ctor peano_layout.retire_owned
  peano_layout.unary_call peano_layout.unary_entry ctor_exclusive box_exclusive bit_exclusive}
\<close>
end
