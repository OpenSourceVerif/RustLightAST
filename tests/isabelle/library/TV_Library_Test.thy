theory TV_Library_Test
  imports RustLight_TV_Library.TV_Library RustLight_TV_Rel.TV_Relational
begin

ML_file "audit.ML"

ML \<open>TV_Library_Audit.check @{thms p4_return_iff rel_return_iff return_property_preservation}\<close>

text \<open>Kernel certification alone does not check every constant
  constraint. The same raw equality has different sort requirements on
  HOL booleans and Pure propositions. No coercion is added here.\<close>
ML \<open>
local
  val thy = @{theory}
  val eq = @{const_name HOL.eq}
  val decl = Sign.the_const_constraint thy eq
  fun conforms t = Sign.typ_instance thy (t --> t --> HOLogic.boolT,decl)
  val raw = HOLogic.mk_Trueprop (HOLogic.mk_eq (Logic.true_prop,Logic.true_prop))
  val _ = Thm.cterm_of @{context} raw
  val _ = if conforms HOLogic.boolT andalso not (conforms propT) andalso
      not (Sign.of_sort thy (propT,@{sort type})) then () else error "Sort boundary changed"
in end
\<close>

section \<open>A mixed argument spine, with all type parameters left open\<close>

abbreviation test_ds where
  "test_ds ge p c \<equiv> [(True,p4_bool),(False,p4_ctor ge p c [p4_big True])]"
abbreviation test_ins where
  "test_ins ge p c \<equiv> \<lambda>x. [(True,p4_exact (VBool (fst x))),
    (False,p4_ctor ge p c [p4_exact (VBigInt (int (snd x :: nat)))])]"

lemma mixed_target:
  "target_covered (p4_calls (test_ds ge p c))
    (p4_spec (test_ds ge p c) (test_ins ge p c) result out)"
  by (rule tv_target_ground, rule tv_decode_calls,
    rule tv_decode_args_cons[OF tv_decode_bool],
    rule tv_decode_args_one, rule tv_decode_wrapper[OF tv_decode_big_nat])

lemma mixed_source:
  "source_covered (p4_scope (test_ds ge p c))
    (p4_extended (test_ds ge p c) (test_ins ge p c) result out)"
  by (rule tv_source_extended, rule tv_place_inputs,
    rule tv_pack.cons[OF tv_payload_bool], rule tv_pack.cons[OF tv_payload_wrapper],
    rule tv_payload_big[THEN iffD2], simp, rule tv_pack.empty)

lemma shared_pair:
  "source_covered (p4_calls [(True,p4_tuple [p4_bool,p4_exact VUnit])])
    (p4_spec [(True,p4_tuple [p4_bool,p4_exact VUnit])]
      (\<lambda>b. [(True,p4_tuple [p4_exact (VBool b),p4_exact VUnit])]) result out)"
  by (rule tv_source_ground, rule tv_place_ground,
    rule tv_pack.cons[OF tv_payload_pair[OF tv_payload_bool tv_payload_unit] tv_pack.empty])

lemma target_machine:
  "target_covered (p4_calls [(b,p4_machine U128)])
    (p4_spec [(b,p4_machine U128)] (\<lambda>n. [(b,p4_exact (VInt U128 (int n)))]) result out)"
  by (rule tv_target_ground, rule tv_decode_calls[OF tv_decode_args_one[OF tv_decode_u128]])

text \<open>The same interface has no witness for every natural number.
  In particular, target coverage does not imply source coverage.\<close>
lemma unbounded_machine:
  "\<not> source_covered (p4_calls [(b,p4_machine U128)])
    (p4_spec [(b,p4_machine U128)] (\<lambda>n. [(b,p4_exact (VInt U128 (int n)))]) result out)"
  apply (rule tv_unbounded_input[where encode=int and t=U128 and x="Suc (nat (high_int U128))"
      and ds="[]" and rs="[]" and b=b])
  by (auto simp: p4_spec_def return_spec_def p4_calls_def)

lemma checked_limit:
  "eval_bop OpAdd (VInt U128 (high_int U128)) (VInt U128 1) = ResPanic"
  "eval_bop OpSub (VInt U128 0) (VInt U128 1) = ResPanic"
  by (simp_all add: tv_checked_binops tv_checked_payload bounded_int_def low_int_def signed_ty_def)

lemma empty_model:
  "\<not> p4_rep ge t (\<lambda>(_::'a) s F v. False)"
  by (simp add: p4_rep_def)

lemma two_boxes:
  "\<not> p4_memory_ok [VBox h,VBox h] s"
  using tv_unique_budget[where vs="[VBox h,VBox h]" and s=s and h=h] by auto

lemma repeated_handle:
  "strong_count s h < 2 \<Longrightarrow> \<not> p4_memory_ok [VRc h,VRc h] s"
  using tv_alias_budget[where vs="[VRc h,VRc h]" and s=s and h=h] by auto

lemma structural_no_fuel_limit:
  assumes names: "p4_symbol ge a \<noteq> p4_symbol ge b"
  shows "source_covered (p4_calls [(False,tv_nat_domain ge p a b)])
    (p4_spec [(False,tv_nat_domain ge p a b)] (\<lambda>n. [(False,tv_nat_rep ge p a b n)]) result out)"
  by (rule peano_layout.tv_nat_source[OF _ refl refl refl], unfold peano_layout_def, rule names)

lemma invalid_predecessor:
  "at_nat (heap_cells s) h = Some HeapDead \<Longrightarrow>
    \<not> tv_nat_rep ge p a b (Suc n) s F (VCtor (p4_path ge p) (p4_symbol ge b) [VBox h])"
  by (auto simp: tv_nat_suc tv_one_field p4_box_def simp del: at_nat.simps)

ML \<open>
  TV_Library_Audit.check @{thms mixed_target mixed_source shared_pair target_machine
    unbounded_machine checked_limit empty_model two_boxes repeated_handle
    structural_no_fuel_limit invalid_predecessor}
\<close>

end
