theory TV_Arithmetic
  imports TV_Entries
begin

section \<open>Decoding numeric values and wrappers\<close>

lemma tv_one_field [tv_datatype_rules]:
  "p4_ctor ge p c [D] s H v \<longleftrightarrow> (\<exists>w. v = VCtor (p4_path ge p) (p4_symbol ge c) [w] \<and> D s H w)"
  by (auto simp: p4_ctor_def separated_def)

lemma tv_decode_wrapper [tv_arithmetic_rules]:
  "tv_decodes D R \<Longrightarrow> tv_decodes (p4_ctor ge p c [D]) (\<lambda>x. p4_ctor ge p c [R x])"
  unfolding tv_decodes_def tv_one_field by blast

lemma tv_decode_big_nat [tv_arithmetic_rules]:
  "tv_decodes (p4_big True) (\<lambda>x. p4_exact (VBigInt (int x)))"
  unfolding tv_decodes_def p4_big_def p4_atom_def p4_exact_def
  by (auto; metis nat_0_le)

lemma tv_decode_big_int [tv_arithmetic_rules]:
  "tv_decodes (p4_big False) (\<lambda>x. p4_exact (VBigInt x))"
  by (auto simp: tv_decodes_def p4_big_def p4_atom_def p4_exact_def)

lemma tv_decode_big_integer [tv_arithmetic_rules]:
  "tv_decodes (p4_big False) (\<lambda>x. p4_exact (VBigInt (int_of_integer x)))"
  using tv_decode_big_int
  by (rule tv_decode_map[where f=integer_of_int]) simp

lemma tv_decode_signed [tv_arithmetic_rules]:
  "tv_decodes (p4_machine t) (\<lambda>x. p4_exact (VInt t x))"
  by (auto simp: tv_decodes_def p4_machine_def p4_atom_def p4_exact_def)

lemma tv_decode_signed_integer [tv_arithmetic_rules]:
  "tv_decodes (p4_machine t) (\<lambda>x. p4_exact (VInt t (int_of_integer x)))"
  using tv_decode_signed[of t]
  by (rule tv_decode_map[where f=integer_of_int]) simp

lemma tv_decode_natural [tv_arithmetic_rules]:
  "0 \<le> low_int t \<Longrightarrow> tv_decodes (p4_machine t) (\<lambda>x. p4_exact (VInt t (int x)))"
  unfolding tv_decodes_def p4_machine_def p4_atom_def p4_exact_def
  by (auto; metis nat_0_le order_trans)

lemma tv_decode_u128 [tv_arithmetic_rules]:
  "tv_decodes (p4_machine U128) (\<lambda>x. p4_exact (VInt U128 (int x)))"
  by (rule tv_decode_natural) (simp add: low_int_def signed_ty_def)

section \<open>Checked arithmetic preserves the failure alternative\<close>

lemma tv_checked_payload [tv_arithmetic_rules]:
  "checked_int t a = ResVal v \<longleftrightarrow> p4_machine t s {} v \<and> p4_exact (VInt t a) s {} v"
  "checked_int t a = ResPanic \<longleftrightarrow> \<not> bounded_int t a"
  by (auto simp: checked_int_def bounded_int_def p4_machine_def p4_exact_def p4_atom_def)

lemma tv_checked_binops [tv_arithmetic_rules]:
  "eval_bop OpAdd (VInt t a) (VInt t b) = checked_int t (a+b)"
  "eval_bop OpSub (VInt t a) (VInt t b) = checked_int t (a-b)"
  "eval_bop OpMul (VInt t a) (VInt t b) = checked_int t (a*b)"
  by simp_all

lemma tv_checked_natural_minus [tv_arithmetic_rules]:
  assumes "int a \<le> high_int U128" "b \<le> a"
  shows "eval_bop OpSub (VInt U128 (int a)) (VInt U128 (int b)) = ResVal (VInt U128 (int (a-b)))"
  using assms by (simp add: tv_checked_binops checked_int_def low_int_def signed_ty_def)

lemma tv_unsigned_underflow [tv_arithmetic_rules]:
  "a < b \<Longrightarrow> eval_bop OpSub (VInt U128 a) (VInt U128 b) = ResPanic"
  by (simp add: tv_checked_binops checked_int_def low_int_def signed_ty_def)

text \<open>The same Rust argument, possibly passed through a shared
  reference, cannot carry two different machine values. This gives a
  source-coverage obstruction without assuming anything about the body.\<close>
lemma tv_machine_head [tv_coverage_rules]:
  assumes "p4_calls ((b,p4_machine t)#ds) vs s"
          "p4_calls ((b,p4_exact (VInt t i))#rs) vs s"
  shows "bounded_int t i"
  using assms
  by (cases b; fastforce simp: p4_calls_def p4_arg_def p4_machine_def
        p4_atom_def p4_exact_def bounded_int_def)

lemma tv_unbounded_input [tv_coverage_rules]:
  fixes encode :: "'a \<Rightarrow> int"
  assumes large: "high_int t < encode x"
    and domain: "\<And>vs s. C vs s \<Longrightarrow> p4_calls ((b,p4_machine t)#ds) vs s"
    and input: "\<And>vs s. input_rel S x vs s \<Longrightarrow> p4_calls ((b,p4_exact (VInt t (encode x)))#rs) vs s"
    and full: "fn_domain S x"
  shows "\<not> source_covered C S"
proof
  assume "source_covered C S"
  then obtain vs s where c: "C vs s" and i: "input_rel S x vs s"
    using full unfolding source_covered_def by blast
  from tv_machine_head[OF domain[OF c] input[OF i]] large show False by (simp add: bounded_int_def)
qed

lemmas [tv_arithmetic_rules] =
  natural_sub wrapped_natural wrapped_normalization wrapped_magnitudes checked_overflow_exact
  checked_floor_zero checked_floor_exact checked_unsigned_zero checked_natural_sum
  peano_layout.structural_payload_exact peano_layout.structural_payload_total
  peano_layout.structural_payload_clone

end
