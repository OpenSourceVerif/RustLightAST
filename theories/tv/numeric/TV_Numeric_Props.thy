theory TV_Numeric_Props
  imports TV_Numeric
begin

lemma number_checked:
  "number_result Checked k x =
   (if bounded_int (if k = NaturalK then U128 else I128) x then ResVal (Number k x) else ResPanic)"
  by (simp add: number_result_def Let_def bounded_int_def checked_int_def)

lemma checked_add_event:
  assumes "numeric_input Checked k a" "numeric_input Checked k b"
    "k \<noteq> IntK" "t = (if k = NaturalK then U128 else I128)"
  shows "binary_number Checked k OpAdd a b =
    project_machine k t (eval_bop OpAdd (VInt t a) (VInt t b))"
  using assms by (simp add: binary_number_def number_result_def Let_def)

lemma checked_mul_event:
  assumes "numeric_input Checked k a" "numeric_input Checked k b"
    "k \<noteq> IntK" "t = (if k = NaturalK then U128 else I128)"
  shows "binary_number Checked k OpMul a b =
    project_machine k t (eval_bop OpMul (VInt t a) (VInt t b))"
  using assms by (simp add: binary_number_def number_result_def Let_def)

lemma checked_sub_event:
  assumes "numeric_input Checked IntegerK a" "numeric_input Checked IntegerK b"
  shows "binary_number Checked IntegerK OpSub a b =
    project_machine IntegerK I128 (eval_bop OpSub (VInt I128 a) (VInt I128 b))"
  using assms by (simp add: binary_number_def number_result_def Let_def)

lemma checked_neg_event:
  assumes "numeric_input Checked IntegerK a"
  shows "unary_number Checked IntegerK NegateN a =
    project_machine IntegerK I128 (eval_uop OpNeg (VInt I128 a))"
  using assms by (simp add: unary_number_def number_result_def Let_def signed_ty_def)

lemma natural_sub:
  assumes "numeric_input p NaturalK x" "numeric_input p NaturalK y"
  shows "binary_number p NaturalK OpSub x y = ResVal (Number NaturalK (max 0 (x - y)))"
  using assms
  by (cases p; simp add: binary_number_def number_result_def Let_def bounded_int_def
     checked_int_def low_int_def signed_ty_def max_def; auto)

lemma wrapped_natural:
  assumes "0 \<le> a" "0 \<le> b"
  shows "binary_number Wrapped NaturalK OpAdd a b = ResVal (Number NaturalK (a+b))"
    "binary_number Wrapped NaturalK OpMul a b = ResVal (Number NaturalK (a*b))"
  using assms by (simp_all add: binary_number_def number_result_def Let_def)

lemma checked_overflow_exact:
  "number_result Checked k x = ResPanic \<longleftrightarrow>
    \<not> bounded_int (if k = NaturalK then U128 else I128) x"
  by (simp add: number_checked)

lemma checked_floor_zero:
  "bounded_int I128 a \<Longrightarrow> checked_floor a 0 = ResVal (Numbers IntegerK 0 a)"
  by (simp add: checked_floor_def bounded_int_def high_int_def low_int_def signed_ty_def)

lemma floor_adjust_pos:
  fixes a b :: int
  assumes "0 \<le> a" "0 < b"
  shows "floor_adjust (trunc_quot a b) (a - trunc_quot a b * b) b = (a div b,a mod b)"
    "floor_adjust (trunc_quot (-a) b) (-a - trunc_quot (-a) b * b) b = ((-a) div b,(-a) mod b)"
    "floor_adjust (trunc_quot a (-b)) (a - trunc_quot a (-b) * (-b)) (-b) = (a div (-b),a mod (-b))"
    "floor_adjust (trunc_quot (-a) (-b)) (-a - trunc_quot (-a) (-b) * (-b)) (-b) =
        ((-a) div (-b),(-a) mod (-b))"
proof -
  have pos: "0 \<le> a mod b" using assms by simp
  have q: "trunc_quot a b = a div b" "trunc_quot (-a) b = -(a div b)"
          "trunc_quot a (-b) = -(a div b)" "trunc_quot (-a) (-b) = a div b"
    using assms by (cases "a = 0"; simp add: trunc_quot_def sgn_if)+
  have r: "a - a div b * b = a mod b" by (simp add: minus_div_mult_eq_mod)
  have s: "-a - -(a div b) * b = -(a mod b)" using r by linarith
  show "floor_adjust (trunc_quot a b) (a - trunc_quot a b * b) b = (a div b,a mod b)"
    using assms by (simp add: q r floor_adjust_def; insert pos; linarith)
  show "floor_adjust (trunc_quot (-a) b) (-a - trunc_quot (-a) b * b) b = ((-a) div b,(-a) mod b)"
    unfolding q s using pos assms
    by (auto simp: floor_adjust_def zdiv_zminus1_eq_if zmod_zminus1_eq_if; insert pos; linarith)
  show "floor_adjust (trunc_quot a (-b)) (a - trunc_quot a (-b) * (-b)) (-b) = (a div (-b),a mod (-b))"
    using pos assms by (auto simp: q r floor_adjust_def zdiv_zminus2_eq_if zmod_zminus2_eq_if; insert pos; linarith)
  show "floor_adjust (trunc_quot (-a) (-b)) (-a - trunc_quot (-a) (-b) * (-b)) (-b) =
        ((-a) div (-b),(-a) mod (-b))"
    unfolding q mult_minus_right
    using pos assms r by (auto simp: floor_adjust_def; insert pos r; linarith)
qed

lemma floor_adjust_exact:
  fixes a b :: int
  assumes "b \<noteq> 0"
  shows "floor_adjust (trunc_quot a b) (a - trunc_quot a b * b) b = (a div b,a mod b)"
proof -
  note both = floor_adjust_pos[of "abs a" "abs b"]
  show ?thesis using both assms by (cases "0 \<le> a"; cases "0 < b"; simp_all)
qed

lemma checked_floor_exact:
  assumes "bounded_int I128 a" "bounded_int I128 b" "b \<noteq> 0"
  shows "checked_floor a b =
    (if bounded_int I128 (trunc_quot a b) \<and> bounded_int I128 (a div b) \<and> bounded_int I128 (a mod b)
     then ResVal (Numbers IntegerK (a div b) (a mod b)) else ResPanic)"
  using assms by (simp add: checked_floor_def Let_def floor_adjust_exact pair_result_def)

lemma wrapped_normalization:
  "unary_number Wrapped IntegerK ToNat x = ResVal (Number NaturalK (max x 0))"
  "numeric_input Wrapped NaturalK (max x 0)"
  by (simp_all add: unary_number_def number_result_def Let_def)

lemma wrapped_magnitudes:
  "divmod_magnitudes Wrapped a b =
    ResVal (Numbers IntegerK (abs a div abs b) (abs a mod abs b))"
  by (simp add: divmod_magnitudes_def pair_result_def)

lemma checked_unsigned_zero:
  "bounded_int U128 a \<Longrightarrow> checked_unsigned a 0 = ResVal (Numbers NaturalK 0 a)"
  by (simp add: checked_unsigned_def bounded_int_def high_int_def low_int_def signed_ty_def)

lemma checked_natural_sum:
  assumes "numeric_input Checked NaturalK x" "numeric_input Checked NaturalK y"
  shows "binary_number Checked NaturalK OpAdd x y = ResPanic \<longleftrightarrow> high_int U128 < x + y"
  using assms by (auto simp: binary_number_def number_checked Let_def bounded_int_def
      low_int_def signed_ty_def)

lemma checked_natural_conversion:
  assumes "numeric_input Checked NaturalK n"
  shows "unary_number Checked NaturalK ToInteger n = ResPanic \<longleftrightarrow> high_int I128 < n"
  using assms by (auto simp: unary_number_def number_checked Let_def bounded_int_def
      low_int_def signed_ty_def)

lemma input_range_distinction:
  "numeric_input Wrapped NaturalK x \<longleftrightarrow> 0 \<le> x"
  "numeric_input Structural NaturalK x \<longleftrightarrow> 0 \<le> x"
  "numeric_input Checked NaturalK x \<longleftrightarrow> 0 \<le> x \<and> x < 2^128"
  "numeric_input Checked IntegerK x \<longleftrightarrow> -(2^127) \<le> x \<and> x < 2^127"
  by (auto simp: bounded_int_def low_int_def high_int_def signed_ty_def)


context peano_layout
begin

definition structural_payload where
  "structural_payload s F v x \<longleftrightarrow> (0 \<le> x \<and> rep s F v (nat x))"

lemma structural_payload_exact:
  "structural_payload s F v x \<Longrightarrow> structural_payload s G v y \<Longrightarrow> x = y \<and> F = G"
  unfolding structural_payload_def using rep_exact by (metis int_nat_eq)

lemma structural_payload_total:
  "numeric_input Structural NaturalK x \<Longrightarrow> \<exists>s F v. structural_payload s F v x"
  by (simp add: structural_payload_def all_inputs)

lemma structural_payload_clone:
  "structural_payload s F v x \<Longrightarrow> \<exists>w t G cells. exec (\<lambda>k. clone_val k v) s w t \<and>
    structural_payload t G w x \<and> G \<subseteq> fresh_heap s \<and> stack_slots t = stack_slots s \<and>
    heap_cells t = heap_cells s @ cells \<and> length cells = nat x"
  unfolding structural_payload_def using clone_exact by blast

end
end
