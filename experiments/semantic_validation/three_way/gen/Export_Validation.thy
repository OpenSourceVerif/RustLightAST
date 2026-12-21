theory Export_Validation
  imports RustLight_Export_Setup RustLight_Semantics.RL_Validation
begin

lemma byte_value [code_unfold]: "unat (byte_word b) = frontend_byte_value b"
  proof (cases b)
  case (Byte w)
  have "unat w < 2 ^ LENGTH(8)" by (rule unsigned_less)
  then have "unat w < 256" by simp
  with Byte show ?thesis by (simp add: frontend_byte_value_def char_of_byte_def)
qed
lemmas validate_literal [code] = literal_val_def[unfolded byte_value]
lemmas validate_index [code] = checked_index_place_def[unfolded byte_value]
code_printing
  constant "HOL.equal :: byte \<Rightarrow> _ \<Rightarrow> bool" \<rightharpoonup> (Rust) infix 4 "=="
definition input_byte :: "integer \<Rightarrow> byte" where
  "input_byte i = Byte (word_of_int (int_of_integer i))"
lemma import_code [code]: "import_octets xs = map input_byte xs"
  by (simp add: import_octets_def input_byte_def[abs_def])
code_printing constant input_byte \<rightharpoonup> (Rust) "crate::Rust'_Char::low'_byte"
lemma byte_out [code_unfold]: "Byte (word_of_int x) = input_byte (integer_of_int x)"
  by (simp add: input_byte_def)
lemmas validate_step [code] = eval_expr_step_def[unfolded byte_out]

export_code validate_closed in Rust module_name RustLight
end
