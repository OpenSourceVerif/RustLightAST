theory RustLight_Export_Setup
  imports "RustLight_Syntax.Parser" "RustLight_Syntax.Printer" Rust_Bytes
begin

lemma byte_char_roundtrip [simp]: "char_of_byte (byte_of_char c) = c"
  by (simp add: byte_of_char_def char_of_byte_def unat_of_nat)

lemma char_byte_roundtrip [simp]: "byte_of_char (char_of_byte b) = b"
proof (cases b)
  case (Byte w)
  have "unat w < 2 ^ LENGTH(8)" by (rule unsigned_less)
  then have "unat w < 256" by simp
  with Byte show ?thesis by (simp add: byte_of_char_def char_of_byte_def)
qed

definition frontend_byte :: "nat \<Rightarrow> byte" where
  "frontend_byte n = byte_of_char (char_of n)"

definition frontend_byte_value :: "byte \<Rightarrow> nat" where
  "frontend_byte_value b = of_char (char_of_byte b)"

text \<open>Both character and byte lists have the same native element type.
  The lexer also accepts linked lists and obtains a contiguous view at entry.\<close>

definition native_bytes :: "string \<Rightarrow> byte list" where "native_bytes = map byte_of_char"
definition native_text :: "byte list \<Rightarrow> string" where "native_text = map char_of_byte"

lemma source_bytes_native [code]: "source_bytes cs = native_bytes cs"
  by (simp add: native_bytes_def source_bytes_def)
lemma source_chars_native [code]: "source_chars bs = native_text bs"
  by (simp add: native_text_def source_chars_def)

code_identifier
  type_constructor option \<rightharpoonup> (Rust) RustLight.Option
| constant None \<rightharpoonup> (Rust) RustLight.None
| constant Some \<rightharpoonup> (Rust) RustLight.Some

code_printing
  type_constructor byte \<rightharpoonup> (Rust) "u8"
| type_constructor ast_index \<rightharpoonup> (Rust) "u64"
| constant byte_of_char \<rightharpoonup> (Rust) "(_)"
| constant char_of_byte \<rightharpoonup> (Rust) "(_)"
| constant native_bytes \<rightharpoonup> (Rust) "(_)"
| constant native_text \<rightharpoonup> (Rust) "crate::Bytes::contiguous"
| constant same_bytes \<rightharpoonup> (Rust) "crate::Bytes::text'_equal"
| constant "HOL.equal :: ast_index \<Rightarrow> _ \<Rightarrow> bool" \<rightharpoonup> (Rust) infix 4 "=="
| constant "0 :: ast_index" \<rightharpoonup> (Rust) "0u64"
| constant "1 :: ast_index" \<rightharpoonup> (Rust) "1u64"
| constant "(+) :: ast_index \<Rightarrow> _ \<Rightarrow> ast_index" \<rightharpoonup> (Rust) "u64::wrapping'_add"
| constant index_value \<rightharpoonup> (Rust) "num'_bigint::BigInt::from"

code_printing code_module RustLight_Index \<rightharpoonup> (Rust) \<open>
use crate::Bytes::List;
use crate::RustLight::Option as HolOption;
use num_bigint::BigInt;

fn option<T>(value: Option<T>) -> HolOption<T> {
    match value { Some(x) => HolOption::Some(x), None => HolOption::None }
}

pub fn checked(n: BigInt) -> HolOption<u64> { option(u64::try_from(n).ok()) }
pub fn next(i: u64) -> HolOption<u64> { option(i.checked_add(1)) }

pub fn at<T: Clone>(mut xs: List<T>, mut i: u64) -> HolOption<T> {
    while let Some(x) = xs.pop() {
        if i == 0 { return HolOption::Some(x); }
        i -= 1;
    }
    HolOption::None
}
\<close> for constant checked_index index_next at_index
| constant checked_index \<rightharpoonup> (Rust) "crate::RustLight'_Index::checked"
| constant index_next \<rightharpoonup> (Rust) "crate::RustLight'_Index::next"
| constant at_index \<rightharpoonup> (Rust) "crate::RustLight'_Index::at"

end
