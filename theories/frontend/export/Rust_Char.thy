theory Rust_Char
  imports "Rust.Rust_BigInt_Setup" "HOL-Library.Code_Abstract_Char"
begin

text \<open>HOL characters range over all 256 byte values. The abstract-character
  equations eliminate constructor patterns before Rust chooses u8 as the carrier.\<close>

declare char.case_eq_if[code_unfold]

code_printing code_module Rust_Char \<rightharpoonup> (Rust) \<open>
use num_bigint::BigInt;

pub fn from_bits(b0: bool, b1: bool, b2: bool, b3: bool,
                 b4: bool, b5: bool, b6: bool, b7: bool) -> u8 {
    (b0 as u8) | ((b1 as u8) << 1) | ((b2 as u8) << 2) | ((b3 as u8) << 3)
      | ((b4 as u8) << 4) | ((b5 as u8) << 5) | ((b6 as u8) << 6) | ((b7 as u8) << 7)
}

pub fn low_byte(value: BigInt) -> u8 {
    // Bitwise AND uses the infinite two's-complement representation.
    u8::try_from(value & BigInt::from(255u8)).expect("low eight bits fit u8")
}
\<close> for constant Code_Abstract_Char.Chr char_of_integer Char
| constant Char \<rightharpoonup> (Rust) "crate::Rust'_Char::from'_bits"
| type_constructor char \<rightharpoonup> (Rust) "u8"
| constant Code_Abstract_Char.Chr \<rightharpoonup> (Rust) "crate::Rust'_Char::low'_byte"
| constant char_of_integer \<rightharpoonup> (Rust) "crate::Rust'_Char::low'_byte"
| constant integer_of_char \<rightharpoonup> (Rust) "num'_bigint::BigInt::from"
| constant "HOL.equal :: char \<Rightarrow> _ \<Rightarrow> bool" \<rightharpoonup> (Rust) infix 4 "=="
| constant "(\<le>) :: char \<Rightarrow> _ \<Rightarrow> bool" \<rightharpoonup> (Rust) infix 4 "<="
| constant "(<) :: char \<Rightarrow> _ \<Rightarrow> bool" \<rightharpoonup> (Rust) infix 4 "<"

ML \<open>
structure Rust_Byte_Literal =
struct
  val prefix = Long_Name.qualifier \<^const_name>\<open>Code_Abstract_Char.Chr\<close> ^ ".Char_"
  val codes = Symtab.make (map (fn n => (prefix ^ String_Syntax.hex n, n)) (0 upto 255))
  fun escape quote n =
    if n = Char.ord quote then "\\" ^ String.str quote
    else if n = 92 then "\\\\" else if n = 10 then "\\n" else if n = 13 then "\\r"
    else if n = 9 then "\\t" else if n = 0 then "\\0"
    else if 32 <= n andalso n < 127 then String.str (Char.chr n)
    else "\\x" ^ String.extract (String_Syntax.hex n, 2, NONE)
  fun syntax name printer = Code_Target.set_printings
    (Code_Symbol.Constant (name, [("Rust", SOME printer)]))
  fun byte (name, n) = syntax name
    (Code_Printer.plain_const_syntax ("b'" ^ escape #"'" n ^ "'"))
  fun digit (i, name) = syntax name (Code_Printer.simple_const_syntax
    (1, fn print => fn _ => fn [(x, _)] => Pretty.block [Pretty.str "((", print Code_Printer.BR x,
      Pretty.str (" & " ^ string_of_int (Integer.pow i 2) ^ "u8) != 0)")]))
  val _ = Theory.setup (fold byte (Symtab.dest codes) #> fold_index digit
    [\<^const_name>\<open>digit0\<close>, \<^const_name>\<open>digit1\<close>, \<^const_name>\<open>digit2\<close>, \<^const_name>\<open>digit3\<close>,
     \<^const_name>\<open>digit4\<close>, \<^const_name>\<open>digit5\<close>, \<^const_name>\<open>digit6\<close>, \<^const_name>\<open>digit7\<close>])
end
\<close>

end
