theory Rust_Bytes
  imports "Rust.Rust_BigInt_WordU128_Setup" "HOL-Library.Case_Converter"
begin

text \<open>Export lists as immutable shared tails. The code preprocessor turns
  list constructor patterns into the proven uncons equation before the Rust
  target sees them. The parser and printer retain ordinary HOL lists.\<close>

definition uncons :: "'a list \<Rightarrow> ('a \<times> 'a list) option" where
  "uncons xs = (case xs of [] \<Rightarrow> None | y#ys \<Rightarrow> Some (y,ys))"
lemma list_cases [code_unfold]:
  "case_list n c = (\<lambda>xs. case uncons xs of None \<Rightarrow> n | Some (y,ys) \<Rightarrow> c y ys)"
  by (rule ext) (auto simp: uncons_def split: list.splits)

setup \<open>
  let
    fun list_equations ctxt eqs =
      let
        val (codes, other) = List.partition snd eqs
        fun constructor_count (name, typ) =
          let val tyco = dest_Type_name (body_type typ) in
            case Ctr_Sugar.ctr_sugar_of ctxt tyco of
              SOME sugar => length (#ctrs sugar)
            | NONE => length (#2 (#1 (Code.get_type (Proof_Context.theory_of ctxt) tyco)))
          end
        val cases = Case_Converter.replace_by_type (fn _ => fn (tyco, _) => tyco = \<^type_name>\<open>list\<close>)
        val prepared = map (fn (th,_) => th RS @{thm meta_eq_to_obj_eq}) codes
      in
        if null codes then NONE else
          Option.map (fn ths => other @ map (fn th => (th RS @{thm eq_reflection}, true)) ths)
            (Case_Converter.to_case ctxt cases constructor_count prepared)
      end
  in Code_Preproc.add_functrans ("list_view", list_equations) end
\<close>

code_printing code_module Bytes \<rightharpoonup> (Rust) \<open>
use std::rc::Rc;

/// Immutable HOL list. Cloning a suffix only shares its head pointer.
pub struct List<T>(Option<Rc<(T, List<T>)>>);

impl<T> Clone for List<T> {
    fn clone(&self) -> Self { List(self.0.clone()) }
}

// A Stage2 entry point can borrow a list that Stage1 takes by value.
impl<T> From<&List<T>> for List<T> {
    fn from(list: &List<T>) -> Self { list.clone() }
}

impl<T> List<T> {
    pub fn nil() -> Self { List(None) }
    pub fn cons(value: T, tail: Self) -> Self { List(Some(Rc::new((value, tail)))) }
}

impl<T: Clone> List<T> {
    pub fn pop(&mut self) -> Option<T> {
        match self.0.take() {
            None => None,
            Some(node) => {
                let (value, mut tail) = Rc::unwrap_or_clone(node);
                self.0 = tail.0.take();
                Some(value)
            }
        }
    }
}

impl<T> Drop for List<T> {
    fn drop(&mut self) {
        loop {
            match self.0.take() {
                Some(node) => match Rc::try_unwrap(node) {
                    Ok((_, mut tail)) => self.0 = tail.0.take(),
                    Err(_) => { break; },
                },
                None => { break; },
            }
        }
    }
}

pub fn uncons<T: Clone>(mut xs: List<T>) -> crate::RustLight::Option<(T, List<T>)> {
    match xs.pop() {
        None => crate::RustLight::Option::None,
        Some(value) => crate::RustLight::Option::Some((value, xs)),
    }
}
\<close> for type_constructor list constant uncons
| constant uncons \<rightharpoonup> (Rust) "!crate::Bytes::uncons'(_')"

code_printing
  type_constructor String.literal \<rightharpoonup> (Rust) "&''static str"
| constant "STR ''''" \<rightharpoonup> (Rust) "\"\""

ML \<open>
  local
    fun render_abort _ print _ vars _ [(message, _), _] =
      Pretty.block [Code_Printer.str "panic!(\"{}\", ",
        print vars Code_Printer.NOBR message, Code_Printer.str ")"];
  in
    val _ = Theory.setup
      (Code_Target.set_printings (Code_Symbol.Constant
        (\<^const_name>\<open>Code.abort\<close>,
          [("Rust", SOME (Code_Printer.complex_const_syntax (2, render_abort)))]))
      #> Code_Rust.map_runtime_type
        {tyco = \<^type_name>\<open>list\<close>, arity = 1, path = "crate::Bytes::List",
         calls = [(\<^const_name>\<open>Nil\<close>, "nil", 0), (\<^const_name>\<open>Cons\<close>, "cons", 2)]}
      #> Literal.add_code "Rust");
  end;
\<close>

end
