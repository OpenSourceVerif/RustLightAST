theory Rust_Bytes
  imports Rust_Char "RustLight_Syntax.Lexer" "HOL-Library.Case_Converter"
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

definition byte_cons :: "char \<Rightarrow> string \<Rightarrow> string" where
  "byte_cons c cs = c # cs"

declare byte_cons_def[symmetric, code_unfold]

definition collect_text :: "('a \<Rightarrow> char) \<Rightarrow> 'a list \<Rightarrow> string" where
  "collect_text f xs = map f xs"

lemma source_chars_buffer [code]:
  "source_chars bytes = collect_text (\<lambda>w. char_of (unat w)) bytes"
  by (simp add: source_chars_def collect_text_def comp_def)

lemma source_bytes_code [code]:
  "source_bytes cs = map (\<lambda>c. word_of_nat (of_char c)) cs"
  by (simp add: source_bytes_def comp_def)

definition text_split :: "nat \<Rightarrow> string \<Rightarrow> string \<times> string" where
  "text_split n cs = (take n cs, drop n cs)"

lemma text_views [code_unfold]:
  "take n cs = fst (text_split n cs)"
  "drop n cs = snd (text_split n cs)"
  "dropWhile p cs = snd (lx_span p cs)"
  by (simp_all add: text_split_def lx_span_def)

definition text_length :: "string \<Rightarrow> nat" where "text_length cs = length cs"
declare text_length_def[symmetric, code_unfold]

definition text_equal :: "string \<Rightarrow> string \<Rightarrow> bool" where "text_equal xs ys = HOL.equal xs ys"
declare text_equal_def[symmetric, code_unfold]

code_printing code_module Bytes \<rightharpoonup> (Rust) \<open>
use std::ops::Range;
use std::rc::Rc;

#[derive(Clone)]
enum Buffer {
    Source(Rc<[u8]>),
    Literal(&'static [u8]),
}

impl Buffer {
    fn bytes(&self) -> &[u8] {
        match self {
            Self::Source(buf) => buf,
            Self::Literal(buf) => buf,
        }
    }
}

// A view carries the backing storage across generated 'static closures.
// The conversion is the identity for the only view constructor, List<u8>.
enum Repr<T> {
    Nil,
    Cons(Rc<(T, List<T>)>),
    View(Buffer, Range<usize>, fn(u8) -> T),
}

pub struct List<T>(Repr<T>);

impl<T> Clone for List<T> {
    fn clone(&self) -> Self {
        Self(match &self.0 {
            Repr::Nil => Repr::Nil,
            Repr::Cons(node) => Repr::Cons(node.clone()),
            Repr::View(buf, range, convert) => Repr::View(buf.clone(), range.clone(), *convert),
        })
    }
}

impl<T> From<&List<T>> for List<T> {
    fn from(list: &List<T>) -> Self { list.clone() }
}

impl<T> List<T> {
    pub fn nil() -> Self { Self(Repr::Nil) }
    pub fn cons(value: T, tail: Self) -> Self { Self(Repr::Cons(Rc::new((value, tail)))) }
}

impl<T: Clone> List<T> {
    pub fn pop(&mut self) -> Option<T> {
        match &mut self.0 {
            Repr::Nil => None,
            Repr::View(buf, range, convert) => range.next().map(|i| convert(buf.bytes()[i])),
            Repr::Cons(_) => {
                let Repr::Cons(node) = std::mem::replace(&mut self.0, Repr::Nil) else { unreachable!() };
                let (value, tail) = Rc::unwrap_or_clone(node);
                *self = tail;
                Some(value)
            }
        }
    }
}

impl<T> Drop for List<T> {
    fn drop(&mut self) {
        while let Repr::Cons(node) = std::mem::replace(&mut self.0, Repr::Nil) {
            match Rc::try_unwrap(node) {
                Ok((_, mut tail)) => self.0 = std::mem::replace(&mut tail.0, Repr::Nil),
                Err(_) => break,
            }
        }
    }
}

impl List<u8> {
    fn view(buffer: Buffer) -> Self {
        let end = buffer.bytes().len();
        Self(Repr::View(buffer, 0..end, std::convert::identity))
    }

    pub fn from_source(source: &[u8]) -> Self { Self::view(Buffer::Source(Rc::from(source))) }

    pub fn literal(bytes: &'static [u8]) -> Self { Self::view(Buffer::Literal(bytes)) }

    pub fn as_slice(&self) -> Option<&[u8]> {
        match &self.0 {
            Repr::View(buf, range, _) => Some(&buf.bytes()[range.clone()]),
            Repr::Nil => Some(&[]),
            Repr::Cons(_) => None,
        }
    }

    fn split_at(&self, offset: usize) -> (Self, Self) {
        let Repr::View(buf, range, convert) = &self.0 else { unreachable!() };
        let mid = range.start + offset;
        (Self(Repr::View(buf.clone(), range.start..mid, *convert)),
         Self(Repr::View(buf.clone(), mid..range.end, *convert)))
    }
}

pub fn collect_text<T: Clone>(convert: Rc<dyn Fn(T) -> u8>, mut input: List<T>) -> List<u8> {
    let mut bytes = Vec::new();
    while let Some(value) = input.pop() { bytes.push(convert(value)); }
    List::view(Buffer::Source(bytes.into()))
}

pub fn text_split(n: num_bigint::BigInt, mut input: List<u8>) -> (List<u8>, List<u8>) {
    let count = usize::try_from(n).unwrap_or(usize::MAX);
    if let Repr::View(_, range, _) = &input.0 {
        return input.split_at(count.min(range.len()));
    }
    let mut prefix = Vec::new();
    for _ in 0..count {
        let Some(b) = input.pop() else { break };
        prefix.push(b);
    }
    (prefix.into_iter().rev().fold(List::nil(), |xs, b| List::cons(b, xs)), input)
}

pub fn text_length(mut text: List<u8>) -> num_bigint::BigInt {
    let mut n = 0usize;
    loop {
        if let Some(bytes) = text.as_slice() { return (n + bytes.len()).into(); }
        text.pop();
        n += 1;
    }
}

pub fn text_equal(mut a: List<u8>, mut b: List<u8>) -> bool {
    loop {
        if let (Some(x), Some(y)) = (a.as_slice(), b.as_slice()) { return x == y; }
        match (a.pop(), b.pop()) {
            (None, None) => return true,
            (Some(x), Some(y)) if x == y => continue,
            _ => return false,
        }
    }
}

pub fn byte_span(predicate: Rc<dyn Fn(u8) -> bool>, mut input: List<u8>) -> (List<u8>, List<u8>) {
    if let Repr::View(buf, range, _) = &input.0 {
        let count = buf.bytes()[range.clone()].iter().take_while(|&&b| predicate(b)).count();
        return input.split_at(count);
    }
    let mut prefix = Vec::new();
    while let Some(head) = input.pop() {
        if !predicate(head) {
            input = List::cons(head, input);
            break;
        }
        prefix.push(head);
    }
    (prefix.into_iter().rev().fold(List::nil(), |xs, b| List::cons(b, xs)), input)
}

// Reuse an input prefix only after checking its bytes. This also supports
// computed spellings and callers supplying an ordinary linked HOL list.
pub fn spelling_view(source: List<u8>, spelling: List<u8>) -> List<u8> {
    if let Repr::View(buf, range, _) = &source.0 {
        let bytes = &buf.bytes()[range.clone()];
        let length = if let Some(s) = spelling.as_slice() {
            if !bytes.starts_with(s) { return spelling; }
            s.len()
        } else {
            let mut chars = spelling.clone();
            let mut n = 0;
            while let Some(b) = chars.pop() {
                if bytes.get(n) != Some(&b) { return spelling; }
                n += 1;
            }
            n
        };
        return source.split_at(length).0;
    }
    spelling
}

pub fn uncons<T: Clone>(mut xs: List<T>) -> crate::RustLight::Option<(T, List<T>)> {
    match xs.pop() {
        None => crate::RustLight::Option::None,
        Some(value) => crate::RustLight::Option::Some((value, xs)),
    }
}
\<close> for type_constructor list constant uncons byte_cons lx_span spelling_view collect_text text_split text_equal text_length
| constant collect_text \<rightharpoonup> (Rust) "crate::Bytes::collect'_text"
| constant text_split \<rightharpoonup> (Rust) "crate::Bytes::text'_split"
| constant text_length \<rightharpoonup> (Rust) "crate::Bytes::text'_length"
| constant text_equal \<rightharpoonup> (Rust) "crate::Bytes::text'_equal"
| constant lx_span \<rightharpoonup> (Rust) "crate::Bytes::byte'_span"
| constant spelling_view \<rightharpoonup> (Rust) "crate::Bytes::spelling'_view"
| constant uncons \<rightharpoonup> (Rust) "!crate::Bytes::uncons'(_')"

code_printing
  type_constructor String.literal \<rightharpoonup> (Rust) "&''static str"
| constant "STR ''''" \<rightharpoonup> (Rust) "\"\""

ML \<open>
  local
    open Basic_Code_Thingol
    fun byte (IConst {sym = Code_Symbol.Constant name, ...}) = Symtab.lookup Rust_Byte_Literal.codes name
      | byte _ = NONE
    fun literal_tail (IConst {sym = Code_Symbol.Constant \<^const_name>\<open>Nil\<close>, ...}) = SOME []
      | literal_tail (IConst {sym = Code_Symbol.Constant \<^const_name>\<open>byte_cons\<close>, ...} `$ c `$ cs) =
          (case byte c of NONE => NONE | SOME n => Option.map (cons n) (literal_tail cs))
      | literal_tail _ = NONE
    val list_path = "crate::Bytes::List"
    fun render_cons _ print _ vars _ [(c, _), (cs, _)] =
      (case (byte c, literal_tail cs) of
        (SOME n, SOME ns) => Code_Printer.str (Code_Rust.runtime_type list_path ^ "::literal(b\"" ^
          implode (map (Rust_Byte_Literal.escape #"\"") (n :: ns)) ^ "\")")
      | _ => Pretty.block [Code_Printer.str (Code_Rust.runtime_type list_path ^ "::cons("), print vars Code_Printer.NOBR c,
          Code_Printer.str ", ", print vars Code_Printer.NOBR cs, Code_Printer.str ")"])
    fun render_abort _ print _ vars _ [(message, _), _] =
      Pretty.block [Code_Printer.str "panic!(\"{}\", ",
        print vars Code_Printer.NOBR message, Code_Printer.str ")"];
  in
    val _ = Theory.setup
      (Code_Target.set_printings (Code_Symbol.Constant
        (\<^const_name>\<open>Code.abort\<close>,
          [("Rust", SOME (Code_Printer.complex_const_syntax (2, render_abort)))]))
      #> Code_Rust.map_runtime_type
        {tyco = \<^type_name>\<open>list\<close>, arity = 1, path = list_path,
         calls = [(\<^const_name>\<open>Nil\<close>, "nil", 0), (\<^const_name>\<open>Cons\<close>, "cons", 2)]}
      #> Rust_Byte_Literal.syntax \<^const_name>\<open>byte_cons\<close>
        (Code_Printer.complex_const_syntax (2, render_cons))
      #> Literal.add_code "Rust");
  end;
\<close>

end
