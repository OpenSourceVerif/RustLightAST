// What only the parser and the elaboration have to do with: macros, attributes, names, patterns with
// type arguments, and the messages of panics.

// Macros of the crate. One that is not called says nothing.
macro_rules! wrapper { ($name:ident, $payload:ty) => { pub struct $name(pub $payload); }; }
pub fn case_macro_unused() -> u8 { macro_rules! twice { ($x:expr) => { $x + $x } } 2 }

// Items that are only there for tests
#[test]
fn a_test() { undefined(); }
#[cfg(test)]
mod tests { use super::*; #[test] fn probe() { assert!(case_macro_unused() == 2); } }
#[cfg(test)]
struct OnlyInTests(Missing);
#[cfg(test)]
use nowhere::nothing;
struct Tested;
impl Tested {
    #[cfg(test)]
    fn value(&self) -> Missing { 1 }
    fn number(&self) -> u8 { 2 }
}
pub fn case_test_items() -> u8 {
    #[cfg(test)]
    fn inner() -> u8 { missing() }
    #[cfg(test)]
    struct Local(Missing);
    fn outer() -> u8 { 5 }
    outer() + Tested.number()
}

// Names
use std::fmt::Write as _;
use std::ops::Not as _;
pub fn case_unnamed_import() -> bool { false.not() }
use ::std::convert::identity;
pub fn case_identity_import() -> bool { identity::<bool>(true) && identity(true) }
pub fn case_identity_value() -> u8 { let f: fn(u8) -> u8 = identity; f(3) }
mod own { pub struct Box(pub u8); impl Box { pub fn new(x: u8) -> Box { Box(x + 1) } } pub fn make() -> u8 { Box::new(3).0 } }
pub fn case_own_box() -> u8 { own::make() }

// `Not` as a function
#[derive(Clone, Copy)]
struct Flag(bool);
impl std::ops::Not for Flag { type Output = Flag; fn not(self) -> Flag { Flag(!self.0) } }
pub fn case_not_bool() -> bool { std::ops::Not::not(false) && !<bool as std::ops::Not>::not(true) }
pub fn case_not_integer() -> u8 { std::ops::Not::not(3u8) }
pub fn case_not_own() -> bool { Flag(true).not().0 }

// Patterns with type arguments
enum Choice<A, B> { First(A), Second(B) }
fn swap<A: Clone, B: Clone>(x: Choice<A, B>) -> Choice<B, A> {
    match x { Choice::<_, B>::First(a) => Choice::<B, _>::Second(a), Choice::<A, _>::Second(b) => Choice::<_, A>::First(b) }
}
pub fn case_pattern_witness() -> u8 {
    match swap(Choice::<u8, bool>::First(1)) { Choice::First(_) => 0, Choice::Second(n) => n }
}
fn unwrap_typed(x: Option<u8>) -> u8 { match x { Some::<u8>(y) => y, None::<u8> => 0 } }
pub fn case_pattern_variant_arguments() -> u8 { unwrap_typed(Some(3)) + unwrap_typed(None) }
struct Pair<T> { a: T, b: T }
enum Shape<T> { Dot { x: T }, Empty }
pub fn case_pattern_struct_arguments() -> u8 { let Pair::<u8> { a, b } = Pair { a: 7, b: 8 }; a * b }
pub fn case_pattern_reference() -> u8 {
    let r = &Shape::<u8>::Dot { x: 9 };
    match r { Shape::<u8>::Dot { x } => *x, Shape::<u8>::Empty => 0 }
}
// The arguments say what the literal is.
pub fn case_pattern_decides() -> bool { let Some::<u8>(x) = Some(255) else { return false }; x.checked_add(1).is_none() }
use std::marker::PhantomData;
#[derive(Clone)]
enum Mark<T> { Wrap(PhantomData<T>) }
pub fn case_pattern_phantom() -> bool {
    let Mark::Wrap(PhantomData::<u8>) = Mark::Wrap(PhantomData);
    let (PhantomData, PhantomData) = (PhantomData::<u8>, PhantomData::<u16>);
    let m: Mark<u8> = Mark::Wrap(PhantomData);
    let Mark::Wrap(PhantomData) = m.clone();
    true
}

// Messages
pub fn case_message_braces() -> u8 { panic!("a {{b}} {{}}") }
pub fn case_message_assert() -> u8 { let x = 3; assert!(x == 4, "got {{x}}"); 1 }
pub fn case_message_todo() -> u8 { todo!("later {{x}}") }
pub fn case_message_parentheses() -> u8 { let x = 1; assert!(((x == 2))); 1 }
pub fn case_message_expect() -> u8 { let x: Option<u8> = None; x.expect("a {b} {{c}}") }
pub fn case_message_expect_text() -> u8 { let x: Option<u8> = None; let mut s = String::from("ab"); s.push('c'); x.expect(&s) }
pub fn case_message_number() -> u8 { panic!("{}", 3u8 + 4) }
pub fn case_message_string() -> u8 { let s = String::from("text"); panic!("{}", s) }
pub fn case_message_str() -> u8 { fn show(x: &str) -> u8 { panic!("{}", x) } show("abc") }
pub fn case_message_any() -> u8 { std::panic::panic_any(String::from("owned")) }
pub fn case_message_any_str() -> u8 { std::panic::panic_any("borrowed") }
pub fn case_message_caught() -> u8 { match std::panic::catch_unwind(|| { panic!("{}", 5) }) { Ok(()) => 1, Err(_) => 2 } }
enum Bytes { End, Cons(u8, Box<Bytes>) }
fn abort(mut x: Bytes) -> bool {
    let mut abort_message = std::string::String::new();
    while let Bytes::Cons(b, t) = x { abort_message.push(char::from(b)); x = *t; }
    panic!("{}", abort_message)
}
pub fn case_message_built() -> bool { abort(Bytes::Cons(97, Box::new(Bytes::Cons(98, Box::new(Bytes::End))))) }

// `to_string`
pub fn case_to_string_signed() -> bool { (-128i8).to_string().as_str() == "-128" && (-5i64).to_string().as_str() == "-5" }
pub fn case_to_string_wide() -> bool { i128::MIN.to_string().as_str() == "-170141183460469231731687303715884105728" }
pub fn case_to_string_unsigned() -> bool { 0u8.to_string().as_str() == "0" && u64::MAX.to_string().as_str() == "18446744073709551615" }
pub fn case_to_string_text() -> bool { 'é'.to_string().len() == 2 && true.to_string().as_str() == "true" && "ab".to_string().len() == 2 }
pub fn case_to_string_behind() -> bool { let r = &&5u32; r.to_string().as_str() == "5" && Box::new(12i64).to_string().as_str() == "12" }

pub fn case_checked_abs() -> bool { i8::MIN.checked_abs().is_none() && (-3i32).checked_abs() == Some(3) }
