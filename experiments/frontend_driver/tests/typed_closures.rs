use rustlight_frontend::{parse, print};

#[test]
fn a_closure_with_a_written_return_type_requires_a_block() {
    assert!(parse(b"fn main() { let f = || -> u8 1u8; }").is_none());
    assert!(parse(b"fn main() { let f = || -> u8 (<u8 as Default>::default()); }").is_none());
}

#[test]
fn a_method_after_a_typed_closure_applies_to_the_closure() {
    let source = b"fn main() { let f = || -> u8 { 1u8 }.clone(); }";
    let (symbols, module) = parse(source).unwrap();
    let printed = print(symbols, module);
    let text = std::str::from_utf8(&printed).unwrap();
    assert!(text.contains("(|| -> u8 { 1u8 }).clone()"), "{text}");

    let (symbols, module) = parse(&printed).unwrap();
    assert_eq!(print(symbols, module), printed);
}
