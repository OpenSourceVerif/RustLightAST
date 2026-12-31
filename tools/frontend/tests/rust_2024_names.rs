use rustlight_frontend::{parse, print};

#[test]
fn reserves_gen_in_rust_2024_and_preserves_its_raw_spelling() {
    assert!(parse(b"fn gen() -> u8 { 1 }").is_none());
    assert!(parse(b"fn value() -> u8 { gen }").is_none());

    let source = b"fn r#gen() -> u8 { 1 }\nfn value() -> u8 { r#gen() }";
    let (symbols, module) = parse(source).unwrap();
    let printed = print(symbols, module);
    let text = std::str::from_utf8(&printed).unwrap();
    assert!(text.contains("fn r#gen()"));
    assert!(text.contains("{ r#gen() }"));

    let (symbols, module) = parse(&printed).unwrap();
    assert_eq!(print(symbols, module), printed);
}
