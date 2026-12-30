use isabelle_exported::{
    Bytes,
    Lexer::{lex_text, source_bytes, source_chars},
    Parse_Types::read_lit,
    RL_Ops::Lit,
    RL_Syntax::{LexKind, Lexeme},
    RustLight::Option as HolOption,
    RustLight_Export_Setup::{frontend_byte, frontend_byte_value},
    Rust_Char,
};
use num_bigint::BigInt;
use rustlight_frontend::{parse, print};

#[test]
fn integer_conversion_uses_all_eight_bits() {
    for byte in u8::MIN..=u8::MAX {
        let bit = |n: u32| byte & (1u8 << n) != 0;
        assert_eq!(
            Rust_Char::from_bits(
                bit(0),
                bit(1),
                bit(2),
                bit(3),
                bit(4),
                bit(5),
                bit(6),
                bit(7)
            ),
            byte
        );
        let integer = BigInt::from(byte);
        assert_eq!(Rust_Char::low_byte(integer.clone()), byte);
        assert_eq!(Rust_Char::low_byte(integer.clone() - 256), byte);
        assert_eq!(
            Rust_Char::low_byte((BigInt::from(1u8) << 200) + integer),
            byte
        );
    }
}

#[test]
fn lexer_atoms_share_exact_source_ranges() {
    let source = Bytes::List::from_source(br#"name += "a\n";"#);
    let buffer = source.as_slice().unwrap();
    let HolOption::Some(mut tokens) = lex_text((&source).into()) else {
        panic!("expected four tokens");
    };
    for range in [0..4, 5..7, 8..13, 13..14] {
        let Some(Lexeme::Atom(_, text)) = tokens.pop() else {
            panic!("expected an atom");
        };
        let slice = text.as_slice().expect("expected source-backed text");
        assert_eq!(slice, &buffer[range.clone()]);
        assert_eq!(slice.as_ptr(), buffer[range].as_ptr());
    }
    assert!(tokens.pop().is_none());
}

#[test]
fn all_byte_values_roundtrip_through_text() {
    let source: Vec<u8> = (0..=255).collect();
    let bytes = source.iter().rev().fold(Bytes::List::nil(), |tail, &byte| {
        Bytes::List::cons(frontend_byte(BigInt::from(byte)), tail)
    });
    let text = source_chars((&bytes).into());
    assert_eq!(text.as_slice(), Some(source.as_slice()));
    let back = source_bytes((&text).into());
    assert_eq!(back.as_slice(), Some(source.as_slice()));
    for b in source {
        assert_eq!(
            frontend_byte_value(frontend_byte(BigInt::from(b))),
            BigInt::from(b)
        );
    }
}

#[test]
fn unicode_and_byte_literals_keep_distinct_values() {
    let source = br#"fn scalar() -> char { '\u{4e2d}' }
        fn all_bits() -> u8 { b'\xff' }
        fn bytes() -> &'static [u8] { b"\0\n\\\"\xFF" }"#;
    let (symbols, module) = parse(source).unwrap();
    let printed = print(symbols, module);
    let (symbols, module) = parse(&printed).unwrap();
    assert_eq!(print(symbols, module), printed);
    let token = |text: &'static [u8]| Lexeme::Atom(LexKind::LiteralTok, Bytes::List::literal(text));
    assert!(
        matches!(read_lit(token("'中'".as_bytes())), HolOption::Some(Lit::LChar(n)) if n == BigInt::from(0x4e2du32))
    );
    assert!(
        matches!(read_lit(token(br"b'\xff'")), HolOption::Some(Lit::LByte(b)) if frontend_byte_value(b) == BigInt::from(255))
    );
}

#[test]
fn printer_escapes_text_direction_controls_in_rust_strings() {
    let source = br#"#![allow(dead_code, reason = "Reason \u{2069}")]
        fn message() -> &'static str {
            "before \u{202a}\u{202b}\u{202c}\u{202d}\u{202e}\u{2066}\u{2067}\u{2068}\u{2069} after"
        }"#;
    let (symbols, module) = parse(source).unwrap();
    let printed = print(symbols, module);
    let text = std::str::from_utf8(&printed).unwrap();
    assert!(text.contains(r#""Reason \u{2069}""#));
    assert!(text.contains(
        r#""before \u{202a}\u{202b}\u{202c}\u{202d}\u{202e}\u{2066}\u{2067}\u{2068}\u{2069} after""#
    ));
    let (symbols, module) = parse(&printed).unwrap();
    assert_eq!(print(symbols, module), printed);
}

#[test]
fn rejects_invalid_scalar_but_accepts_bom() {
    assert!(parse(b"fn f() -> char { '\xff' }").is_none());
    assert!(parse(br"fn f() -> char { '\u{d800}' }").is_none());
    assert!(parse(b"\xef\xbb\xbffn f() {}").is_some());
}

#[test]
fn panic_payload_keeps_token_spelling_and_decoded_bytes() {
    use isabelle_exported::{
        Parse_Expr::parse_panic,
        RL_Syntax::{Ekind, MacroStringLiteral},
    };

    let source = br#""a\0b""#;
    let token = Lexeme::Atom(LexKind::LiteralTok, Bytes::List::literal(source));
    let args = Bytes::List::cons(token, Bytes::List::nil());
    let HolOption::Some(Ekind::EPanic(HolOption::Some(message))) = parse_panic((&args).into())
    else {
        panic!("expected a panic expression with a decoded message")
    };
    let MacroStringLiteral::MacroStringLiteral(spelling, mut decoded) = message;
    assert_eq!(spelling.as_slice(), Some(source.as_slice()));
    assert_eq!(
        [decoded.pop(), decoded.pop(), decoded.pop(), decoded.pop()],
        [Some(b'a'), Some(0), Some(b'b'), None]
    );
}
