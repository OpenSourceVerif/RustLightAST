use isabelle_exported::{Bytes, Rust_Char, RustLight as code};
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
    let code::Option::Some(mut tokens) = code::lex_text((&source).into()) else {
        panic!("expected four tokens");
    };
    for range in [0..4, 5..7, 8..13, 13..14] {
        let Some(code::Lexeme::Atom(_, text)) = tokens.pop() else {
            panic!("expected an atom");
        };
        let slice = text.as_slice().expect("expected source-backed text");
        assert_eq!(slice, &buffer[range.clone()]);
        assert_eq!(slice.as_ptr(), buffer[range].as_ptr());
    }
    assert!(tokens.pop().is_none());
}

#[test]
fn word_list_input_produces_contiguous_text() {
    let source = [0xffu8, 0, 92, 128];
    let words = source.iter().rev().fold(Bytes::List::nil(), |tail, &byte| {
        Bytes::List::cons(code::frontend_byte(BigInt::from(byte)), tail)
    });
    let text = code::source_chars((&words).into());
    assert_eq!(text.as_slice(), Some(source.as_slice()));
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
    let token = |text: &'static [u8]| {
        code::Lexeme::Atom(code::LexKind::LiteralTok, Bytes::List::literal(text))
    };
    assert!(
        matches!(code::read_lit(token("'中'".as_bytes())), code::Option::Some(code::Lit::LChar(n)) if n == BigInt::from(0x4e2du32))
    );
    assert!(
        matches!(code::read_lit(token(br"b'\xff'")), code::Option::Some(code::Lit::LByte(b)) if code::frontend_byte_value(b) == BigInt::from(255))
    );
}

#[test]
fn rejects_invalid_scalar_but_accepts_bom() {
    assert!(parse(b"fn f() -> char { '\xff' }").is_none());
    assert!(parse(br"fn f() -> char { '\u{d800}' }").is_none());
    assert!(parse(b"\xef\xbb\xbffn f() {}").is_some());
}
