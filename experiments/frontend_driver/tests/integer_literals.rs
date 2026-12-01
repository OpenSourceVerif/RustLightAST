use rustlight_frontend::{parse, print};

#[test]
fn prints_full_width_literals_in_expressions_and_patterns() {
    let source = b"fn wide() -> u128 { 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128 }
        fn minimum(x: i128) -> i128 {
            match x {
                -170141183460469231731687303715884105728i128 =>
                    -170141183460469231731687303715884105728i128,
                _ => 0i128,
            }
        }";
    let (symbols, module) = parse(source).unwrap();
    let printed = print(symbols, module);
    let text = std::str::from_utf8(&printed).unwrap();
    assert!(text.contains(&format!("{}u128", u128::MAX)));
    assert_eq!(text.matches(&format!("{}i128", i128::MIN)).count(), 2);
    let (symbols, module) = parse(&printed).unwrap();
    assert_eq!(print(symbols, module), printed);
}

#[test]
fn preserves_magnitudes_beyond_128_bits() {
    // Both signs exceed Rust's primitive range. This checks the parser and
    // printer before any Rust type checking or numeric range validation.
    let magnitude =
        "115792089237316195423570985008687907853269984665640564039457584007913129639936";
    let source =
        format!("fn f(x: i128) -> i128 {{ match x {{ -{magnitude} => {magnitude}, _ => 0 }} }}");
    let (symbols, module) = parse(source.as_bytes()).unwrap();
    let printed = print(symbols, module);
    let text = std::str::from_utf8(&printed).unwrap();
    assert!(text.contains(&format!("-{magnitude} => {magnitude}")));
    let (symbols, module) = parse(&printed).unwrap();
    assert_eq!(print(symbols, module), printed);
}
