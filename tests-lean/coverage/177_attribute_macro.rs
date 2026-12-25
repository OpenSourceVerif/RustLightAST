// 177. Macros / Procedural Macro / Attribute Macro: #[test], #[tokio::main]
// with: proc-macro support/177_macros.rs

#[macros::plus_one]
fn four() -> i32 {
    4
}

#[test]
fn only_in_tests() {
    assert_eq!(four(), 5);
}

pub fn case_attribute() -> i32 {
    four()
}
