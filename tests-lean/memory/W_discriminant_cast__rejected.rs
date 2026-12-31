// W. Casts of enums that are not allowed

enum WithField {
    A(i32),
    B,
}

// expect: rejected E0605
pub fn case_cast_with_field() -> i32 {
    WithField::B as i32
}

enum Bit {
    Off,
    On = 1,
}

// expect: rejected E0054
pub fn case_cast_to_bool() -> bool {
    Bit::On as bool
}

// expect: rejected E0604
pub fn case_cast_to_char() -> char {
    Bit::On as char
}

// expect: rejected E0308
pub fn case_no_cast() -> i32 {
    let n: i32 = Bit::On;
    n
}
