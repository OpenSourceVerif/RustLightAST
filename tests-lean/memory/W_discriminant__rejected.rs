// W. Discriminants: two that are the same, and one that does not fit

enum Same {
    A = 1,
    B = 1,
}

// expect: rejected E0081
pub fn case_same() -> i32 {
    Same::B as i32
}

enum SameByCounting {
    A = 1,
    B = 0,
    C,
}

// expect: rejected E0081
pub fn case_same_by_counting() -> i32 {
    SameByCounting::C as i32 + SameByCounting::B as i32
}

#[repr(u8)]
enum TooBig {
    A = 255,
    B,
}

// expect: rejected E0370
pub fn case_overflow() -> i32 {
    TooBig::B as i32
}

enum WithField {
    A(i32),
    B = 1,
}

// expect: rejected E0732
pub fn case_field_without_repr() -> i32 {
    match WithField::A(1) {
        WithField::A(n) => n,
        WithField::B => 0,
    }
}

#[repr(C)]
enum WithFieldC {
    A(i32) = 3,
    B,
}

// expect: rejected E0732
pub fn case_field_with_repr_c() -> i32 {
    match WithFieldC::A(1) {
        WithFieldC::A(n) => n,
        WithFieldC::B => 0,
    }
}
