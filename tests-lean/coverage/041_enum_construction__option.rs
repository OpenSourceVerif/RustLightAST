// 041. Expressions & Operations / Construction / Enum Variant: E::A, E::B(3), E::C { x: 1 }, Some(5)
// part: Option

pub fn case_some() -> i32 {
    match Some(5) {
        Some(x) => x,
        None => 0,
    }
}
