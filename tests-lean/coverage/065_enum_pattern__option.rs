// 065. Pattern Matching / Pattern Kind / Enum Variant: Some(x), None, E::C { x }
// part: Option

fn g(o: Option<i32>) -> i32 {
    match o {
        Some(0) => 1,
        Some(x) => x,
        None => 9,
    }
}

pub fn case_option() -> i32 {
    g(Some(0)) * 100 + g(Some(5)) * 10 + g(None)
}
