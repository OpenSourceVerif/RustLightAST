// 071. Pattern Matching / Match Feature / Exhaustiveness: every value must be covered: match b { true => 1, false => 0 }
// expect: rejected E0004

pub fn case_missing() -> i32 {
    let b = 3u8;
    match b {
        0 => 1,
        1 => 0,
    }
}
