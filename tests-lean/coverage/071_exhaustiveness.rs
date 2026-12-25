// 071. Pattern Matching / Match Feature / Exhaustiveness: every value must be covered: match b { true => 1, false => 0 }

pub fn case_bool() -> i32 {
    let b = true;
    match b {
        true => 1,
        false => 0,
    }
}

pub fn case_all_bytes() -> i32 {
    match 200u8 {
        0..=99 => 1,
        100..=255 => 2,
    }
}
