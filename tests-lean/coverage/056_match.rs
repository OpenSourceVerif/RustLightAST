// 056. Pattern Matching / Construct / Match: match x { 0 => a, 1 | 2 => b, _ => c }

fn f(x: i32) -> i32 {
    match x {
        0 => 5,
        1 | 2 => 6,
        _ => 7,
    }
}

pub fn case_integers() -> i32 {
    f(0) * 1000 + f(1) * 100 + f(2) * 10 + f(-3)
}

pub fn case_first_arm_counts() -> i32 {
    match (1, 2) {
        (1, _) => 1,
        (_, 2) => 2,
        _ => 3,
    }
}
