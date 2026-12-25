// 027. Expressions & Operations / Operator / Arithmetic: a + b, a - b, a * b, a / b, a % b, -a

fn all(a: i32, b: i32) -> i32 {
    (a + b) * 1000 + (a - b) * 100 + a / b * 10 + a % b
}

pub fn case_signs() -> i32 {
    all(-7, 2) + all(7, -2) * 3
}

pub fn case_negate() -> i32 {
    let a = 5;
    -a - -3
}

pub fn case_precedence() -> i32 {
    2 + 3 * 4 - 10 / 5
}
