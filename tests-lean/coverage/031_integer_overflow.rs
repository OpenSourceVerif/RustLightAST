// 031. Expressions & Operations / Operator / Integer Overflow: i32::MAX + 1 (wraps, or panics with overflow checks), -i32::MIN

fn add(a: i32, b: i32) -> i32 {
    a + b
}

fn neg(a: i32) -> i32 {
    -a
}

pub fn case_add() -> i32 {
    add(2147483647, 1)
}

pub fn case_negate() -> i32 {
    neg(-2147483648)
}

pub fn case_multiply() -> u8 {
    let a = 16u8;
    a * a
}
