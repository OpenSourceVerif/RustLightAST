// 031. Expressions & Operations / Operator / Integer Overflow: i32::MAX + 1 (wraps, or panics with overflow checks), -i32::MIN
// part: constants of the types

pub fn case_max() -> i32 {
    let m = i32::MAX;
    m + 1
}
