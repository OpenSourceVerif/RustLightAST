// 031. Expressions & Operations / Operator / Integer Overflow: i32::MAX + 1 (wraps, or panics with overflow checks), -i32::MIN
// part: methods that say what happens

pub fn case_wrapping() -> i32 {
    2147483647i32.wrapping_add(1)
}

pub fn case_saturating() -> u8 {
    250u8.saturating_add(10)
}
