// 181. Macros / Attribute / Other Attribute: #[inline], #[allow(dead_code)], #[must_use]

#[inline]
fn one() -> i32 {
    1
}

#[allow(dead_code)]
fn unused() {}

pub fn case_inline_allow() -> i32 {
    one()
}
