// 181. Macros / Attribute / Other Attribute: #[inline], #[allow(dead_code)], #[must_use]
// part: must_use

#[must_use]
#[inline(always)]
fn one() -> i32 {
    1
}

pub fn case_must_use() -> i32 {
    one()
}
