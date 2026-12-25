// 108. Borrowing & Lifetime / Lifetime / Static Lifetime: &'static str, "literal"

fn name() -> &'static str {
    "literal"
}

pub fn case_string() -> u8 {
    let s: &'static str = name();
    let _t = s;
    1
}

pub fn case_constant_borrowed() -> i32 {
    let r: &'static i32 = &5;
    *r
}
