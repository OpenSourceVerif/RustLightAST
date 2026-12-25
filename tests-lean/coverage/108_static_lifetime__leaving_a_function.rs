// 108. Borrowing & Lifetime / Lifetime / Static Lifetime: &'static str, "literal"
// part: leaving a function

fn five() -> &'static i32 {
    &5
}

pub fn case_promoted() -> i32 {
    let r = five();
    *r
}
