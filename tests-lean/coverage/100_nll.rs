// 100. Borrowing & Lifetime / Borrow Rule / Non-Lexical Lifetime: let r = &mut x; *r += 1; let s = &x; (accepted: r is no longer used)

pub fn case_last_use() -> i32 {
    let mut x = 1;
    let r = &mut x;
    *r += 1;
    let s = &x;
    *s + x
}
