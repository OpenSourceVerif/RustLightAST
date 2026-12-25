// 097. Borrowing & Lifetime / Borrow Rule / Shared Borrow: let r1 = &x; let r2 = &x; (many readers)

pub fn case_many() -> i32 {
    let x = 5;
    let r1 = &x;
    let r2 = &x;
    let r3 = r2;
    *r1 * 100 + *r2 * 10 + *r3 + x
}
