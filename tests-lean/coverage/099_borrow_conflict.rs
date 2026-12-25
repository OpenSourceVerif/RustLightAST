// 099. Borrowing & Lifetime / Borrow Rule / Conflict: rejected: let r = &mut x; let s = &x; *r += 1; (E0502, E0499)

pub fn case_one_after_the_other() -> i32 {
    let mut x = 1;
    {
        let r = &mut x;
        *r += 1;
    }
    let s = &x;
    *s
}
