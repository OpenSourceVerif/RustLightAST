// 099. Borrowing & Lifetime / Borrow Rule / Conflict: rejected: let r = &mut x; let s = &x; *r += 1; (E0502, E0499)
// expect: rejected E0499

pub fn case_two_writers() -> i32 {
    let mut x = 1;
    let r = &mut x;
    let s = &mut x;
    *r += 1;
    *s += 1;
    x
}
