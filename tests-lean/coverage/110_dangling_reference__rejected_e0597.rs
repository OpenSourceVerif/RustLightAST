// 110. Borrowing & Lifetime / Lifetime / Dangling Reference: rejected: returning a reference to a local (E0106, E0515), x does not live long enough (E0597)
// expect: rejected E0597

pub fn case_scope() -> i32 {
    let mut r = &0;
    let c = true;
    if c {
        let x = 5;
        r = &x;
    }
    *r
}
