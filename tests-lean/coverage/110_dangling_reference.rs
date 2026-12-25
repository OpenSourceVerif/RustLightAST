// 110. Borrowing & Lifetime / Lifetime / Dangling Reference: rejected: returning a reference to a local (E0106, E0515), x does not live long enough (E0597)

pub fn case_lives_long_enough() -> i32 {
    let x = 5;
    let r: &i32;
    {
        let y = &x;
        r = y;
    }
    *r
}
