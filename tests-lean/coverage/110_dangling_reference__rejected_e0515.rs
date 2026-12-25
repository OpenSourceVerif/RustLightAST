// 110. Borrowing & Lifetime / Lifetime / Dangling Reference: rejected: returning a reference to a local (E0106, E0515), x does not live long enough (E0597)
// expect: rejected E0515

fn local<'a>() -> &'a i32 {
    let x = 5;
    &x
}

pub fn case_returned() -> i32 {
    *local()
}
