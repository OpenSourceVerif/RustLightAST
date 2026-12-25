// 110. Borrowing & Lifetime / Lifetime / Dangling Reference: rejected: returning a reference to a local (E0106, E0515), x does not live long enough (E0597)
// expect: rejected E0106

fn missing() -> &i32 {
    let b = Box::new(1);
    &*b
}

pub fn case_no_lifetime() -> i32 {
    *missing()
}
