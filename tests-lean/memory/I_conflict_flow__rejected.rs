// I. conflicts through loops, branches and matches

enum E {
    A(i32),
    B,
}

// The reference of one iteration is used in the next.
// expect: rejected E0506
pub fn case_next_iteration() -> i32 {
    let mut x: i32 = 0;
    let y: i32 = 5;
    let mut r: &i32 = &y;
    let mut n: i32 = 0;
    while n < 10 {
        x = n;
        n += *r + 1;
        r = &x;
    }
    n
}

// expect: rejected E0499
pub fn case_borrow_in_a_loop() -> i32 {
    let mut x: i32 = 0;
    let mut y: i32 = 5;
    let mut r: &mut i32 = &mut y;
    let mut i: i32 = 0;
    while i < 2 {
        let s: &mut i32 = &mut x;
        *s += *r;
        r = s;
        i += 1;
    }
    i
}

// expect: rejected E0506
pub fn case_one_branch() -> i32 {
    let mut x: i32 = 5;
    let y: i32 = 6;
    let c: bool = false;
    let r: &i32 = if c { &x } else { &y };
    x = 7;
    *r
}

// expect: rejected E0506
pub fn case_binding_of_a_pattern() -> i32 {
    let mut e: E = E::A(5);
    let n: i32 = match &e {
        E::A(x) => {
            e = E::B;
            *x
        }
        E::B => 0,
    };
    match e {
        E::A(x) => x,
        E::B => n,
    }
}

// The reference is returned in one branch only, but rustc takes the borrow to
// last in the other one too. (Polonius, the borrow checker to come, does not.)
fn positive(r: &mut i32) -> &mut i32 {
    let s: &mut i32 = &mut *r;
    if *s > 0 {
        return s;
    }
    *r = 1;
    r
}

// expect: rejected E0506
pub fn case_returned_in_one_branch() -> i32 {
    let mut x: i32 = 0;
    *positive(&mut x)
}
