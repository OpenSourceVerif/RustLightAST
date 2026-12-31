// Two shared references to the same bytes, of which one or both are arguments of a call. A read through one of them, outside
// of what it was made for, is no access of the other one.
fn f(q: *const u8, a: &u8, p: *mut u8) -> u8 {
    unsafe { let n: u8 = *q; *p = 5; n + *a }
}

// expect: u8 3
pub fn case_parent() -> u8 {
    let mut x: [u8; 2] = [1, 2];
    let p: *mut u8 = &raw mut x as *mut u8;
    unsafe { let q: *const u8 = &raw const *(&*p.add(1)); f(q.sub(1), &*q, p) }
}

fn g(a: &u8, p: *mut u8) -> u8 {
    unsafe {
        let q: *const u8 = &raw const *(&*p.add(1));
        let n: u8 = *q.sub(1);
        *p = 5;
        n + *a
    }
}

// expect: u8 3
pub fn case_sibling() -> u8 {
    let mut x: [u8; 2] = [1, 2];
    let p: *mut u8 = &raw mut x as *mut u8;
    unsafe { g(&*p.add(1), p) }
}

fn k(b: &u8) -> u8 {
    unsafe { *(&raw const *b).sub(1) }
}

fn h(a: &u8, p: *mut u8) -> u8 {
    unsafe { let n: u8 = k(&*p.add(1)); *p = 5; n + *a }
}

// Both are protected, but by different calls.
// expect: u8 3
pub fn case_inner_call() -> u8 {
    let mut x: [u8; 2] = [1, 2];
    let p: *mut u8 = &raw mut x as *mut u8;
    unsafe { h(&*p.add(1), p) }
}
