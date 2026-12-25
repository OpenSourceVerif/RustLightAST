// L. the elements of a loop while the memory changes

// expect: ub dangling
pub fn case_push_through_pointer() -> i32 {
    let mut v = vec![1, 2];
    let p = &raw mut v;
    let mut n = 0;
    for x in unsafe { &*p } {
        n += *x;
        unsafe { (*p).push(3) };
    }
    n
}

// expect: ub dangling
pub fn case_freed() -> i32 {
    let p = Box::into_raw(Box::new([1, 2]));
    let mut n = 0;
    for x in unsafe { &*p } {
        n += *x;
        if n == 1 {
            drop(unsafe { Box::from_raw(p) });
        }
    }
    n
}

// expect: ub alias
pub fn case_write_under_iter_mut() -> i32 {
    let mut a = [1, 2];
    let p = &raw mut a;
    for x in &mut a {
        unsafe { (*p)[0] = 5 };
        *x += 1;
    }
    a[0]
}
