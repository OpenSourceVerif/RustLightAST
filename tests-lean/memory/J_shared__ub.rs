// J. & and raw pointers

fn set(p: *mut i32) {
    unsafe {
        *p = 6;
    }
}

// expect: ub alias
pub fn case_written_before_the_last_use() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = &raw mut x;
    let r: &i32 = unsafe { &*p };
    let a: i32 = *r;
    unsafe {
        *p = 6;
    }
    a * 10 + *r
}

// expect: ub alias
pub fn case_written_by_a_function() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = &raw mut x;
    let r: &i32 = unsafe { &*p };
    set(p);
    *r
}

// expect: ub alias
pub fn case_shared_reference_as_mut() -> i32 {
    let mut x: i32 = 5;
    let r: &i32 = &x;
    set(r as *const i32 as *mut i32);
    x += 1;
    x
}
