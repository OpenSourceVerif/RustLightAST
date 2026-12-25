// F. pointers into a Vec

// expect: ub dangling
pub fn case_growth() -> i32 {
    let mut v: Vec<i32> = Vec::with_capacity(1);
    v.push(1);
    let p: *const i32 = v.as_ptr();
    v.reserve(10);
    v.push(2);
    unsafe { *p }
}

// expect: ub dangling
pub fn case_vector_dropped() -> i32 {
    let mut v: Vec<i32> = Vec::new();
    v.push(1);
    let p: *const i32 = v.as_ptr();
    drop(v);
    unsafe { *p }
}

// expect: ub uninit
pub fn case_behind_the_length() -> i32 {
    let mut v: Vec<i32> = Vec::with_capacity(2);
    v.push(1);
    unsafe { *v.as_ptr().add(1) }
}
