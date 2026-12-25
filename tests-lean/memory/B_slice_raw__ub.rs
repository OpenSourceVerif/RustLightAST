// B. slices from pointers

// expect: ub bounds
pub fn case_longer_than_the_array() -> i32 {
    let a: [i32; 3] = [1, 2, 3];
    let s: &[i32] = unsafe { std::slice::from_raw_parts(a.as_ptr(), 4) };
    s[0]
}

// expect: ub bounds
pub fn case_pointer_of_a_part() -> i32 {
    let a: [i32; 3] = [1, 2, 3];
    let s: &[i32] = &a[1..];
    let p: *const i32 = s.as_ptr();
    unsafe { *p.add(2) }
}

// expect: ub dangling
pub fn case_array_is_gone() -> i32 {
    let s: &[i32] = {
        let a: [i32; 3] = [1, 2, 3];
        let p: *const i32 = a.as_ptr();
        unsafe { std::slice::from_raw_parts(p, 3) }
    };
    s[0]
}
