// B. slices from pointers

pub fn case_from_raw_parts() -> i32 {
    let a: [i32; 4] = [1, 2, 3, 4];
    let p: *const i32 = a.as_ptr();
    let s: &[i32] = unsafe { std::slice::from_raw_parts(p.add(1), 2) };
    s[0] * 10 + s[1]
}

pub fn case_from_raw_parts_mut() -> i32 {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let p: *mut i32 = a.as_mut_ptr();
    let s: &mut [i32] = unsafe { std::slice::from_raw_parts_mut(p, 2) };
    s[1] = 7;
    a[0] * 10 + a[1]
}
