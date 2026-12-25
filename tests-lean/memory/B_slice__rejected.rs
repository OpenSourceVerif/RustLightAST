// B. borrows of slices

// For rustc an index can be any element, also when the ranges are constants.
// expect: rejected E0499
pub fn case_two_parts() -> i32 {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let s: &mut [i32] = &mut a[..2];
    let t: &mut [i32] = &mut a[2..];
    s[0] = 5;
    t[0] = 6;
    a[0]
}

// expect: rejected E0506
pub fn case_assign_element() -> i32 {
    let mut a: [i32; 4] = [1, 2, 3, 4];
    let s: &[i32] = &a[..2];
    a[3] = 6;
    s[0]
}

// expect: rejected E0508
pub fn case_move_out_of_element() -> i32 {
    let a: [Box<i32>; 2] = [Box::new(1), Box::new(2)];
    let i: usize = 1;
    let b: Box<i32> = a[i];
    *b
}
