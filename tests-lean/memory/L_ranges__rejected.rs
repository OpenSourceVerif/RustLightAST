// L. Ranges as arguments and as indices: types

// expect: rejected E0277
pub fn case_index_of_i32() -> usize {
    let s = [1, 2, 3];
    let r = 1i32..2;
    let _t = &s[r];
    1
}

// expect: rejected E0277
pub fn case_copy_within() -> usize {
    let mut a = [vec![1], vec![2]];
    a.copy_within(0..1, 1);
    a.len()
}

// expect: rejected E0133
pub fn case_unchecked() -> i32 {
    let s = [1, 2, 3];
    s.get_unchecked(1..2)[0]
}
