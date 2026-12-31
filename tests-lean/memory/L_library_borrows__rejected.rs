// L. The same functions and the borrow checker
// expect: rejected E0502
pub fn case_sort_while_borrowed() -> i32 {
    let mut v = vec![2, 1];
    let first = &v[0];
    v.sort();
    *first
}

// expect: rejected E0596
pub fn case_sort_of_a_constant_variable() -> i32 {
    let v = [2, 1];
    v.sort();
    v[0]
}

// expect: rejected E0506
pub fn case_array_reference_keeps_the_borrow() -> i32 {
    let mut v = [1, 2, 3];
    let a: &mut [i32; 2] = (&mut v[1..]).try_into().unwrap();
    v[0] = 1;
    a[0]
}

// expect: rejected E0502
pub fn case_clone_from_itself() -> usize {
    let mut v = vec![1];
    v.clone_from(&v);
    v.len()
}

// expect: rejected E0382
pub fn case_expect_moves() -> bool {
    let r: Result<i32, String> = Ok(4);
    r.expect("a number");
    r.is_ok()
}
