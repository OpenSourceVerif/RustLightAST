// L. Uses of the functions of L_sorting and L_checked_conversions that rustc refuses
struct Bare(i32);

#[derive(PartialEq, PartialOrd)]
struct Partial(i32);

// expect: rejected E0277
pub fn case_sort_without_order() -> i32 {
    let mut v = vec![Bare(1), Bare(2)];
    v.sort();
    v[0].0
}

// expect: rejected E0277
pub fn case_sort_with_a_partial_order() -> i32 {
    let mut v = vec![Partial(1), Partial(2)];
    v.sort();
    v[0].0
}

// expect: rejected E0308
pub fn case_sort_by_a_truth_value() -> i32 {
    let mut v = vec![1, 2];
    v.sort_by(|a, b| a < b);
    v[0]
}

// expect: rejected E0277
pub fn case_contains_without_equality() -> bool {
    [Bare(1)].contains(&Bare(1))
}

// expect: rejected E0308
pub fn case_contains_by_value() -> bool {
    vec![1, 2].contains(2)
}

// expect: rejected E0599
pub fn case_clone_from_without_clone() -> i32 {
    let mut a = Bare(1);
    a.clone_from(&Bare(2));
    a.0
}

// expect: rejected E0277
pub fn case_array_of_owners_from_a_slice() -> i32 {
    let v = vec![Box::new(1), Box::new(2)];
    let a: [Box<i32>; 2] = v[..].try_into().unwrap();
    *a[0]
}

// expect: rejected E0277
pub fn case_no_conversion() -> bool {
    let r: Result<bool, _> = 5i32.try_into();
    r.is_ok()
}
