// L. Values without an order

#[derive(PartialEq, PartialOrd)]
struct Partly(i32);

#[derive(PartialEq)]
struct Equal(i32);

fn greater<T: Ord>(a: T, b: T) -> T {
    if a > b { a } else { b }
}

// expect: rejected E0369
pub fn case_struct() -> bool {
    Equal(1) < Equal(2)
}

// expect: rejected E0369
pub fn case_tuple() -> bool {
    (Equal(1), 1) < (Equal(2), 1)
}

// expect: rejected E0277
pub fn case_bound() -> i32 {
    greater(Partly(1), Partly(2)).0
}

// expect: rejected E0308
pub fn case_array_and_vec() -> bool {
    let v = vec![1, 2];
    [1, 2] < v
}

// expect: rejected E0277
pub fn case_number_and_tuple() -> bool {
    3 < (1, 2)
}
