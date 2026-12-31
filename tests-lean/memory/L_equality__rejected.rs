// L. Values that cannot be compared

struct Bare;

#[derive(PartialEq)]
struct Number(i32);

fn same<T: PartialEq>(a: &T, b: &T) -> bool {
    a == b
}

fn total<T: Eq>(a: &T, b: &T) -> bool {
    a == b
}

// expect: rejected E0369
pub fn case_struct() -> bool {
    Bare == Bare
}

// expect: rejected E0369
pub fn case_vec() -> bool {
    vec![Bare] == vec![Bare]
}

// expect: rejected E0369
pub fn case_tuple() -> bool {
    (Bare, 1) == (Bare, 1)
}

// expect: rejected E0369
pub fn case_closure() -> bool {
    let f = || 1;
    f == f
}

// expect: rejected E0277
pub fn case_bound() -> bool {
    same(&vec![Some(Bare)], &vec![Some(Bare)])
}

// expect: rejected E0277
pub fn case_eq_bound() -> bool {
    total(&Number(1), &Number(1))
}

// expect: rejected E0277
pub fn case_array_and_vec() -> bool {
    let v = vec![1, 2, 3];
    [1, 2, 3] == v
}

// expect: rejected E0277
pub fn case_lengths() -> bool {
    [1, 2, 3] == [1, 2]
}

// expect: rejected E0277
pub fn case_reference_and_value() -> bool {
    let x = 1;
    &x == 1
}

// expect: rejected E0277
pub fn case_elements() -> bool {
    vec![1] == vec!['c']
}

// expect: rejected E0308
pub fn case_other_type() -> bool {
    Number(1) == 1
}

// expect: rejected E0308
pub fn case_option_and_value() -> bool {
    Some(1) == 1
}
