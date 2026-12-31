// L. `ref` in the alternatives of a pattern

// expect: rejected E0409
pub fn case_bound_in_two_ways() -> bool {
    match (1, &2) {
        (1, a) | (ref a, _) => *a == 1,
    }
}

// expect: rejected E0408
pub fn case_not_bound() -> u32 {
    match (1, 2) {
        (ref a, 1) | (1, _) => 1,
        _ => 0,
    }
}
