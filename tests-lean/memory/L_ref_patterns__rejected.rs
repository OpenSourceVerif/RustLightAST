// L. `ref` in patterns: names and types

// expect: rejected binding
pub fn case_ref_below_reference() -> u32 {
    match &Some(3) {
        Some(ref x) => *x,
        None => 0,
    }
}

// expect: rejected binding
pub fn case_mut_below_reference() -> u32 {
    let v = Some(3);
    let Some(mut x) = &v else { return 0 };
    1
}

// expect: rejected binding
pub fn case_reference_below_reference() -> u32 {
    if let Some(&x) = &Some(&3) { x } else { 0 }
}

// expect: rejected E0308
pub fn case_ref_is_a_reference() -> u32 {
    let ref x = 5;
    x
}

// expect: rejected E0308
pub fn case_else_must_diverge() -> u32 {
    let Some(x) = Some(1) else { 7 };
    x
}
