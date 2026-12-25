// I. signatures and structs that need a lifetime

fn larger(a: &i32, b: &i32) -> &i32 {
    if *a > *b { a } else { b }
}

// expect: rejected E0106
pub fn case_two_parameters() -> i32 {
    let x: i32 = 5;
    *larger(&x, &6)
}

fn nothing() -> &i32 {
    &5
}

// expect: rejected E0106
pub fn case_no_parameter() -> i32 {
    *nothing()
}

struct Holder {
    r: &i32,
}

// expect: rejected E0106
pub fn case_struct() -> i32 {
    let x: i32 = 5;
    let h: Holder = Holder { r: &x };
    *h.r
}
