// I. variables without a value

// expect: rejected E0381
pub fn case_read() -> i32 {
    let x: i32;
    x + 1
}

// expect: rejected E0381
pub fn case_only_one_branch() -> i32 {
    let c: bool = true;
    let x: i32;
    if c {
        x = 1;
    }
    x
}
