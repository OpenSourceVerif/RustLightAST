// 147. Error Handling / Panic / Explicit Panic: panic!("msg"), unreachable!(), todo!()

pub fn case_panic() -> i32 {
    panic!("msg")
}

pub fn case_panic_in_branch() -> i32 {
    let x = 3;
    if x > 2 {
        panic!("too large");
    }
    x
}
