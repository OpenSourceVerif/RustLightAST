// 150. Error Handling / Panic / Unwinding & Abort: stack unwinding with drops; panic = "abort"; std::panic::catch_unwind

pub fn case_catch() -> i32 {
    let r = std::panic::catch_unwind(|| {
        if true {
            panic!("inside");
        }
        5
    });
    match r {
        Ok(x) => x,
        Err(_) => -1,
    }
}
