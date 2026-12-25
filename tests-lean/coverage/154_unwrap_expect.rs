// 154. Error Handling / Recoverable Error / Unwrap & Expect: r.unwrap(), r.expect("msg")

pub fn case_values() -> i32 {
    let r: Result<i32, u8> = Ok(4);
    let o = Some(5);
    r.unwrap() * 10 + o.expect("some")
}

pub fn case_unwrap_error() -> i32 {
    let r: Result<i32, u8> = Err(4);
    r.unwrap()
}

pub fn case_expect_none() -> i32 {
    let o: Option<i32> = None;
    o.expect("nothing there")
}
