// 152. Error Handling / Recoverable Error / Result: Ok(v), Err(e), "5".parse::<i32>()
// part: the Result of std

fn div(a: i32, b: i32) -> Result<i32, u8> {
    if b == 0 { Err(1) } else { Ok(a / b) }
}

fn show(r: Result<i32, u8>) -> i32 {
    match r {
        Ok(x) => x,
        Err(e) => -(e as i32),
    }
}

pub fn case_both() -> i32 {
    show(div(8, 2)) * 10 + show(div(1, 0))
}

pub fn case_parse() -> bool {
    "5".parse::<i32>() == Ok(5) && "x".parse::<i32>().is_err()
}
