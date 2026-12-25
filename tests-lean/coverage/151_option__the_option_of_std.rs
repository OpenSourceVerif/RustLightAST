// 151. Error Handling / Recoverable Error / Option: Some(v), None, opt.unwrap_or(0)
// part: the Option of std

fn half(x: i32) -> Option<i32> {
    if x % 2 == 0 { Some(x / 2) } else { None }
}

pub fn case_std() -> i32 {
    half(8).unwrap_or(0) * 10 + half(7).unwrap_or(9)
}
