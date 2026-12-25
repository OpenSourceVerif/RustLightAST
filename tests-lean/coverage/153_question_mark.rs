// 153. Error Handling / Recoverable Error / Question Mark: let n = s.parse::<i32>()?;

fn half(x: i32) -> Option<i32> {
    if x % 2 == 0 { Some(x / 2) } else { None }
}

fn quarter(x: i32) -> Option<i32> {
    let h = half(x)?;
    half(h)
}

fn sum(a: &str, b: &str) -> Result<i32, std::num::ParseIntError> {
    Ok(a.parse::<i32>()? + b.parse::<i32>()?)
}

pub fn case_option() -> i32 {
    quarter(8).unwrap_or(-1) * 10 + quarter(6).unwrap_or(-1)
}

pub fn case_result() -> i32 {
    sum("1", "2").unwrap_or(-1) * 10 + sum("1", "x").unwrap_or(-1)
}
