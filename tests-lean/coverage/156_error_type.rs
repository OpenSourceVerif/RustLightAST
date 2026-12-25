// 156. Error Handling / Recoverable Error / Error Type: enum MyError { .. }, impl std::error::Error for MyError, Box<dyn Error>

#[derive(Debug)]
enum MyError {
    Negative(i32),
    Zero,
}

impl std::fmt::Display for MyError {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            MyError::Negative(n) => write!(f, "negative {n}"),
            MyError::Zero => write!(f, "zero"),
        }
    }
}

impl std::error::Error for MyError {}

fn check(x: i32) -> Result<i32, Box<dyn std::error::Error>> {
    if x < 0 {
        return Err(Box::new(MyError::Negative(x)));
    }
    if x == 0 {
        Err(MyError::Zero)?
    }
    Ok(x)
}

pub fn case_message() -> bool {
    check(-3).unwrap_err().to_string() == "negative -3"
        && check(0).unwrap_err().to_string() == "zero"
        && check(4).is_ok()
}
