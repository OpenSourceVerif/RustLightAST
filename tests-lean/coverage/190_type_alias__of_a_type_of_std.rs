// 190. Module & Global / Global Item / Type Alias: type Km = i32;, type Result<T> = std::result::Result<T, MyError>;
// part: of a type of std

struct MyError;
type Result<T> = std::result::Result<T, MyError>;

fn f(x: i32) -> Result<i32> {
    if x > 0 { Ok(x) } else { Err(MyError) }
}

pub fn case_result() -> i32 {
    match f(3) {
        Ok(x) => x,
        Err(MyError) => 0,
    }
}
