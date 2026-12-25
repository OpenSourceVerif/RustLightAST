// 032. Expressions & Operations / Place / Variable: x

pub fn case_read_and_write() -> i32 {
    let mut x = 1;
    let y = x;
    x = 5;
    x * 10 + y
}
