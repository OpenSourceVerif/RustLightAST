// 149. Error Handling / Panic / Implicit Panic: a[10] out of bounds, x / 0, i32::MIN / -1, None.unwrap(), a RefCell borrowed twice

fn div(a: i32, b: i32) -> i32 {
    a / b
}

pub fn case_index() -> i32 {
    let a = [1, 2];
    let i = 10usize;
    a[i]
}

pub fn case_divide_by_zero() -> i32 {
    div(1, 0)
}

pub fn case_divide_overflow() -> i32 {
    div(-2147483648, -1)
}
