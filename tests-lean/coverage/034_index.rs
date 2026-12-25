// 034. Expressions & Operations / Place / Index: a[i], v[i], s[1..3]

pub fn case_array() -> i32 {
    let a = [3, 4, 5];
    let i = 2usize;
    a[i] * 10 + a[i - 1]
}

pub fn case_panics() -> i32 {
    let a = [3, 4, 5];
    let i = 3usize;
    a[i]
}
