// 034. Expressions & Operations / Place / Index: a[i], v[i], s[1..3]
// part: vectors and ranges

pub fn case_vec() -> i32 {
    let v = vec![3, 4, 5];
    v[1]
}

pub fn case_slice_range() -> i32 {
    let a = [3, 4, 5, 6];
    let s = &a[..];
    s[1..3][1]
}

pub fn case_range_panics() -> usize {
    let a = [3, 4];
    let n = 5;
    a[1..n].len()
}
