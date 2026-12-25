// 009. Types / Compound / Slice: [i32], &a[1..3], &mut a[..]
// part: part of an array

pub fn case_range() -> i32 {
    let a = [1, 2, 3, 4];
    let s = &a[1..3];
    s[0] * 10 + s[1]
}

pub fn case_range_mut() -> i32 {
    let mut a = [1, 2, 3];
    let s = &mut a[..];
    s[0] = 7;
    a[0]
}

pub fn case_length() -> usize {
    let a = [1, 2, 3, 4];
    a[1..].len()
}
