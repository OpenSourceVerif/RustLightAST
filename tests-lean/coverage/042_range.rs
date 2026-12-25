// 042. Expressions & Operations / Range / Range: 0..n, 0..=n, a.., ..b, ..

pub fn case_fields() -> i32 {
    let r = 2..7;
    r.end - r.start
}

pub fn case_sum() -> i32 {
    let mut s = 0;
    for i in 1..=4 {
        s += i;
    }
    s
}

pub fn case_slices() -> usize {
    let a = [1, 2, 3, 4, 5];
    a[2..].len() * 100 + a[..1].len() * 10 + a[..].len()
}
