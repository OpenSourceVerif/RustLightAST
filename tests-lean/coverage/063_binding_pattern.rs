// 063. Pattern Matching / Pattern Kind / Binding: x, mut x, ref x, ref mut x, n @ 1..=9

pub fn case_mut() -> i32 {
    let (mut a, b) = (1, 2);
    a += b;
    a
}

pub fn case_at() -> i32 {
    match 5 {
        n @ 1..=9 => n * 2,
        n => n,
    }
}
