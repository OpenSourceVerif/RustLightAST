// 068. Pattern Matching / Pattern Kind / Range: 1..=5, 'a'..='z'

fn f(x: i32) -> i32 {
    match x {
        ..=-1 => 0,
        0..5 => 1,
        5..=9 => 2,
        10.. => 3,
    }
}

pub fn case_integers() -> i32 {
    f(-1) * 1000 + f(4) * 100 + f(5) * 10 + f(10)
}

pub fn case_bytes() -> i32 {
    match b'q' {
        b'a'..=b'z' => 1,
        _ => 0,
    }
}
