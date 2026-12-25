// 061. Pattern Matching / Pattern Kind / Literal: 0, 'a', true, "str"

fn f(x: i8, b: bool) -> i32 {
    match (x, b) {
        (0, true) => 1,
        (-1, false) => 2,
        (_, true) => 3,
        _ => 4,
    }
}

pub fn case_numbers() -> i32 {
    f(0, true) * 1000 + f(-1, false) * 100 + f(5, true) * 10 + f(5, false)
}

pub fn case_byte() -> i32 {
    match 97u8 {
        b'a' => 1,
        _ => 0,
    }
}
