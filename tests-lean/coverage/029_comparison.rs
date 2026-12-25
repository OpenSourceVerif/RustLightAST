// 029. Expressions & Operations / Operator / Comparison: a == b, a != b, a < b, a > b, a <= b, a >= b

fn bits(a: i32, b: i32) -> u8 {
    (a == b) as u8
        | ((a != b) as u8) << 1
        | ((a < b) as u8) << 2
        | ((a > b) as u8) << 3
        | ((a <= b) as u8) << 4
        | ((a >= b) as u8) << 5
}

pub fn case_less() -> u8 {
    bits(-1, 1)
}

pub fn case_equal() -> u8 {
    bits(3, 3)
}

pub fn case_greater() -> u8 {
    bits(3, -3)
}
