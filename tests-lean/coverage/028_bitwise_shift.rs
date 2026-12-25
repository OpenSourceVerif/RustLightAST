// 028. Expressions & Operations / Operator / Bitwise & Shift: a & b, a | b, a ^ b, !a, a << 2, a >> 2

pub fn case_bits() -> u8 {
    let a = 0b1100u8;
    let b = 0b1010u8;
    (a & b) | (a ^ b) << 4
}

pub fn case_not() -> i16 {
    !5i16
}

pub fn case_shift() -> i8 {
    (1i8 << 7) >> 3
}

pub fn case_logical_shift() -> u8 {
    (0xf0u8 >> 2) + (3u8 << 7u32)
}

pub fn case_too_far() -> u8 {
    let n = 8;
    1u8 << n
}
