// 001. Types / Primitive / Integer: i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize

pub fn case_sizes() -> u128 {
    let a: (i8, i16, i32, i64, i128, isize) = (-1, -2, -3, -4, -5, -6);
    let b: (u8, u16, u32, u64, u128, usize) = (255, 65535, 4294967295, 18446744073709551615, 7, 8);
    b.0 as u128
        + b.1 as u128
        + b.2 as u128
        + b.3 as u128
        + b.4
        + b.5 as u128
        + (a.0 as i128 + a.1 as i128 + a.2 as i128 + a.3 as i128 + a.4 + a.5 as i128 + 100) as u128
}

pub fn case_usize_is_64_bits() -> usize {
    4294967296usize * 4294967295usize
}

pub fn case_negative() -> i64 {
    let x = -9000000000i64;
    x / 7
}
