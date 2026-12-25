// 021. Types / Conversion / Cast: x as u8, c as u32, b as char, 1.5 as i32

pub fn case_truncate() -> u8 {
    300i32 as u8
}

pub fn case_sign() -> i8 {
    200u8 as i8
}

pub fn case_extend() -> i64 {
    -1i8 as i64
}

pub fn case_bool() -> u8 {
    true as u8
}
