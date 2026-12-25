// 025. Expressions & Operations / Literal / Integer & Float: 42, 0xff, 1_000_000, 255u8, 1.5, 2e10f32

pub fn case_radix() -> i32 {
    42 + 0xff + 0o17 + 0b101
}

pub fn case_underscore() -> u32 {
    1_000_000
}

pub fn case_suffix() -> u8 {
    255u8
}

pub fn case_default_i32() -> i32 {
    let x = 5;
    x
}
