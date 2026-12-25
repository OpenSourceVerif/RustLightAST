// 021. Types / Conversion / Cast: x as u8, c as u32, b as char, 1.5 as i32
// part: floats

pub fn case_float() -> i32 {
    1.5 as i32 + 3.99f32 as i32
}

pub fn case_saturates() -> u8 {
    1000.0f64 as u8
}
