// 025. Expressions & Operations / Literal / Integer & Float: 42, 0xff, 1_000_000, 255u8, 1.5, 2e10f32
// part: floats

pub fn case_float() -> bool {
    1.5 + 0.5 == 2.0 && 2e10f32 > 1e9
}
