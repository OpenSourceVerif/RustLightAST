// 004. Types / Primitive / Float: f32, f64

pub fn case_f64() -> bool {
    let x = 1.5f64;
    x + x == 3.0
}

pub fn case_f32() -> i32 {
    let x: f32 = 7.75;
    (x * 2.0) as i32
}

pub fn case_nan() -> bool {
    let x = 0.0f64 / 0.0;
    x != x
}
