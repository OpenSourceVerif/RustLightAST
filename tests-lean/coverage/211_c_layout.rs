// 211. Unsafe & FFI / FFI / C Layout: #[repr(C)] struct P { x: i32 }

#[repr(C)]
struct P {
    a: u8,
    x: i32,
    b: u8,
}

pub fn case_offsets() -> usize {
    std::mem::size_of::<P>() * 100 + std::mem::offset_of!(P, x) * 10 + std::mem::align_of::<P>()
}

pub fn case_value() -> i32 {
    let p = P { a: 1, x: 5, b: 2 };
    p.x + p.a as i32 + p.b as i32
}
