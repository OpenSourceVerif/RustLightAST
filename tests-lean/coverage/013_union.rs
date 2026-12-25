// 013. Types / Compound / Union: union U { i: i32, f: f32 }

union U {
    i: u32,
    b: [u8; 4],
}

pub fn case_read_as_bytes() -> u8 {
    let u = U { i: 0x01020304 };
    unsafe { u.b[0].max(u.b[3]) }
}
