// 206. Unsafe & FFI / Unsafe Operation / Union Field Access: unsafe { u.i }

#[repr(C)]
union U {
    i: u32,
    f: f32,
}

pub fn case_float_bits() -> bool {
    let mut u = U { f: 1.0 };
    let one = unsafe { u.i };
    u.i = 0x40000000;
    one == 0x3f800000 && unsafe { u.f } == 2.0
}
