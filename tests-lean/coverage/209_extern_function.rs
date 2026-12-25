// 209. Unsafe & FFI / FFI / Extern Function: extern "C" { fn abs(x: i32) -> i32; }

unsafe extern "C" {
    fn abs(x: i32) -> i32;
}

pub fn case_libc() -> i32 {
    unsafe { abs(-5) }
}
