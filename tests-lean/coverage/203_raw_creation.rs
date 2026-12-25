// 203. Unsafe & FFI / Raw Pointer Operation / Creation: &raw const x, &x as *const i32, std::ptr::null()

pub fn case_creation() -> bool {
    let mut x = 5;
    let p = &raw const x;
    let q = &x as *const i32;
    let r = &raw mut x;
    let n: *const i32 = std::ptr::null();
    p == q && r as *const i32 == p && n.is_null()
}
