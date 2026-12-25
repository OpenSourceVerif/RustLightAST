// 205. Unsafe & FFI / Raw Pointer Operation / Pointer Arithmetic: p.add(1), p.offset(-1)

pub fn case_array() -> i32 {
    let a = [1, 2, 3];
    let p = a.as_ptr();
    unsafe {
        let q = p.add(2);
        *q * 100 + *q.offset(-1) * 10 + q.offset_from(p) as i32
    }
}
