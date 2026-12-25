// 201. Unsafe & FFI / Unsafe Code / Unsafe Block: unsafe { *p = 1; }

pub fn case_write() -> i32 {
    let mut x = 0;
    let p = &mut x as *mut i32;
    unsafe {
        *p = 1;
        *p += 1;
    }
    x
}
