// 201. Unsafe & FFI / Unsafe Code / Unsafe Block: unsafe { *p = 1; }
// expect: rejected E0133

pub fn case_outside() -> i32 {
    let x = 0;
    let p = &x as *const i32;
    *p
}
