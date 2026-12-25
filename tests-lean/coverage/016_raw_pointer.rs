// 016. Types / Reference & Pointer / Raw Pointer: *const T, *mut T

pub fn case_const() -> i32 {
    let x = 5;
    let p: *const i32 = &x;
    unsafe { *p }
}

pub fn case_mut() -> i32 {
    let mut x = 5;
    let p: *mut i32 = &mut x;
    unsafe {
        *p = 6;
    }
    x
}
