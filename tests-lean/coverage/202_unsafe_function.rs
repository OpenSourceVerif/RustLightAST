// 202. Unsafe & FFI / Unsafe Code / Unsafe Function & Trait: unsafe fn f(), unsafe trait T {}, unsafe impl Send for S {}

unsafe fn read(p: *const i32) -> i32 {
    unsafe { *p }
}

unsafe trait Zeroed {
    fn zero() -> Self;
}

unsafe impl Zeroed for i32 {
    fn zero() -> i32 {
        0
    }
}

struct S(*const i32);
unsafe impl Send for S {}

pub fn case_function() -> i32 {
    let x = 5;
    unsafe { read(&x) + i32::zero() }
}

pub fn case_send() -> i32 {
    let s = S(std::ptr::null());
    std::thread::spawn(move || {
        let s = s;
        s.0.is_null() as i32
    })
    .join()
    .unwrap()
}
