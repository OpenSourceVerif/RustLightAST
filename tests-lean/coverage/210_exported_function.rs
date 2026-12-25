// 210. Unsafe & FFI / FFI / Exported Function: #[no_mangle] pub extern "C" fn f()

#[unsafe(no_mangle)]
pub extern "C" fn rustlight_exported(x: i32) -> i32 {
    x + 1
}

pub fn case_call_and_pointer() -> i32 {
    let f: extern "C" fn(i32) -> i32 = rustlight_exported;
    f(1) * 10 + rustlight_exported(2)
}
