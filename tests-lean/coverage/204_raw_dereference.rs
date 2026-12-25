// 204. Unsafe & FFI / Raw Pointer Operation / Dereference: unsafe { *p }

pub fn case_heap() -> i32 {
    let p = Box::into_raw(Box::new(5));
    unsafe {
        *p += 1;
        let b = Box::from_raw(p);
        *b
    }
}

pub fn case_field() -> i32 {
    let mut t = (1, 2);
    let p = &raw mut t;
    unsafe {
        (*p).1 = 9;
    }
    t.1
}
