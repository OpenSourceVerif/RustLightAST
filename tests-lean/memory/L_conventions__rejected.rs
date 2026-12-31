// L. The calling convention belongs to the type

extern "C" fn foreign(a: u32) -> u32 {
    a + 1
}

extern "system" fn system(a: u32) -> u32 {
    a + 1
}

fn own(a: u32) -> u32 {
    a + 1
}

fn call<F: Fn(u32) -> u32>(f: F) -> u32 {
    f(1)
}

// expect: rejected E0308
pub fn case_c_as_rust() -> u32 {
    let f: fn(u32) -> u32 = foreign;
    f(1)
}

// expect: rejected E0308
pub fn case_rust_as_c() -> u32 {
    let f: extern "C" fn(u32) -> u32 = own;
    f(1)
}

// expect: rejected E0308
pub fn case_system_as_c() -> u32 {
    let f: extern "C" fn(u32) -> u32 = system;
    f(1)
}

// expect: rejected E0308
pub fn case_closure() -> u32 {
    let f: extern "C" fn(u32) -> u32 = |x| x + 1;
    f(1)
}

// expect: rejected E0277
pub fn case_no_fn() -> u32 {
    call(foreign)
}

// expect: rejected E0277
pub fn case_no_fn_pointer() -> u32 {
    let p: extern "C" fn(u32) -> u32 = foreign;
    call(p)
}
