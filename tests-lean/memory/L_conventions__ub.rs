// L. Calls with another calling convention than that of the function

use std::mem;

extern "C" fn foreign(a: u32) -> u32 {
    a + 1
}

fn own(a: u32) -> u32 {
    a + 1
}

// expect: ub other
pub fn case_c_as_rust() -> u32 {
    let f: extern "C" fn(u32) -> u32 = foreign;
    let g = unsafe { mem::transmute::<extern "C" fn(u32) -> u32, fn(u32) -> u32>(f) };
    g(1)
}

// expect: ub other
pub fn case_rust_as_c() -> u32 {
    let f: fn(u32) -> u32 = own;
    let g = unsafe { mem::transmute::<fn(u32) -> u32, extern "C" fn(u32) -> u32>(f) };
    g(1)
}

// expect: ub other
pub fn case_by_address() -> u32 {
    let p = foreign as *const ();
    let g = unsafe { mem::transmute::<*const (), fn(u32) -> u32>(p) };
    g(1)
}
