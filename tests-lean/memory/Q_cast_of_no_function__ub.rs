// A cast of a function pointer looks for the function.
use std::mem;

use std::ptr;

// expect: ub null
pub fn case_number() -> u64 {
    unsafe {
        let f: fn() = mem::transmute::<usize, fn()>(8);
        f as usize as u64
    }
}

// expect: ub invalid
pub fn case_data() -> u64 {
    unsafe {
        let y: u64 = 7;
        let f: fn() = mem::transmute::<*const u64, fn()>(&raw const y);
        let q: *const u64 = f as *const u64;
        *q
    }
}

// expect: ub invalid
pub fn case_to_unsafe() -> u64 {
    unsafe {
        let y: u64 = 7;
        let f: fn() = mem::transmute::<*const u64, fn()>(&raw const y);
        let _g: unsafe fn() = f;
        1
    }
}

// expect: ub null
pub fn case_compared() -> u64 {
    unsafe {
        let f: fn() = mem::transmute::<usize, fn()>(8);
        ptr::fn_addr_eq(f, f) as u64
    }
}
