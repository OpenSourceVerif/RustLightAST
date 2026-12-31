// A call through a function pointer that leads to other storage.
use std::mem;

// expect: ub invalid
pub fn case_freed() -> u64 {
    unsafe {
        let p: *mut u64 = Box::into_raw(Box::new(5));
        drop(Box::from_raw(p));
        let f: fn() = mem::transmute::<*mut u64, fn()>(p);
        f();
        1
    }
}

// expect: ub invalid
pub fn case_live() -> u64 {
    unsafe {
        let x: u64 = 5;
        let f: fn() = mem::transmute::<*const u64, fn()>(&raw const x);
        f();
        1
    }
}
