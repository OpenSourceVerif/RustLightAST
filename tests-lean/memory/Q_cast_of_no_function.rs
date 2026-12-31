// A function pointer that leads to no function is moved as it is.
use std::mem;

pub fn case_transmuted_back() -> u64 {
    unsafe {
        let y: u64 = 7;
        let f: fn() = mem::transmute::<*const u64, fn()>(&raw const y);
        let q: *const u64 = mem::transmute::<fn(), *const u64>(f);
        *q
    }
}
