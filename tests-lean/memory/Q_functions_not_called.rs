// A function pointer that is not null and is never called.
use std::mem;

pub fn case_pointer_to_data() -> u32 {
    let x: u64 = 0;
    unsafe {
        let _g: fn(u32) -> u32 = mem::transmute::<*const u64, fn(u32) -> u32>(&raw const x);
        1
    }
}

pub fn case_number() -> u32 {
    let x: usize = 64;
    unsafe {
        let _g: fn(u32) -> u32 = mem::transmute::<usize, fn(u32) -> u32>(x);
        1
    }
}
