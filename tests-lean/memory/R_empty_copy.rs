// Copies of nothing, from and to any aligned address.
use std::ptr;

fn id(x: usize) -> usize { x }

pub fn case_null_is_right() -> u32 {
    let z: usize = id(0);
    unsafe { ptr::copy(z as *const u32, 64 as *mut u32, 0); 1 }
}

pub fn case_write_bytes_is_right() -> u32 {
    let z: usize = id(3);
    unsafe { ptr::write_bytes(z as *mut u32, 1, 0); 1 }
}
