// `drop_in_place` gets a `&mut`, so the pointer has to be valid, also for a value without bytes.
use std::ptr;

fn id(x: usize) -> usize { x }

// expect: ub null
pub fn case_null() -> u32 {
    let z: usize = id(0);
    unsafe { ptr::drop_in_place(z as *mut ()); 1 }
}

// expect: ub null
pub fn case_null_empty_slice() -> u32 {
    let z: usize = id(0);
    unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(z as *mut u32, 0)); 1 }
}

// expect: ub align
pub fn case_misaligned() -> u32 {
    let z: usize = id(3);
    unsafe { ptr::drop_in_place(z as *mut [u32; 0]); 1 }
}

// expect: ub null
pub fn case_with_bytes_is_right() -> u32 {
    let z: usize = id(0);
    unsafe { ptr::drop_in_place(z as *mut u32); 1 }
}
