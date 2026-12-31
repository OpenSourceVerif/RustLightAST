// `drop_in_place` of values without bytes.
use std::ptr;

fn id(x: usize) -> usize { x }

pub fn case_aligned_number() -> u32 {
    let z: usize = id(4);
    unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(z as *mut u32, 0)); 1 }
}
