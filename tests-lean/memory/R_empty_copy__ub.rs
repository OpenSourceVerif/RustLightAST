// Copies of nothing from or to an address that is not aligned.
use std::ptr;

fn id(x: usize) -> usize { x }

// expect: ub align
pub fn case_source() -> u32 {
    let mut y: [u32; 2] = [0; 2];
    unsafe {
        let p: *mut u8 = (&raw mut y as *mut u8).add(1);
        ptr::copy(p as *const u32, &raw mut y as *mut u32, 0);
        1
    }
}

// expect: ub align
pub fn case_target() -> u32 {
    let z: usize = id(3);
    unsafe { ptr::copy(64 as *const u32, z as *mut u32, 0); 1 }
}

// expect: ub align
pub fn case_nonoverlapping() -> u32 {
    let z: usize = id(3);
    unsafe { ptr::copy_nonoverlapping(z as *const u32, 64 as *mut u32, 0); 1 }
}

// expect: ub align
pub fn case_elements_without_bytes() -> u32 {
    let z: usize = id(3);
    unsafe { ptr::copy(z as *const [u32; 0], 64 as *mut [u32; 0], 2); 1 }
}
