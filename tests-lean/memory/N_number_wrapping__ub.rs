// Numbers that leave a storage by `wrapping_add` and are used there.
// expect: ub null
pub fn case_moved_by_wrapping_sub() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let n: usize = &raw mut x as usize;
    unsafe { let _q: *mut u8 = (n as *mut u8).wrapping_sub(1).add(4); 1 }
}

// expect: ub null
pub fn case_smaller_number() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let n: usize = &raw mut x as usize;
    unsafe { let _q: *mut u8 = ((n - 1) as *mut u8).add(4); 1 }
}
