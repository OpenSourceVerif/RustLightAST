// A reference to an empty slice has to be aligned, wherever it is.
// expect: ub align
pub fn case_small_number() -> u32 {
    unsafe { let _r: &[u16] = std::slice::from_raw_parts(3 as *const u16, 0); }
    1
}

// expect: ub align
pub fn case_before_a_storage() -> u32 {
    let x: [u16; 2] = [1, 2];
    let n: usize = &raw const x as usize;
    unsafe { let _r: &[u16] = std::slice::from_raw_parts((n - 1) as *const u16, 0); }
    1
}

// expect: ub align
pub fn case_mutable() -> u32 {
    let mut x: [u16; 2] = [1, 2];
    let n: usize = &raw mut x as usize;
    unsafe { let _r: &mut [u16] = std::slice::from_raw_parts_mut((n - 1) as *mut u16, 0); }
    1
}

// expect: ub align
pub fn case_array() -> u32 {
    let x: [u16; 2] = [1, 2];
    let n: usize = &raw const x as usize;
    unsafe { let _r: &[u16; 0] = &*((n - 1) as *const [u16; 0]); }
    1
}
