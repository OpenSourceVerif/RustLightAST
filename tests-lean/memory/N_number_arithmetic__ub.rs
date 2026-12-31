// Arithmetic with a pointer made from a number, to a place outside of the storage
// expect: ub null
pub fn case_before_the_start() -> u8 {
    let x: u32 = 1;
    let n: usize = &raw const x as usize;
    unsafe { let _q: *const u8 = (n as *const u8).sub(1); }
    1
}

// expect: ub null
pub fn case_on_from_the_end() -> u8 {
    let x: u32 = 1;
    let n: usize = &raw const x as usize + 4;
    unsafe { let _q: *const u8 = (n as *const u8).add(1); }
    1
}

// expect: ub bounds
pub fn case_past_the_end() -> u8 {
    let x: u32 = 1;
    let n: usize = &raw const x as usize;
    unsafe { let _q: *const u8 = (n as *const u8).add(5); }
    1
}
