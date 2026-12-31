// Arithmetic with a pointer made from a number at the ends of a storage
// expect: ub bounds
pub fn case_from_inside_to_the_left() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let n: usize = &raw mut x as usize;
    unsafe { let _q: *mut u8 = ((n + 1) as *mut u8).offset(-2); 1 }
}

// expect: ub bounds
pub fn case_from_the_end_to_the_left() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let n: usize = &raw mut x as usize;
    unsafe { let _q: *mut u8 = ((n + 8) as *mut u8).offset(-9); 1 }
}

// expect: ub bounds
pub fn case_no_bytes_to_the_right() -> u32 {
    let mut x: () = ();
    let n: usize = &raw mut x as usize;
    unsafe { let _q: *mut u8 = (n as *mut u8).offset(1); 1 }
}

// expect: ub bounds
pub fn case_no_bytes_read() -> u32 {
    let mut x: () = ();
    let n: usize = &raw mut x as usize;
    unsafe { *(n as *mut u8) as u32 }
}

// expect: ub null
pub fn case_no_bytes_to_the_left() -> u32 {
    let mut x: () = ();
    let n: usize = &raw mut x as usize;
    unsafe { let _q: *mut u8 = (n as *mut u8).offset(-1); 1 }
}

// expect: ub null
pub fn case_from_the_start_to_the_left() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let n: usize = &raw mut x as usize;
    unsafe { let _q: *mut u8 = (n as *mut u8).offset(-1); 1 }
}
