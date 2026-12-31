// The pointer of a `Box` without bytes is a number.
// expect: ub null
pub fn case_offset() -> u8 {
    let p: *mut () = Box::into_raw(Box::new(()));
    unsafe { let _q: *mut u8 = (p as *mut u8).add(1); }
    1
}

// expect: ub null
pub fn case_empty_slice_at_null() -> u8 {
    let p: *mut () = Box::into_raw(Box::new(()));
    unsafe { let _r: &mut [u8] = std::slice::from_raw_parts_mut((p as *mut u8).wrapping_sub(1), 0); }
    1
}

// expect: ub null
pub fn case_empty_array_at_null() -> u8 {
    let p: *mut () = Box::into_raw(Box::new(()));
    unsafe { let _r: &mut [u8; 0] = &mut *((p as *mut u8).wrapping_sub(1) as *mut [u8; 0]); }
    1
}
