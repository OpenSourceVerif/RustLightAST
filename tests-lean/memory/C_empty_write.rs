// Something without bytes is written to a place that may not be written.
static X: u32 = 1;

// expect: u32 1
pub fn case_deref() -> u32 {
    unsafe { *((&raw const X).cast_mut() as *mut [u8; 0]) = []; }
    X
}

// expect: u32 1
pub fn case_write() -> u32 {
    unsafe { ((&raw const X).cast_mut() as *mut ()).write(()); }
    X
}

// expect: u32 1
pub fn case_element() -> u32 {
    unsafe {
        let r: &mut [[u8; 0]] = std::slice::from_raw_parts_mut((&raw const X).cast_mut() as *mut [u8; 0], 2);
        r[1] = [];
    }
    X
}
