// The value has a reference to the place that it is written to.
// expect: ub alias
pub fn case_assigned() -> i32 {
    let mut a: Option<&'static u8> = None;
    let p: *mut Option<&'static u8> = &raw mut a;
    unsafe { *p = Some(&*(p as *const u8)); }
    5
}

// expect: ub alias
pub fn case_written() -> i32 {
    let mut a: Option<&'static u8> = None;
    let p: *mut Option<&'static u8> = &raw mut a;
    unsafe { p.write(Some(&*(p as *const u8))); }
    5
}

// expect: ub alias
pub fn case_ptr_replace() -> u8 {
    let mut a: Option<&'static u8> = None;
    let p: *mut Option<&'static u8> = &raw mut a;
    unsafe { std::ptr::replace(p, Some(&*(p as *const u8))); }
    5
}

// expect: ub alias
pub fn case_mem_replace() -> u8 {
    let mut a: Option<&'static u8> = None;
    let p: *mut Option<&'static u8> = &raw mut a;
    unsafe { std::mem::replace(&mut *p, Some(&*(p as *const u8))); }
    5
}
