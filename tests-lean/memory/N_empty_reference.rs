// A reference without bytes from the number of the end of a storage.
// expect: u8 2
pub fn case_shared() -> u8 {
    let mut x: u8 = 1;
    let p: *mut u8 = &raw mut x;
    let n: usize = p as usize;
    unsafe {
        let r: &[u8; 0] = &*((n + 1) as *const [u8; 0]);
        let q: *const u8 = &raw const *r as *const u8;
        *p = 2;
        *q.sub(1)
    }
}

// expect: u8 3
pub fn case_mutable() -> u8 {
    let mut x: u8 = 1;
    let p: *mut u8 = &raw mut x;
    let n: usize = p as usize;
    unsafe {
        let r: &mut [u8; 0] = &mut *((n + 1) as *mut [u8; 0]);
        let q: *mut u8 = &raw mut *r as *mut u8;
        *p = 2;
        *q.sub(1) = 3;
    }
    x
}
