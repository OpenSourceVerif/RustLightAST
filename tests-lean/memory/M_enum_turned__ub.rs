// A write of bytes gives an enum another variant; what a pointer may do with each byte stays as it was.
#[repr(u8)]
pub enum F { A(u8, u16), B(u16, u8) }

// expect: ub alias
pub fn case_missed_write() -> u16 {
    let mut x: F = F::A(1, 2);
    let p: *mut F = &raw mut x;
    unsafe {
        let r: &mut F = &mut *p;
        let q: *mut u8 = &raw mut *r as *mut u8;
        *(p as *mut u16).add(1) = 9;
        *(p as *mut u8) = 1;
        *(q.add(2) as *mut u16)
    }
}

// expect: ub alias
pub fn case_missed_shared() -> u16 {
    let mut x: F = F::A(1, 2);
    let p: *mut F = &raw mut x;
    unsafe {
        let q: *const u16 = match &*p { F::A(_, b) => b, F::B(a, _) => a };
        *(p as *mut u16).add(1) = 9;
        *(p as *mut u8) = 1;
        *q
    }
}
