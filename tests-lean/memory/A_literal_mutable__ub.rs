// Writing through a `&mut` or a raw pointer into a literal.
use std::ptr::NonNull;

// expect: ub readonly
pub fn case_reference() -> u64 {
    unsafe {
        let r: &'static [u8; 3] = b"abc";
        let p: *mut [u8; 3] = r.as_ptr() as *mut [u8; 3];
        *(&mut *p) = [1, 2, 3];
        r.as_ptr().read() as u64
    }
}

// expect: ub readonly
pub fn case_element() -> u64 {
    unsafe {
        let r: &'static str = "abc";
        let p: *mut [u8; 3] = r.as_ptr() as *mut [u8; 3];
        let q: &mut [u8; 3] = &mut *p;
        q[1] = 5;
        0
    }
}

// expect: ub readonly
pub fn case_as_mut() -> u64 {
    unsafe {
        let r: &'static [u8] = b"abc";
        let p: *mut [u8; 3] = r.as_ptr() as *mut [u8; 3];
        *NonNull::new_unchecked(p).as_mut() = [1, 2, 3];
        0
    }
}

// expect: ub readonly
pub fn case_raw() -> u64 {
    unsafe {
        let r: &'static [u8] = b"abc";
        let p: *mut [u8; 3] = r.as_ptr() as *mut [u8; 3];
        *p = [1, 2, 3];
        0
    }
}
