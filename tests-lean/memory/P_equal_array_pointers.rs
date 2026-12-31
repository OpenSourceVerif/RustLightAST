// Pointers to arrays are equal if their addresses are, also to an element of a slice.
use std::ptr;

pub fn case_equal() -> u64 {
    unsafe {
        let mut x: [u8; 6] = [1, 2, 3, 4, 5, 6];
        let q: *mut [u8; 2] = x.as_mut_ptr() as *mut [u8; 2];
        let s: &mut [[u8; 2]] = std::slice::from_raw_parts_mut(q, 3);
        let r: *mut [u8; 2] = &raw mut s[0];
        (r == q) as u64
    }
}

pub fn case_less() -> u64 {
    unsafe {
        let mut x: [u8; 6] = [1, 2, 3, 4, 5, 6];
        let q: *mut [u8; 2] = x.as_mut_ptr() as *mut [u8; 2];
        let s: *mut [[u8; 2]; 3] = q as *mut [[u8; 2]; 3];
        let r: *mut [u8; 2] = &raw mut (*s)[0];
        (r < q) as u64
    }
}

pub fn case_ptr_eq() -> u64 {
    unsafe {
        let mut x: [u16; 4] = [1, 2, 3, 4];
        let q: *mut [u16; 2] = x.as_mut_ptr() as *mut [u16; 2];
        let s: &[[u16; 2]] = std::slice::from_raw_parts(q, 2);
        ptr::eq(s.first().unwrap(), q) as u64
    }
}

pub fn case_as_bytes() -> u64 {
    unsafe {
        let mut x: [u8; 6] = [1, 2, 3, 4, 5, 6];
        let q: *mut [u8; 2] = x.as_mut_ptr() as *mut [u8; 2];
        let s: &mut [[u8; 2]] = std::slice::from_raw_parts_mut(q, 3);
        let r: *mut [u8; 2] = &raw mut s[0];
        (r as *mut u8 == q as *mut u8) as u64
    }
}

pub fn case_no_view() -> u64 {
    let mut x: [[u8; 2]; 3] = [[1, 2], [3, 4], [5, 6]];
    let q: *mut [u8; 2] = x.as_mut_ptr();
    let s: &mut [[u8; 2]] = &mut x;
    let r: *mut [u8; 2] = &raw mut s[0];
    (r == q) as u64
}
