// Bytes copied out of a literal.
use std::mem::MaybeUninit;

use std::ptr;

pub fn case_array() -> u64 {
    unsafe {
        let mut x: [u8; 3] = [0; 3];
        ptr::copy_nonoverlapping("abc".as_ptr(), x.as_mut_ptr(), 3);
        x[0] as u64
    }
}

pub fn case_vector() -> u64 {
    unsafe {
        let mut x: Vec<u8> = vec![0; 3];
        ptr::copy(b"abc".as_ptr(), x.as_mut_ptr(), 3);
        x[0] as u64
    }
}

pub fn case_uninit() -> u64 {
    unsafe {
        let mut u: MaybeUninit<[u8; 3]> = MaybeUninit::uninit();
        ptr::copy_nonoverlapping("abc".as_ptr(), u.as_mut_ptr() as *mut u8, 3);
        u.assume_init()[0] as u64
    }
}

pub fn case_one() -> u64 {
    unsafe {
        let mut x: [u8; 3] = [0; 3];
        "abc".as_ptr().add(1).copy_to(x.as_mut_ptr(), 1);
        x[0] as u64 * 1000 + x[1] as u64
    }
}

pub fn case_signed() -> u64 {
    unsafe {
        let mut x: [i8; 3] = [0; 3];
        ptr::copy("abc".as_ptr() as *const i8, x.as_mut_ptr(), 3);
        x[0] as u64
    }
}
