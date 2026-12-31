// Arrays that were read from a literal are arrays like any others.
use std::mem;

use std::ptr;

pub fn case_clone() -> u64 {
    let s: &[u8; 3] = b"abc";
    let mut x: [u8; 3] = s.clone();
    x[0] = 9;
    x[0] as u64
}

pub fn case_read() -> u64 {
    unsafe {
        let mut x: [u8; 3] = ptr::read(b"abc");
        x[0] = 9;
        x[0] as u64
    }
}

pub fn case_read_method() -> u64 {
    unsafe {
        let mut x: [u8; 3] = ("abc".as_ptr() as *const [u8; 3]).read_unaligned();
        let r: &mut u8 = &mut x[1];
        *r = 5;
        x[1] as u64
    }
}

pub fn case_raw_write() -> u64 {
    unsafe {
        let mut x: [u8; 3] = ptr::read(b"abc");
        let p: *mut u8 = &raw mut x as *mut u8;
        *p = 9;
        x[0] as u64
    }
}

pub fn case_swap() -> u64 {
    unsafe {
        let mut x: [u8; 3] = ptr::read(b"abc");
        let mut y: [u8; 3] = [1, 2, 3];
        ptr::swap(&raw mut x[0], &raw mut y[0]);
        x[0] as u64 * 1000 + y[0] as u64
    }
}

pub fn case_transmute_copy() -> u64 {
    unsafe {
        let mut x: [u8; 3] = mem::transmute_copy::<[u8; 3], [u8; 3]>(b"abc");
        x[0] = 9;
        x[0] as u64
    }
}

pub fn case_copy() -> u64 {
    let mut x: [u8; 3] = *b"abc";
    x[0] = 9;
    x[0] as u64
}
