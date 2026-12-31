// `ptr::swap` and `slice::swap` move bytes, and do not look at the references in them.

use std::mem;
use std::ptr;

pub fn case_ptr_swap() -> u64 {
    unsafe {
        let mut n = 1u32;
        let p = &raw mut n;
        let mut x = &*p;
        *p = 2;
        let k = 1u32;
        let mut y = &k;
        ptr::swap(&raw mut x, &raw mut y);
        1
    }
}

pub fn case_slice_swap() -> u64 {
    unsafe {
        let mut n = 1u32;
        let p = &raw mut n;
        let k = 1u32;
        let mut x = [&*p, &k];
        *p = 2;
        x.swap(0, 1);
        1
    }
}

pub fn case_shared() -> u32 {
    let mut n = 1u32;
    let k = 2u32;
    let p = &raw mut n;
    let mut a = unsafe { &*p };
    let mut b = &k;
    mem::swap(&mut a, &mut b);
    unsafe {
        *p = 5;
    }
    1
}
