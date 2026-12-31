// `ptr::swap` and `slice::swap` swap all bytes, those between the parts, too.
use std::{mem, ptr};

#[repr(C)]
#[derive(Clone, Copy)]
pub struct P { a: u8, b: u16 }

#[repr(C, align(4))]
pub struct W([u8; 8]);

// expect: u8 7
pub fn case_mem_swap_fields() -> u8 {
    let mut x: W = W([1, 2, 3, 4, 5, 6, 7, 8]);
    let p: *mut u8 = &raw mut x as *mut u8;
    unsafe { mem::swap(&mut *(p as *mut P), &mut *(p.add(4) as *mut P)); *p.add(2) }
}

// expect: u8 6
pub fn case_slice_swap() -> u8 {
    let mut x: W = W([1, 2, 3, 4, 5, 6, 7, 8]);
    let p: *mut u8 = &raw mut x as *mut u8;
    unsafe { let s: &mut [P] = std::slice::from_raw_parts_mut(p as *mut P, 2); s.swap(0, 1); *p.add(1) }
}

// expect: u8 6
pub fn case_ptr_swap() -> u8 {
    let mut x: W = W([1, 2, 3, 4, 5, 6, 7, 8]);
    let p: *mut u8 = &raw mut x as *mut u8;
    unsafe { ptr::swap(p as *mut P, p.add(4) as *mut P); *p.add(1) }
}
