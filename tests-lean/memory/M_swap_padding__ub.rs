// `mem::swap` moves the values, so the bytes between the parts are lost.
use std::{mem, ptr};

#[repr(C)]
#[derive(Clone, Copy)]
pub struct P { a: u8, b: u16 }

#[repr(C, align(4))]
pub struct W([u8; 8]);

// expect: ub uninit
pub fn case_mem_swap() -> u8 {
    let mut x: W = W([1, 2, 3, 4, 5, 6, 7, 8]);
    let p: *mut u8 = &raw mut x as *mut u8;
    unsafe { mem::swap(&mut *(p as *mut P), &mut *(p.add(4) as *mut P)); *p.add(1) }
}
