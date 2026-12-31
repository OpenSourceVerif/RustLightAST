// ptr::swap copies bytes, also those between the fields.
use std::ptr;
#[repr(C)]
pub struct S { a: u8, b: u32 }

pub fn case_swap_through_a_cast() -> [u64; 2] {
    let mut x: u64 = 0x0807060504030201;
    let mut y: u64 = 0x1817161514131211;
    unsafe { ptr::swap(&raw mut x as *mut S, &raw mut y as *mut S); }
    [x, y]
}

pub fn case_swap_with_itself() -> u64 {
    let mut x: u64 = 0x0807060504030201;
    let p: *mut S = &raw mut x as *mut S;
    unsafe { p.swap(p); }
    x
}

pub fn case_padding_of_the_type_itself() -> u8 {
    let mut x: S = S { a: 1, b: 2 };
    let mut y: S = S { a: 1, b: 2 };
    unsafe {
        *(&raw mut x as *mut u8).add(1) = 5;
        ptr::swap(&raw mut x, &raw mut y);
        *(&raw mut y as *mut u8).add(1)
    }
}

pub fn case_not_a_value() -> [u64; 2] {
    let mut x: u64 = 0x0100;
    let mut y: u64 = 0;
    unsafe { ptr::swap(&raw mut x as *mut Option<u8>, &raw mut y as *mut Option<u8>); }
    [x, y]
}
