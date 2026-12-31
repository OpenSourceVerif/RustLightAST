// A reference to no cells at all: around cells everything is allowed, whatever the length.
use std::cell::Cell;

pub struct Z { a: [Cell<u32>; 0], b: u32 }

// expect: u32 5
pub fn case_write_through() -> u32 {
    let mut x: u32 = 1;
    let p: *mut u32 = &raw mut x;
    unsafe {
        let r: &[Cell<u32>] = std::slice::from_raw_parts(p as *const Cell<u32>, 0);
        *(&raw const *r as *mut u32) = 5;
        *p
    }
}

// expect: u32 5
pub fn case_read_after_a_write() -> u32 {
    let mut x: u32 = 1;
    let p: *mut u32 = &raw mut x;
    unsafe {
        let r: &[Cell<u32>] = std::slice::from_raw_parts(p as *const Cell<u32>, 0);
        *p = 5;
        *(&raw const *r as *const u32)
    }
}

// expect: u32 5
pub fn case_split_at() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let p: *mut u32 = &raw mut x as *mut u32;
    unsafe {
        let r: &[Cell<u32>] = std::slice::from_raw_parts(p as *const Cell<u32>, 1);
        let (_a, b): (&[Cell<u32>], &[Cell<u32>]) = r.split_at(1);
        *(&raw const *b as *mut u32) = 5;
        *p.add(1)
    }
}

// expect: u32 5
pub fn case_empty_array() -> u32 {
    let mut x: u32 = 1;
    let p: *mut u32 = &raw mut x;
    unsafe {
        let r: &[Cell<u32>; 0] = &*(p as *const [Cell<u32>; 0]);
        *(&raw const *r as *mut u32) = 5;
        *p
    }
}

// expect: u32 5
pub fn case_mutable_slice() -> u32 {
    let mut x: u32 = 1;
    let p: *mut u32 = &raw mut x;
    unsafe {
        let r: &mut [Cell<u32>] = std::slice::from_raw_parts_mut(p as *mut Cell<u32>, 0);
        let q: *mut u32 = &raw mut *r as *mut u32;
        *p = 5;
        *q
    }
}

// expect: u32 5
pub fn case_struct() -> u32 {
    let mut x: [u32; 2] = [1, 2];
    let p: *mut u32 = &raw mut x as *mut u32;
    unsafe {
        let r: &Z = &*(p as *const Z);
        *(&raw const *r as *mut u32).add(1) = 5;
        *p.add(1)
    }
}
