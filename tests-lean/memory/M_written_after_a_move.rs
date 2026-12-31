// A raw pointer writes parts of a storage that a value was moved out of.
use std::ptr;

#[repr(C)]
pub struct S {
    a: u8,
    b: u32,
}

pub fn case_field() -> u64 {
    unsafe {
        let mut x: S = S { a: 1, b: 2 };
        let p: *mut S = &raw mut x;
        let y: S = x;
        (*p).b = 5;
        y.b as u64
    }
}

pub fn case_field_and_back() -> u64 {
    unsafe {
        let mut x: S = S { a: 1, b: 2 };
        let p: *mut S = &raw mut x;
        drop(x);
        (*p).b = 5;
        (*p).b as u64
    }
}

pub fn case_raw_place() -> u64 {
    unsafe {
        let mut x: S = S { a: 1, b: 2 };
        let p: *mut S = &raw mut x;
        let _y: S = x;
        let q: *mut u32 = &raw mut (*p).b;
        q.write(5);
        *q as u64
    }
}

pub fn case_whole_reference() -> u64 {
    unsafe {
        let mut x: S = S { a: 1, b: 2 };
        let p: *mut S = &raw mut x;
        let _y: S = x;
        let r: &mut S = &mut *p;
        r.b = 5;
        r.b as u64
    }
}

pub fn case_byte() -> u64 {
    unsafe {
        let mut x: S = S { a: 1, b: 2 };
        let p: *mut S = &raw mut x;
        let y: S = x;
        *(p as *mut u8).add(4) = 5;
        y.b as u64
    }
}

pub fn case_whole() -> u64 {
    unsafe {
        let mut x: S = S { a: 1, b: 2 };
        let p: *mut S = &raw mut x;
        let _y: S = x;
        *p = S { a: 3, b: 4 };
        ptr::read(p).b as u64
    }
}
