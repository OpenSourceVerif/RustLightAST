// A write to a part of a view writes all bytes of the view again: its padding becomes uninitialised.
use std::alloc::{Layout, alloc_zeroed, dealloc};
#[derive(Clone, Copy)]
#[repr(C)]
pub struct S { a: u8, b: u32 }

#[repr(C)]
pub union U { s: S, n: u64 }

pub fn case_field_of_a_union() -> u64 {
    let mut u: U = U { n: 0x0807060504030201 };
    unsafe { u.s.a = 9; u.n }
}

pub fn case_field_through_a_cast() -> u64 {
    let mut x: u64 = 0x0807060504030201;
    let p: *mut S = &raw mut x as *mut S;
    unsafe { (*p).b = 1; }
    x
}

// The padding of another element
pub fn case_element_of_an_array() -> [u32; 4] {
    let mut x: [u32; 4] = [0x01010101; 4];
    let p: *mut [S; 2] = &raw mut x as *mut [S; 2];
    unsafe { (*p)[1].b = 5; }
    x
}

pub fn case_block() -> u8 {
    let l: Layout = Layout::from_size_align(8, 4).unwrap();
    unsafe {
        let p: *mut S = alloc_zeroed(l) as *mut S;
        (*p).a = 1;
        let n: u8 = *(p as *mut u8).add(1);
        dealloc(p as *mut u8, l);
        n
    }
}
