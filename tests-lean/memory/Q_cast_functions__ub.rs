// Calls through function pointers of another type.
use std::mem::{self, transmute, MaybeUninit, ManuallyDrop};

use std::ptr::NonNull;

fn read(r: &u32) -> u32 { *r }

mod one { #[repr(C)] pub struct S { pub x: u32, pub y: u8 } }

mod two { #[repr(C)] pub struct S<T> { pub x: T, pub y: u8 } }

mod three { #[repr(C)] pub struct S { pub x: u32, pub z: u8 } }

// expect: ub null
pub fn case_null_for_a_reference() -> u32 {
    let f: fn(*const u32) -> u32 = unsafe { transmute(read as fn(&u32) -> u32) };
    f(std::ptr::null())
}

// expect: ub align
pub fn case_unaligned_for_a_reference() -> u32 {
    let x = [1u32; 2];
    let f: fn(*const u32) -> u32 = unsafe { transmute(read as fn(&u32) -> u32) };
    f(x.as_ptr().wrapping_byte_add(1))
}

// expect: ub invalid
pub fn case_bad_char_for_a_number() -> u32 {
    fn code(c: char) -> u32 { c as u32 }
    let f: fn(u32) -> u32 = unsafe { transmute(code as fn(char) -> u32) };
    f(0xd800)
}

// expect: ub other
pub fn case_sign_differs() -> u32 {
    fn twice(n: i32) -> i32 { n * 2 }
    let f: fn(u32) -> u32 = unsafe { transmute(twice as fn(i32) -> i32) };
    f(21)
}

// expect: ub other
pub fn case_size_differs() -> u32 {
    fn twice(n: u32) -> u32 { n * 2 }
    let f: fn(u64) -> u32 = unsafe { transmute(twice as fn(u32) -> u32) };
    f(21)
}

// expect: ub other
pub fn case_bool_for_u8() -> u32 {
    fn t(n: u8) -> u32 { n as u32 }
    let f: fn(bool) -> u32 = unsafe { transmute(t as fn(u8) -> u32) };
    f(true)
}

// expect: ub other
pub fn case_too_few() -> u32 {
    fn add(a: u32, b: u32) -> u32 { a + b }
    let f: fn(u32) -> u32 = unsafe { transmute(add as fn(u32, u32) -> u32) };
    f(1)
}

// expect: ub other
pub fn case_too_many() -> u32 {
    fn one(a: u32) -> u32 { a }
    let f: fn(u32, u32) -> u32 = unsafe { transmute(one as fn(u32) -> u32) };
    f(1, 2)
}

// expect: ub other
pub fn case_not_transparent() -> u32 {
    #[derive(Clone, Copy)] struct W(u32);
    fn get(w: W) -> u32 { w.0 }
    let f: fn(u32) -> u32 = unsafe { transmute(get as fn(W) -> u32) };
    f(1)
}

// expect: ub uninit
pub fn case_uninit_for_a_number() -> u32 {
    fn m(p: u32) -> u32 { let _q = p; 1 }
    let g: fn(MaybeUninit<u32>) -> u32 = unsafe { transmute(m as fn(u32) -> u32) };
    g(MaybeUninit::uninit())
}

// expect: ub other
pub fn case_thin_for_a_slice() -> usize {
    fn len(_s: *const [u8]) -> usize { 1 }
    let g: fn(*const u8) -> usize = unsafe { transmute(len as fn(*const [u8]) -> usize) };
    g(&1)
}

// expect: ub alias
pub fn case_two_mutable_references() -> u32 {
    fn both(a: &mut u32, b: &mut u32) -> u32 { *a = 1; *b = 2; *a }
    let f: fn(*mut u32, *mut u32) -> u32 = unsafe { transmute(both as fn(&mut u32, &mut u32) -> u32) };
    let mut x = 0; let p = &raw mut x;
    f(p, p)
}

// expect: ub null
pub fn case_result_is_no_reference() -> u32 {
    fn none() -> *const u32 { std::ptr::null() }
    let f: fn() -> &'static u32 = unsafe { transmute(none as fn() -> *const u32) };
    let _r = f();
    1
}

// expect: ub other
pub fn case_unit_for_a_result() -> u32 {
    fn n() -> u32 { 3 }
    let f: fn() = unsafe { transmute(n as fn() -> u32) };
    f();
    1
}

// expect: ub other
pub fn case_other_names_of_fields() -> u32 {
    fn sum(a: one::S) -> u32 { a.x + a.y as u32 }
    let f: fn(three::S) -> u32 = unsafe { transmute(sum as fn(one::S) -> u32) };
    f(three::S { x: 3, z: 4 })
}

// expect: ub other
pub fn case_same_c_structs() -> u32 {
    #[repr(C)] struct A { x: u32, y: u8 } #[repr(C)] struct B { u: u32, v: u8 }
    fn sum(a: A) -> u32 { a.x + a.y as u32 }
    let f: fn(B) -> u32 = unsafe { transmute(sum as fn(A) -> u32) };
    f(B { u: 3, v: 4 })
}
