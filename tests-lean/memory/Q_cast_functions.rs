// Calls through function pointers of another type, where the arguments are passed in the same way.
use std::mem::{self, transmute, MaybeUninit, ManuallyDrop};

use std::ptr::NonNull;

fn read(r: &u32) -> u32 { *r }

fn set(p: &mut u32, n: u32) { *p = n; }

fn give(p: *mut u32) -> &'static mut u32 { unsafe { &mut *p } }

mod one { #[repr(C)] pub struct S { pub x: u32, pub y: u8 } }

mod two { #[repr(C)] pub struct S<T> { pub x: T, pub y: u8 } }

mod three { #[repr(C)] pub struct S { pub x: u32, pub z: u8 } }

pub fn case_pointer_for_a_reference() -> u32 {
    let x = 5u32;
    let f: fn(*const u32) -> u32 = unsafe { transmute(read as fn(&u32) -> u32) };
    f(&x)
}

pub fn case_writes_through() -> u32 {
    let mut x = 5u32;
    let f: fn(*mut u32, u32) = unsafe { transmute(set as fn(&mut u32, u32)) };
    f(&raw mut x, 8);
    x
}

pub fn case_char_for_a_number() -> u32 {
    fn code(c: char) -> u32 { c as u32 }
    let f: fn(u32) -> char = unsafe { transmute(code as fn(char) -> u32) };
    f(0x41) as u32
}

pub fn case_usize_and_u64() -> u64 {
    fn twice(n: usize) -> usize { n * 2 }
    let f: fn(u64) -> u64 = unsafe { transmute(twice as fn(usize) -> usize) };
    f(21)
}

pub fn case_transparent() -> u32 {
    #[repr(transparent)] #[derive(Clone, Copy)] struct W(u32, ());
    fn get(w: W) -> W { W(w.0 + 1, ()) }
    let f: fn(u32) -> u32 = unsafe { transmute(get as fn(W) -> W) };
    f(1)
}

pub fn case_option_of_a_reference() -> bool {
    fn none(p: *const u32) -> bool { p.is_null() }
    let f: fn(Option<&u32>) -> bool = unsafe { transmute(none as fn(*const u32) -> bool) };
    f(None) && !f(Some(&3))
}

pub fn case_box_for_a_pointer() -> u32 {
    fn take(b: Box<u32>) -> u32 { *b }
    let f: fn(*mut u32) -> u32 = unsafe { transmute(take as fn(Box<u32>) -> u32) };
    f(Box::into_raw(Box::new(7)))
}

pub fn case_non_null_and_wrappers() -> u32 {
    fn take(p: NonNull<u32>) -> u32 { unsafe { *p.as_ptr() } }
    let mut x = 3u32;
    let f: fn(&mut u32) -> u32 = unsafe { transmute(take as fn(NonNull<u32>) -> u32) };
    fn m(p: MaybeUninit<u32>) -> ManuallyDrop<u32> { unsafe { ManuallyDrop::new(p.assume_init()) } }
    let g: fn(u32) -> u32 = unsafe { transmute(m as fn(MaybeUninit<u32>) -> ManuallyDrop<u32>) };
    f(&mut x) + g(4)
}

pub fn case_slices() -> usize {
    fn len(s: &[u8]) -> usize { s.len() }
    let f: fn(&str) -> usize = unsafe { transmute(len as fn(&[u8]) -> usize) };
    let g: fn(*const [u8]) -> usize = unsafe { transmute(len as fn(&[u8]) -> usize) };
    f("abc") + g(&[1u8, 2] as &[u8] as *const [u8])
}

pub fn case_result_is_a_reference() -> u32 {
    let mut x = 3u32;
    let f: fn(*mut u32) -> *mut u32 = unsafe { transmute(give as fn(*mut u32) -> &'static mut u32) };
    let p = f(&raw mut x);
    unsafe { *p += 1; }
    x
}

pub fn case_c_structs_of_one_name() -> u32 {
    fn sum(a: one::S) -> u32 { a.x + a.y as u32 }
    let f: fn(two::S<u32>) -> u32 = unsafe { transmute(sum as fn(one::S) -> u32) };
    f(two::S { x: 3, y: 4 })
}

pub fn case_functions_for_functions() -> u32 {
    fn id(n: u32) -> u32 { n }
    fn call(f: fn(u32) -> u32) -> u32 { f(4) }
    let g: fn(fn()) -> u32 = unsafe { transmute(call as fn(fn(u32) -> u32) -> u32) };
    g(unsafe { transmute(id as fn(u32) -> u32) })
}

pub fn case_empty_structs() -> u32 {
    struct Z; fn z(_a: Z, _b: (), n: u32) -> u32 { n }
    let f: fn((), Z, u32) -> u32 = unsafe { transmute(z as fn(Z, (), u32) -> u32) };
    f((), Z, 9) + mem::size_of::<Z>() as u32
}
