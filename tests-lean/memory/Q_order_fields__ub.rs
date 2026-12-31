// A struct with two wrong fields: the one that comes first in the memory is reported.
use std::mem::MaybeUninit;

pub struct V { a: char, b: &'static u16, c: u64 }

// expect: ub null
pub fn case_null_before_uninit() -> u32 {
    let mut x: [MaybeUninit<u64>; 3] = [MaybeUninit::uninit(); 3];
    x[0] = MaybeUninit::new(0);
    unsafe { let _v: V = std::ptr::read(&raw const x as *const V); }
    1
}
