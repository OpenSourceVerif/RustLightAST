// The same tricks, done wrong.
use std::mem::{self, MaybeUninit};

use std::ptr;

#[repr(u8)]
#[derive(Clone, Copy, PartialEq)]
enum Op { Nop, Push, Pop }

// expect: ub invalid
pub fn case_enum_from_a_wrong_number() -> u8 {
    let code: u8 = 3;
    let op: Op = unsafe { mem::transmute(code) };
    op as u8
}

// expect: ub dangling
pub fn case_self_reference_on_the_stack() -> i32 {
    struct Own { value: i32, me: *const i32 }
    fn make() -> Own { let mut o: Own = Own { value: 5, me: ptr::null() }; o.me = &raw const o.value; o }
    let o: Own = make();
    unsafe { *o.me + o.value }
}
