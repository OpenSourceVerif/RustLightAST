// The place in `addr_of!` is checked like that of `&raw const`, the fields in `offset_of!`
// like those of an expression.

use std::mem::offset_of;
use std::ptr::{addr_of, addr_of_mut};

struct Pair {
    a: u8,
    b: (u32, i32),
}

enum Kind {
    A(u8),
}

// expect: rejected E0596
pub fn case_shared() -> *mut u8 {
    let p = &Pair { a: 1, b: (2, 3) };
    addr_of_mut!(p.a)
}

// expect: rejected E0596
pub fn case_not_mutable() -> *mut u8 {
    let p = Pair { a: 1, b: (2, 3) };
    addr_of_mut!(p.a)
}

// expect: rejected E0745
pub fn case_temporary() -> *const i32 {
    addr_of!(5)
}

// expect: rejected E0133
pub fn case_dereference() -> *const u8 {
    let p = Pair { a: 1, b: (2, 3) };
    let q = &raw const p;
    addr_of!((*q).a)
}

// expect: rejected E0502
pub fn case_borrowed() -> i32 {
    let mut n = 1;
    let r = &n;
    let _p = addr_of_mut!(n);
    *r
}

// expect: rejected E0609
pub fn case_no_field() -> usize {
    offset_of!(Pair, c)
}

// expect: rejected E0609
pub fn case_no_tuple_field() -> usize {
    offset_of!(Pair, b.2)
}

// expect: rejected E0609
pub fn case_through_reference() -> usize {
    offset_of!(&Pair, a)
}

// expect: rejected E0609
pub fn case_integer() -> usize {
    offset_of!(u32, a)
}

// expect: rejected E0425
pub fn case_no_type() -> usize {
    offset_of!(Pear, a)
}

// expect: rejected E0308
pub fn case_type_of_offset() -> u32 {
    offset_of!(Pair, a)
}

// expect: rejected E0658
pub fn case_enum() -> usize {
    offset_of!(Kind, A.0)
}
