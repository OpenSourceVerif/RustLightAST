// Places behind raw pointers that are read, written, or borrowed where nothing is.
use std::ptr;

fn null() -> *const u32 { ptr::null() }

use std::mem;

#[repr(C)]
struct Head { a: u32, b: u32, c: [u16; 4] }

#[repr(C)]
#[derive(Clone, Copy)]
struct Pair { x: u16, y: u32 }

struct String2 { n: usize }

impl String2 { fn empty(&self) -> bool { self.n == 0 } }

// expect: ub null
pub fn case_second_field_of_null() -> usize {
    let p: *const Head = ptr::null();
    unsafe { &raw const (*p).b as usize }
}

// expect: ub dangling
pub fn case_second_field_of_freed() -> usize {
    let b = Box::new(Head { a: 1, b: 2, c: [3; 4] }); let p = &raw const *b; drop(b);
    unsafe { (&raw const (*p).b).addr() }
}

// expect: ub bounds
pub fn case_read_behind_a_partial_struct() -> u16 {
    let a = [1u32, 2];
    let p = (&raw const a) as *const Head;
    unsafe { (*p).c[0] }
}

// expect: ub bounds
pub fn case_name_far_behind() -> usize {
    let a = [1u32, 2];
    let p = (&raw const a) as *const Head;
    unsafe { (&raw const (*p).c[1]).addr() }
}

// expect: ub bounds
pub fn case_reference_to_a_partial_struct() -> u32 {
    let a = [1u32, 2];
    let p = (&raw const a) as *const Head;
    unsafe { let r = &*p; r.a }
}

// expect: ub bounds
pub fn case_element_outside_of_a_long_array() -> u16 {
    let a = [1u16, 2, 3];
    let p = (&raw const a) as *const [u16; 8];
    unsafe { (*p)[3] }
}

// expect: ub invalid
pub fn case_bound_invalid_bool() -> u8 {
    let v = 7u8; let p = (&raw const v) as *const bool;
    unsafe { let _x = *p; 4 }
}

// expect: ub align
pub fn case_unaligned_field_read() -> u32 {
    let a = [0u32; 4];
    let p = ((&raw const a) as *const u8).wrapping_add(1) as *const Pair;
    unsafe { (*p).y }
}

// expect: ub dangling
pub fn case_dangling_reference_named() -> u32 {
    let b = Box::new(3u32); let p = Box::into_raw(b);
    let r: &u32 = unsafe { &*p };
    unsafe { drop(Box::from_raw(p)); let _ = *r; }
    5
}

// expect: ub dangling
pub fn case_dangling_reference_read() -> u32 {
    let b = Box::new(3u32); let p = Box::into_raw(b);
    let r: &u32 = unsafe { &*p };
    unsafe { drop(Box::from_raw(p)); *r }
}

// expect: ub null
pub fn case_reference_to_null_unit() -> u32 {
    let p: *const () = ptr::null();
    unsafe { let _r = &*p; 1 }
}

// expect: ub null
pub fn case_write_null() -> u32 {
    let p: *mut u32 = ptr::null_mut();
    unsafe { *p = 3; }
    1
}

// expect: ub null
pub fn case_add_assign_null() -> u32 {
    let p: *mut u32 = ptr::null_mut();
    unsafe { *p += 3; }
    1
}

// expect: ub null
pub fn case_copy_from_null() -> u32 {
    let p = null(); let mut x = 0u32;
    unsafe { ptr::copy_nonoverlapping(p, &mut x, 1); }
    x
}

// expect: ub null
pub fn case_slice_from_null() -> usize {
    let p = null();
    unsafe { std::slice::from_raw_parts(p, 0).len() }
}

// expect: ub null
pub fn case_method_on_null() -> bool {
    let p: *const String2 = ptr::null();
    unsafe { (*p).empty() }
}
