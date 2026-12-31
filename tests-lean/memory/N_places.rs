// Places behind raw pointers: naming one is no access.
use std::ptr;

use std::mem;

#[repr(C)]
struct Head { a: u32, b: u32, c: [u16; 4] }

#[repr(C)]
#[derive(Clone, Copy)]
struct Pair { x: u16, y: u32 }

pub fn case_name_a_freed_box() -> u32 {
    let p = { let b = Box::new(7u32); &raw const *b };
    unsafe { let _ = *p; match *p { _ => 3 } }
}

pub fn case_address_of_a_freed_box() -> bool {
    let b = Box::new(7u32); let p = &raw const *b; drop(b);
    unsafe { &raw const *p == p }
}

pub fn case_first_field_of_null() -> usize {
    let p: *const Head = ptr::null();
    unsafe { &raw const (*p).a as usize }
}

pub fn case_first_field_of_freed() -> bool {
    let b = Box::new(Head { a: 1, b: 2, c: [3; 4] }); let p = &raw const *b; drop(b);
    unsafe { (&raw const (*p).a).addr() == p.addr() }
}

pub fn case_part_of_a_struct() -> u32 {
    let a = [1u32, 2];
    let p = (&raw const a) as *const Head;
    unsafe { (*p).a * 10 + (*p).b }
}

pub fn case_end_of_a_partial_struct() -> usize {
    let a = [1u32, 2];
    let p = (&raw const a) as *const Head;
    unsafe { (&raw const (*p).c).addr() - p.addr() }
}

pub fn case_reference_to_a_field_of_a_partial_struct() -> u32 {
    let a = [1u32, 2];
    let p = (&raw const a) as *const Head;
    unsafe { let r = &(*p).b; *r }
}

pub fn case_write_to_a_part() -> u32 {
    let mut a = [1u32, 2];
    let p = (&raw mut a) as *mut Head;
    unsafe { (*p).b = 9; (*p).a += 1; }
    a[0] * 10 + a[1]
}

pub fn case_elements_of_a_long_array() -> u16 {
    let a = [1u16, 2, 3];
    let p = (&raw const a) as *const [u16; 8];
    unsafe { (*p)[0] + (*p)[2] }
}

// expect: panic
pub fn case_index_outside_of_the_type() -> u16 {
    let a = [1u16, 2, 3];
    let p = (&raw const a) as *const [u16; 8];
    let i = a.len() + 5;
    unsafe { (*p)[i] }
}

pub fn case_slice_longer_than_its_memory() -> usize {
    let a = [1u16, 2, 3];
    let p = ptr::slice_from_raw_parts(a.as_ptr(), 9);
    unsafe { p.len() + (*p)[1] as usize }
}

pub fn case_wild_part_of_a_tuple() -> u32 {
    let a = [5u32, 6];
    let p = (&raw const a) as *const (u32, u32, u32);
    unsafe { let (x, y, _) = *p; x * 10 + y }
}

pub fn case_wild_of_an_invalid_bool() -> u8 {
    let v = 7u8; let p = (&raw const v) as *const bool;
    unsafe { let _ = *p; match *p { _ => 4 } }
}

pub fn case_unaligned_field_address() -> usize {
    let a = [0u32; 4];
    let p = ((&raw const a) as *const u8).wrapping_add(1) as *const Pair;
    unsafe { (&raw const (*p).y).addr() - a.as_ptr().addr() }
}

pub fn case_unit_at_null() -> u32 {
    let p: *mut () = ptr::null_mut();
    unsafe { *p = (); let _u = *p; p.write(()); p.read(); }
    1
}

pub fn case_named_address() -> usize {
    let p = 0x40 as *const Pair;
    unsafe { let _ = *p; (&raw const (*p)).addr() + (&raw const (*p).x).addr() }
}

pub fn case_huge_slice_named() -> usize {
    unsafe { let s: *const [u8] = mem::transmute((1usize, usize::MAX)); let _ = *s; (&raw const *s).len() }
}
