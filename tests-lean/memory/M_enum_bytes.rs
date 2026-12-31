// The bytes of a field are lost when a write to the tag makes the value another variant.
use std::mem::MaybeUninit;

pub enum E { A, B, C(u8) }

pub fn case_field_stays() -> u8 {
    let mut x: E = E::C(3);
    let p: *mut u8 = &raw mut x as *mut u8;
    unsafe { *p = 0; *p.add(1) }
}

pub fn case_tag_changed_and_back() -> u8 {
    let mut x: E = E::C(3);
    let p: *mut u8 = &raw mut x as *mut u8;
    unsafe { *p = 0; *p = 2; }
    match x { E::C(n) => n, _ => 99 }
}

// Field by field in the wrong order: first the field, then the tag
pub fn case_built_from_the_back() -> u32 {
    let mut x: Option<u32> = None;
    let p: *mut u32 = &raw mut x as *mut u32;
    unsafe { *p.add(1) = 5; *p = 1; }
    x.unwrap()
}

pub fn case_filled_with_zeros() -> u8 {
    let mut x: E = E::C(3);
    unsafe { (&raw mut x).write_bytes(0, 1); *(&raw const x as *const u8).add(1) }
}

pub fn case_copy_as_bytes() -> u8 {
    let from: [u8; 2] = [0, 7];
    let mut x: E = E::C(3);
    unsafe { std::ptr::copy_nonoverlapping(&raw const from as *const u8, &raw mut x as *mut u8, 2); *(&raw const x as *const u8).add(1) }
}
