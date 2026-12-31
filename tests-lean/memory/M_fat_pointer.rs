// The two halves of a pointer to a slice
use std::mem::{transmute, transmute_copy};

pub fn case_address_read_alone() -> u32 {
    let a: [u32; 2] = [1, 2];
    let s: &[u32] = &a;
    unsafe {
        let p: *const u32 = transmute_copy::<&[u32], *const u32>(&s);
        *p.add(1)
    }
}

pub fn case_first_word() -> u32 {
    let a: [u32; 2] = [1, 2];
    let s: *const [u32] = &raw const a as *const [u32];
    unsafe { **(&raw const s as *const *const u32) }
}

pub fn case_length_written() -> usize {
    let a: [u32; 3] = [1, 2, 3];
    let mut s: *const [u32] = &raw const a as *const [u32];
    unsafe {
        *(&raw mut s as *mut usize).add(1) = 2;
        (*s)[1] as usize * 10 + s.len()
    }
}

pub fn case_slice_length_written() -> usize {
    let a: [u32; 3] = [1, 2, 3];
    let mut s: &[u32] = &a;
    unsafe { *(&raw mut s as *mut usize).add(1) = 2; }
    s.len() * 10 + s[0] as usize
}

pub fn case_from_a_pair() -> usize {
    let a: [u32; 3] = [1, 2, 3];
    unsafe {
        let s: &[u32] = transmute::<(*const u32, usize), &[u32]>((&raw const a as *const u32, 2));
        s.len() * 10 + s[1] as usize
    }
}
