// Any byte of a pointer can be read as a number.

use std::ptr;

#[derive(Clone, Copy)]
pub struct S(u8);

pub fn case_byte() -> u64 {
    unsafe {
        let k = 1u32;
        let x = &k;
        let v: u8 = *(&raw const x as *const u8).add(4);
        v as u64 & 0
    }
}

pub fn case_last_byte() -> u64 {
    unsafe {
        let k = 1u32;
        let x = &raw const k;
        let v: u8 = ptr::read((&raw const x as *const u8).add(7));
        v as u64
    }
}

pub fn case_u16() -> u64 {
    unsafe {
        let k = 1u32;
        let x = &k;
        let v: u16 = *(&raw const x as *const u16).add(1);
        v as u64 & 0
    }
}

pub fn case_array() -> u64 {
    unsafe {
        let k = 1u32;
        let x = &k;
        let v: [u8; 3] = *((&raw const x as *const u8).add(2) as *const [u8; 3]);
        v[1] as u64 & 0
    }
}

pub fn case_struct() -> u64 {
    unsafe {
        let k = 1u32;
        let x = &k;
        let v: S = *((&raw const x as *const u8).add(4) as *const S);
        v.0 as u64 & 0
    }
}

pub fn case_backwards() -> u64 {
    unsafe {
        let k = 1u32;
        let x = &k;
        let mut h = 0;
        for i in 0..8 {
            h ^= *(&raw const x as *const u8).add(7 - i) as u64;
        }
        h & 0
    }
}

pub fn case_length() -> u64 {
    unsafe {
        let k = [1u8, 2, 3];
        let x: &[u8] = &k;
        let v: u8 = *(&raw const x as *const u8).add(9);
        v as u64
    }
}

pub fn case_first_byte() -> u64 {
    unsafe {
        let k = 1u32;
        let x = &k;
        let v: u8 = *(&raw const x as *const u8);
        v as u64 & 0
    }
}

pub fn case_address_known() -> u64 {
    unsafe {
        let k = 1u32;
        let x = &k;
        let n = x as *const u32 as usize;
        let v: u8 = *(&raw const x as *const u8).add(4);
        (v as u64 & 0) + (n == 0) as u64
    }
}
