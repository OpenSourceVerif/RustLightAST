// M. integers from and to bytes, and values whose bytes are all zero

use std::mem::{MaybeUninit, size_of, zeroed};

#[repr(C)]
struct Point {
    x: u8,
    y: u32,
    flag: bool,
}

struct Holder<'a> {
    r: Option<&'a i32>,
    p: *const i32,
    n: [i64; 2],
}

pub fn case_to_ne_bytes() -> [u8; 4] {
    0x04030201u32.to_ne_bytes()
}

pub fn case_to_ne_bytes_of_a_negative() -> [u8; 4] {
    let x: i32 = -2;
    x.to_ne_bytes()
}

pub fn case_to_ne_bytes_of_other_sizes() -> ([u8; 1], [u8; 2], [u8; 8]) {
    (
        7u8.to_ne_bytes(),
        0x0201u16.to_ne_bytes(),
        0x0807060504030201u64.to_ne_bytes(),
    )
}

pub fn case_from_ne_bytes() -> u32 {
    u32::from_ne_bytes([1, 2, 3, 4])
}

pub fn case_from_ne_bytes_signed() -> (i16, i64) {
    (
        i16::from_ne_bytes([0xff, 0xff]),
        i64::from_ne_bytes([0, 0, 0, 0, 0, 0, 0, 0x80]),
    )
}

pub fn case_u128() -> u128 {
    let mut b: [u8; 16] = [0; 16];
    b[0] = 5;
    b[8] = 1;
    u128::from_ne_bytes(b)
}

pub fn case_there_and_back() -> i32 {
    i32::from_ne_bytes((-123456i32).to_ne_bytes())
}

// This machine has the lowest byte first.
pub fn case_ne_is_le() -> bool {
    let x: u32 = 0x04030201;
    u32::from_ne_bytes(x.to_le_bytes()) == x && u32::from_ne_bytes(x.to_be_bytes()) != x
}

pub fn case_to_le_bytes() -> [u8; 4] {
    0x04030201u32.to_le_bytes()
}

pub fn case_to_be_bytes() -> [u8; 4] {
    0x04030201u32.to_be_bytes()
}

pub fn case_from_le_bytes() -> u32 {
    u32::from_le_bytes([1, 2, 3, 4])
}

pub fn case_from_be_bytes() -> (u16, i32) {
    (
        u16::from_be_bytes([1, 2]),
        i32::from_be_bytes([0xff, 0xff, 0xff, 0xfe]),
    )
}

pub fn case_swap_bytes() -> (u8, u16, u32, u64) {
    (
        7u8.swap_bytes(),
        0x0102u16.swap_bytes(),
        0x01020304u32.swap_bytes(),
        0x0102030405060708u64.swap_bytes(),
    )
}

pub fn case_swap_bytes_signed() -> (i16, i32) {
    (0x00ffi16.swap_bytes(), 0x01020380i32.swap_bytes())
}

pub fn case_swap_bytes_is_the_other_order() -> bool {
    let x: u32 = 0x01020304;
    u32::from_be_bytes(x.to_le_bytes()) == x.swap_bytes()
}

pub fn case_bytes_changed() -> u32 {
    let mut b: [u8; 4] = 0x04030201u32.to_ne_bytes();
    b[0] = 9;
    b[3] = 0;
    u32::from_ne_bytes(b)
}

pub fn case_same_as_through_a_pointer() -> bool {
    let x: u16 = 0xabcd;
    let b: [u8; 2] = x.to_ne_bytes();
    let p: *const u8 = &raw const x as *const u8;
    unsafe { *p == b[0] && *p.add(1) == b[1] }
}

// A number is written into a buffer, and read from it.
pub fn case_buffer() -> u32 {
    let mut buffer: [u8; 8] = [0; 8];
    let b: [u8; 4] = 0x01020304u32.to_be_bytes();
    for i in 0..4 {
        buffer[i + 3] = b[i];
    }
    u32::from_be_bytes([buffer[3], buffer[4], buffer[5], buffer[6]])
}

pub fn case_sum_of_bytes() -> u32 {
    let mut n: u32 = 0;
    for b in 0x01020304u32.to_ne_bytes() {
        n += b as u32;
    }
    n
}

pub fn case_zeroed_integer() -> (u32, i64) {
    unsafe { (zeroed::<u32>(), zeroed::<i64>()) }
}

pub fn case_zeroed_array() -> [u16; 3] {
    let a: [u16; 3] = unsafe { zeroed() };
    a
}

pub fn case_zeroed_bool_and_char() -> (bool, u32) {
    unsafe { (zeroed::<bool>(), zeroed::<char>() as u32) }
}

pub fn case_zeroed_struct() -> (u8, u32, bool) {
    let s: Point = unsafe { zeroed() };
    (s.x, s.y, s.flag)
}

pub fn case_zeroed_pointers() -> (bool, bool, i64) {
    let h: Holder = unsafe { zeroed() };
    (h.r.is_none(), h.p.is_null(), h.n[1])
}

pub fn case_maybe_uninit_zeroed() -> (u32, bool) {
    let m: MaybeUninit<u32> = MaybeUninit::zeroed();
    let n: MaybeUninit<Point> = MaybeUninit::zeroed();
    unsafe { (m.assume_init(), n.assume_init().flag) }
}

pub fn case_maybe_uninit_zeroed_and_written() -> (u8, u32, bool) {
    let mut m: MaybeUninit<Point> = MaybeUninit::zeroed();
    unsafe {
        (*m.as_mut_ptr()).y = 5;
        let s: Point = m.assume_init();
        (s.x, s.y, s.flag)
    }
}

// Zeroed memory has no missing bytes.
pub fn case_bytes_of_zeroed_memory() -> u8 {
    let m: MaybeUninit<[u32; 2]> = MaybeUninit::zeroed();
    let p: *const u8 = m.as_ptr() as *const u8;
    let mut n: u8 = 0;
    for i in 0..size_of::<[u32; 2]>() {
        n += unsafe { *p.add(i) };
    }
    n
}
