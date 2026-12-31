// Tricks with bytes, addresses and types of single functions.
use std::mem::{self, MaybeUninit};

use std::ptr;

use std::slice;

unsafe fn memcpy(dst: *mut u8, src: *const u8, n: usize) -> *mut u8 {
    let mut i: usize = 0;
    while i < n {
        unsafe { (dst.add(i) as *mut MaybeUninit<u8>).write((src.add(i) as *const MaybeUninit<u8>).read()); }
        i += 1;
    }
    dst
}

unsafe fn strlen(s: *const u8) -> usize {
    let mut n: usize = 0;
    unsafe { while *s.add(n) != 0 { n += 1; } }
    n
}

#[repr(C, packed)]
#[derive(Clone, Copy)]
struct Header { kind: u8, length: u16, id: u32 }

#[repr(C)]
union Data { n: i64, b: [u8; 8], p: *const i32 }

#[repr(C)]
struct Tagged { tag: u32, data: Data }

fn total(t: &Tagged) -> i64 {
    unsafe { match t.tag { 0 => t.data.n, 1 => { let mut s: i64 = 0; for b in &t.data.b { s += *b as i64; } s }, _ => *t.data.p as i64 } }
}

unsafe fn sort_raw(a: *mut u32, n: usize, buf: *mut u32) {
    if n < 2 { return; }
    let mid: usize = n / 2;
    unsafe { sort_raw(a, mid, buf); sort_raw(a.add(mid), n - mid, buf); }
    let (mut i, mut j, mut k) = (0, mid, 0);
    unsafe {
        ptr::copy_nonoverlapping(a, buf, n);
        while k < n {
            if j >= n || (i < mid && *buf.add(i) <= *buf.add(j)) { *a.add(k) = *buf.add(i); i += 1; }
            else { *a.add(k) = *buf.add(j); j += 1; }
            k += 1;
        }
    }
}

#[repr(u8)]
#[derive(Clone, Copy, PartialEq)]
enum Op { Nop, Push, Pop }

pub fn case_memcpy_of_a_struct_with_pointers() -> i32 {
    struct S { a: u8, r: *const i32, b: u16 }
    let x: i32 = 7;
    let s: S = S { a: 1, r: &x, b: 3 };
    let mut t: MaybeUninit<S> = MaybeUninit::uninit();
    unsafe {
        memcpy(t.as_mut_ptr() as *mut u8, &raw const s as *const u8, mem::size_of::<S>());
        let t: S = t.assume_init();
        t.a as i32 + *t.r * 10 + t.b as i32 * 100
    }
}

pub fn case_memcpy_words() -> u32 {
    let a: [u32; 4] = [1, 2, 3, 4];
    let mut b: [u32; 4] = [0; 4];
    unsafe {
        let n: usize = mem::size_of::<[u32; 4]>();
        let (d, s) = (b.as_mut_ptr() as *mut u8, a.as_ptr() as *const u8);
        let mut i: usize = 0;
        while i + 8 <= n { (d.add(i) as *mut u64).write_unaligned((s.add(i) as *const u64).read_unaligned()); i += 8; }
    }
    b[0] + b[1] * 10 + b[2] * 100 + b[3] * 1000
}

pub fn case_c_string() -> usize {
    let s: &[u8] = b"hello\0world\0";
    unsafe {
        let n: usize = strlen(s.as_ptr());
        let t: &[u8] = slice::from_raw_parts(s.as_ptr().add(n + 1), strlen(s.as_ptr().add(n + 1)));
        n * 100 + t.len() * 10 + (t[0] == b'w') as usize
    }
}

pub fn case_packet() -> u64 {
    let packet: [u8; 9] = [2, 5, 0, 1, 2, 3, 4, 9, 9];
    let h: Header = unsafe { ptr::read_unaligned(packet.as_ptr() as *const Header) };
    let (kind, length, id) = (h.kind, h.length, h.id);
    let rest: &[u8] = &packet[mem::size_of::<Header>()..];
    kind as u64 + u16::from_le(length) as u64 * 10 + (u32::from_le(id) as u64) * 1000 + rest.len() as u64 * 100
}

pub fn case_view_of_a_struct() -> u32 {
    #[repr(C)]
    struct P { a: u16, b: u16, c: u32 }
    let mut p: P = P { a: 1, b: 2, c: 3 };
    let bytes: &mut [u8] = unsafe { slice::from_raw_parts_mut(&raw mut p as *mut u8, mem::size_of::<P>()) };
    let mut sum: u32 = 0;
    for b in bytes.iter() { sum += *b as u32; }
    bytes[4] = 200;
    bytes[2] = 7;
    sum * 1000 + p.c + p.b as u32
}

pub fn case_tagged_union() -> i64 {
    let x: i32 = 5;
    let mut t: Tagged = Tagged { tag: 0, data: Data { n: 0x0101 } };
    let a: i64 = total(&t);
    t.tag = 1;
    let b: i64 = total(&t);
    t.tag = 2;
    t.data.p = &x;
    a + b * 1000 + total(&t) * 10000
}

pub fn case_sort() -> u32 {
    let mut a: [u32; 7] = [5, 3, 9, 1, 7, 2, 8];
    let mut buf: [MaybeUninit<u32>; 7] = [MaybeUninit::uninit(); 7];
    unsafe { sort_raw(a.as_mut_ptr(), 7, buf.as_mut_ptr() as *mut u32); }
    let mut n: u32 = 0;
    for x in a { n = n * 10 + x; }
    n
}

pub fn case_enum_from_number() -> u8 {
    let codes: [u8; 4] = [0, 1, 2, 1];
    let ops: &[Op] = unsafe { mem::transmute::<&[u8], &[Op]>(&codes) };
    let mut n: u8 = 0;
    for o in ops { n = n * 4 + match *o { Op::Nop => 1, Op::Push => 2, Op::Pop => 3 }; }
    n
}

pub fn case_swap_generic() -> u32 {
    unsafe fn swap_bytes(a: *mut u8, b: *mut u8, n: usize) {
        let mut i: usize = 0;
        while i < n { unsafe { ptr::swap(a.add(i), b.add(i)); } i += 1; }
    }
    let mut x: (u32, u16) = (1, 2);
    let mut y: (u32, u16) = (3, 4);
    unsafe {
        let n: usize = 6;
        swap_bytes(&raw mut x as *mut u8, &raw mut y as *mut u8, n);
    }
    x.0 * 1000 + x.1 as u32 * 100 + y.0 * 10 + y.1 as u32
}

pub fn case_self_reference() -> i32 {
    struct Own { value: i32, me: *const i32 }
    let mut b: Box<Own> = Box::new(Own { value: 5, me: ptr::null() });
    let p: *const i32 = &raw const b.value;
    b.me = p;
    let moved: Box<Own> = b;
    unsafe { *moved.me + moved.value }
}

pub fn case_type_punning() -> u32 {
    #[repr(C)]
    #[derive(Clone, Copy)]
    struct Rgba { r: u8, g: u8, b: u8, a: u8 }
    let c = Rgba { r: 1, g: 2, b: 3, a: 4 };
    let n = unsafe { mem::transmute::<Rgba, u32>(c) };
    let d = unsafe { *(&n as *const u32 as *const Rgba) };
    n + d.g as u32
}
