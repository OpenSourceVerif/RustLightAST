// N. pointers as numbers

use std::ptr::NonNull;

struct Pair {
    a: u32,
    b: u32,
}

#[repr(C)]
struct Fields {
    a: u8,
    b: u32,
    c: u16,
}

static ONE: i32 = 1;
static TWO: i32 = 1;

fn address<T>(x: &T) -> usize {
    x as *const T as usize
}

pub fn case_distance_in_an_array() -> usize {
    let a: [u32; 4] = [1, 2, 3, 4];
    let p: *const u32 = &raw const a[0];
    let q: *const u32 = &raw const a[3];
    q as usize - p as usize
}

pub fn case_distance_of_structs() -> usize {
    let a: [Fields; 2] = [Fields { a: 1, b: 2, c: 3 }, Fields { a: 1, b: 2, c: 3 }];
    address(&a[1]) - address(&a[0])
}

pub fn case_aligned() -> [bool; 4] {
    let a: u16 = 1;
    let b: u64 = 1;
    let c: u128 = 1;
    let d: Box<u32> = Box::new(1);
    [
        address(&a) % 2 == 0,
        address(&b) % 8 == 0,
        address(&c) % 16 == 0,
        address(&*d) % 4 == 0,
    ]
}

pub fn case_addresses_of_fields() -> [usize; 2] {
    let s: Fields = Fields { a: 1, b: 2, c: 3 };
    [address(&s.b) - address(&s), address(&s.c) - address(&s)]
}

// The order of the fields is not known, but they do not share a byte.
pub fn case_fields_do_not_overlap() -> bool {
    let s: Pair = Pair { a: 1, b: 2 };
    let a: usize = address(&s.a);
    let b: usize = address(&s.b);
    a + 4 <= b || b + 4 <= a
}

pub fn case_first_element_is_at_the_start() -> bool {
    let a: [u16; 3] = [1, 2, 3];
    address(&a) == address(&a[0])
}

pub fn case_box_points_to_its_value() -> bool {
    let b: Box<i32> = Box::new(5);
    let p: *const i32 = &raw const *b;
    address(&*b) == p as usize && address(&b) != p as usize
}

pub fn case_moved_box_stays() -> bool {
    let b: Box<i32> = Box::new(5);
    let n: usize = address(&*b);
    let c: Box<i32> = b;
    n == address(&*c)
}

pub fn case_null_is_zero() -> [bool; 4] {
    let p: *const i32 = std::ptr::null();
    let q: *mut i32 = std::ptr::null_mut();
    let x: i32 = 1;
    let r: *const i32 = &x;
    [
        p as usize == 0,
        q as usize == 0,
        r as usize != 0,
        (0usize as *const i32).is_null(),
    ]
}

// Objects that live at the same time have different addresses.
pub fn case_different_objects() -> [bool; 4] {
    let x: i32 = 1;
    let y: i32 = 1;
    let a: Box<i32> = Box::new(1);
    let b: Box<i32> = Box::new(1);
    let p: *const i32 = &x;
    let q: *const i32 = &y;
    [
        p == q,
        address(&*a) == address(&*b),
        address(&*a) == address(&x),
        address(&ONE) == address(&TWO),
    ]
}

pub fn case_different_calls() -> bool {
    fn deeper(p: *const i32) -> bool {
        let y: i32 = 1;
        &raw const y == p
    }
    let x: i32 = 1;
    deeper(&x)
}

pub fn case_static_stays() -> bool {
    let n: usize = address(&ONE);
    n == address(&ONE)
}

// Two objects are one after the other, without sharing a byte.
pub fn case_objects_do_not_overlap() -> bool {
    let x: [u8; 7] = [1; 7];
    let y: [u8; 9] = [2; 9];
    let a: usize = address(&x);
    let b: usize = address(&y);
    a + 7 <= b || b + 9 <= a
}

pub fn case_order_is_the_one_of_the_numbers() -> bool {
    let x: i32 = 1;
    let y: i32 = 2;
    let p: *const i32 = &x;
    let q: *const i32 = &y;
    (p < q) == ((p as usize) < (q as usize)) && (p < q) != (q < p)
}

pub fn case_order_in_an_array() -> [bool; 4] {
    let a: [u8; 3] = [1, 2, 3];
    let p: *const u8 = &raw const a[0];
    let q: *const u8 = &raw const a[2];
    [p < q, p <= p, q > p, p >= q]
}

pub fn case_through_a_number() -> i32 {
    let mut x: i32 = 5;
    let p: *mut i32 = &raw mut x;
    let n: usize = p as usize;
    let q: *mut i32 = n as *mut i32;
    unsafe {
        *q += 1;
        *p * 10 + *q
    }
}

pub fn case_arithmetic_on_the_number() -> u32 {
    let a: [u32; 4] = [1, 2, 3, 4];
    let n: usize = &raw const a as usize;
    let p: *const u32 = (n + 2 * size_of::<u32>()) as *const u32;
    unsafe { *p }
}

pub fn case_number_of_a_byte() -> u8 {
    let x: u32 = 0x04030201;
    let n: usize = &raw const x as usize;
    unsafe { *((n + 3) as *const u8) }
}

pub fn case_number_in_other_integers() -> i32 {
    let x: i32 = 5;
    let n: u64 = &raw const x as u64;
    let m: i64 = n as i64;
    let p: *const i32 = m as usize as *const i32;
    unsafe { *p }
}

pub fn case_numbers_in_an_array() -> i32 {
    let x: i32 = 5;
    let y: i32 = 6;
    let a: [usize; 2] = [&raw const x as usize, &raw const y as usize];
    unsafe { *(a[0] as *const i32) * 10 + *(a[1] as *const i32) }
}

// The memory is freed through a number.
pub fn case_box_through_a_number() -> i32 {
    let n: usize = Box::into_raw(Box::new(5)) as usize;
    let b: Box<i32> = unsafe { Box::from_raw(n as *mut i32) };
    *b
}

pub fn case_addr() -> [bool; 2] {
    let a: [u32; 2] = [1, 2];
    let p: *const u32 = &raw const a as *const u32;
    let q: *const u32 = &raw const a[1];
    [p.addr() == p as usize, q.addr() - p.addr() == 4]
}

pub fn case_is_aligned() -> [bool; 4] {
    let a: [u32; 2] = [1, 2];
    let p: *const u32 = &raw const a as *const u32;
    let b: *const u8 = p as *const u8;
    let q: *const u8 = b.wrapping_add(1);
    [
        p.is_aligned(),
        q.is_aligned(),
        (q as *const u32).is_aligned(),
        (b.wrapping_add(2) as *const u16).is_aligned(),
    ]
}

// The new address is one of the object of the pointer.
pub fn case_with_addr() -> u32 {
    let a: [u32; 3] = [1, 2, 3];
    let p: *const u32 = &raw const a as *const u32;
    let q: *const u32 = p.with_addr(p.addr() + 8);
    unsafe { *q }
}

pub fn case_map_addr() -> u32 {
    let a: [u32; 3] = [1, 2, 3];
    let p: *const u32 = &raw const a as *const u32;
    let q: *const u32 = p.map_addr(|n| n + 4);
    unsafe { *q }
}

// An aligned address has bits that are always zero.
pub fn case_tag_in_the_low_bits() -> (i64, usize) {
    let mut x: i64 = 5;
    let p: *mut i64 = &raw mut x;
    let tagged: *mut i64 = p.map_addr(|n| n | 3);
    let tag: usize = tagged.addr() & 7;
    let q: *mut i64 = tagged.map_addr(|n| n & !7);
    unsafe {
        *q += 1;
    }
    (x, tag)
}

pub fn case_tag_in_a_number() -> (i64, usize) {
    let x: i64 = 5;
    let n: usize = &raw const x as usize | 1;
    let p: *const i64 = (n & !1) as *const i64;
    (unsafe { *p }, n & 1)
}

pub fn case_without_provenance() -> (usize, bool) {
    let p: *const i32 = std::ptr::without_provenance(64);
    let q: *mut i32 = std::ptr::without_provenance_mut(0);
    (p.addr(), q.is_null())
}

pub fn case_dangling() -> [bool; 4] {
    let p: *const u64 = std::ptr::dangling();
    let q: *mut u16 = std::ptr::dangling_mut();
    let n: NonNull<u32> = NonNull::dangling();
    [
        p.is_null(),
        p.is_aligned(),
        q.is_aligned(),
        n.as_ptr().is_aligned(),
    ]
}

pub fn case_no_bytes_at_a_dangling_pointer() -> usize {
    let p: *const [u32; 0] = std::ptr::dangling();
    let a: [u32; 0] = unsafe { *p };
    let s: &[u32] = unsafe { std::slice::from_raw_parts(std::ptr::dangling(), 0) };
    a.len() + s.len()
}

// Any number may be an address, as long as nothing is read there.
pub fn case_number_to_pointer() -> usize {
    let p: *const i32 = 12 as *const i32;
    p.wrapping_add(2) as usize
}

pub fn case_wrapping_out_and_back() -> i32 {
    let a: [i32; 3] = [1, 2, 3];
    let p: *const i32 = &raw const a as *const i32;
    let q: *const i32 = p.wrapping_sub(5);
    let r: *const i32 = p.wrapping_add(1000);
    unsafe { *q.wrapping_add(6) * 10 + *r.wrapping_sub(998) }
}

pub fn case_wrapping_offset() -> i32 {
    let a: [i32; 3] = [1, 2, 3];
    let p: *const i32 = &raw const a[1];
    let q: *const i32 = p.wrapping_offset(-7).wrapping_offset(8);
    unsafe { *q }
}

pub fn case_wrapping_distance() -> usize {
    let x: u32 = 1;
    let p: *const u32 = &x;
    p as usize - p.wrapping_sub(3) as usize
}

pub fn case_byte_add() -> u32 {
    let a: [u32; 3] = [1, 2, 3];
    let p: *const u32 = &raw const a as *const u32;
    unsafe { *p.byte_add(8) }
}

pub fn case_byte_sub() -> u32 {
    let a: [u32; 3] = [1, 2, 3];
    let p: *const u32 = &raw const a[2];
    unsafe { *p.byte_sub(4) }
}

pub fn case_byte_offset_from() -> [isize; 2] {
    let s: Fields = Fields { a: 1, b: 2, c: 3 };
    let p: *const Fields = &s;
    let q: *const u16 = &raw const s.c;
    unsafe { [q.byte_offset_from(p), p.byte_offset_from(q)] }
}

// One address may have pointers of several types.
pub fn case_equal_after_a_cast() -> bool {
    let a: [u16; 2] = [1, 2];
    let p: *const u16 = &raw const a[0];
    let q: *const [u16; 2] = &a;
    p == q as *const u16 && p as *const u8 == q as *const u8
}

pub fn case_slice_starts_at_its_element() -> bool {
    let a: [i32; 4] = [1, 2, 3, 4];
    let s: &[i32] = &a[2..];
    s.as_ptr() as usize == address(&a) + 8
}

pub fn case_next_multiple() -> (bool, bool) {
    let a: [u8; 32] = [0; 32];
    let n: usize = address(&a);
    let up: usize = (n + 15) & !15;
    (up % 16 == 0 && up >= n, up < n + 16)
}

pub fn case_vec_keeps_its_block() -> bool {
    let mut v: Vec<i32> = Vec::with_capacity(4);
    v.push(1);
    let n: usize = v.as_ptr() as usize;
    v.push(2);
    let w: Vec<i32> = v;
    n == w.as_ptr() as usize
}
