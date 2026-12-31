// M. objects read and written as bytes, or as another type

use std::mem::{ManuallyDrop, MaybeUninit};

#[derive(Clone, Copy)]
#[repr(C)]
struct NoPadding {
    a: u16,
    b: u8,
    c: u8,
}

#[repr(C)]
struct Padding {
    a: u8,
    b: u32,
}

#[repr(C)]
struct Same {
    a: i32,
    b: i32,
    c: i32,
}

#[repr(C)]
struct Named<'a> {
    name: &'a i32,
    n: i32,
}

#[repr(C)]
struct Header {
    kind: u16,
    len: u16,
}

#[repr(u8)]
#[derive(Clone, Copy)]
enum Color {
    Red,
    Green,
    Blue,
}

enum Shape {
    Point,
    Circle(u32),
    Line(u16, u16),
}

fn area(s: &Shape) -> u32 {
    match s {
        Shape::Point => 0,
        Shape::Circle(r) => *r,
        Shape::Line(a, b) => *a as u32 * 100 + *b as u32,
    }
}

fn sum(bytes: &[u8]) -> u32 {
    let mut n: u32 = 0;
    for i in 0..bytes.len() {
        n += bytes[i] as u32;
    }
    n
}

fn bytes_of(a: &[u32]) -> &[u8] {
    unsafe { std::slice::from_raw_parts(a.as_ptr() as *const u8, a.len() * size_of::<u32>()) }
}

// Copies any value, its padding too, which a u8 could not hold.
fn copy_bytes<T>(from: *const T, to: *mut T) {
    let p: *const MaybeUninit<u8> = from as *const MaybeUninit<u8>;
    let q: *mut MaybeUninit<u8> = to as *mut MaybeUninit<u8>;
    let mut i: usize = 0;
    while i < size_of::<T>() {
        unsafe {
            *q.add(i) = *p.add(i);
        }
        i += 1;
    }
}

fn copy_of<T>(x: &T) -> ManuallyDrop<T> {
    let mut m: MaybeUninit<T> = MaybeUninit::uninit();
    copy_bytes(x, m.as_mut_ptr());
    ManuallyDrop::new(unsafe { m.assume_init() })
}

// The byte with the lowest address is the lowest one.
pub fn case_bytes_of_an_integer() -> [u8; 4] {
    let x: u32 = 0x04030201;
    let p: *const u8 = &raw const x as *const u8;
    unsafe { [*p, *p.add(1), *p.add(2), *p.add(3)] }
}

pub fn case_bytes_of_a_negative_integer() -> [u8; 2] {
    let x: i16 = -2;
    let p: *const u8 = &raw const x as *const u8;
    unsafe { [*p, *p.add(1)] }
}

pub fn case_last_byte_of_u128() -> u8 {
    let x: u128 = 7 << 120;
    let p: *const u8 = &raw const x as *const u8;
    unsafe { *p.add(15) }
}

pub fn case_bytes_of_bool_and_char() -> [u8; 3] {
    let b: bool = true;
    let c: char = 'é';
    let p: *const u8 = &raw const b as *const u8;
    let q: *const u8 = &raw const c as *const u8;
    unsafe { [*p, *q, *q.add(1)] }
}

pub fn case_byte_as_bool() -> bool {
    let x: u8 = 1;
    unsafe { *(&raw const x as *const bool) }
}

pub fn case_byte_as_enum() -> i32 {
    let x: u8 = 2;
    let c: Color = unsafe { *(&raw const x as *const Color) };
    match c {
        Color::Red => 10,
        Color::Green => 11,
        Color::Blue => 12,
    }
}

pub fn case_enum_as_byte() -> u8 {
    let c: Color = Color::Green;
    unsafe { *(&raw const c as *const u8) }
}

pub fn case_other_sign() -> i32 {
    let x: u32 = 0xffff_fffe;
    unsafe { *(&raw const x as *const i32) }
}

pub fn case_integer_as_char() -> u32 {
    let x: u32 = 0x61;
    let c: char = unsafe { *(&raw const x as *const char) };
    c as u32 + 1
}

pub fn case_bytes_of_a_struct() -> [u8; 4] {
    let s: NoPadding = NoPadding {
        a: 0x0201,
        b: 3,
        c: 4,
    };
    let p: *const u8 = &raw const s as *const u8;
    unsafe { [*p, *p.add(1), *p.add(2), *p.add(3)] }
}

pub fn case_struct_written_into_an_integer() -> u32 {
    let mut x: u32 = 0;
    unsafe {
        *(&raw mut x as *mut NoPadding) = NoPadding {
            a: 0x0201,
            b: 3,
            c: 4,
        };
    }
    x
}

pub fn case_integer_as_struct() -> [u16; 3] {
    let x: u32 = 0x04030201;
    let s: NoPadding = unsafe { *(&raw const x as *const NoPadding) };
    [s.a, s.b as u16, s.c as u16]
}

pub fn case_write_one_byte() -> u32 {
    let mut x: u32 = 0x04030201;
    let p: *mut u8 = &raw mut x as *mut u8;
    unsafe {
        *p.add(2) = 0xff;
    }
    x
}

pub fn case_write_all_bytes() -> u32 {
    let mut x: u32 = 0;
    let p: *mut u8 = &raw mut x as *mut u8;
    let mut i: usize = 0;
    while i < 4 {
        unsafe {
            *p.add(i) = 0x11 * (i as u8 + 1);
        }
        i += 1;
    }
    x
}

pub fn case_write_a_half() -> u32 {
    let mut x: u32 = 0x04030201;
    let p: *mut u16 = &raw mut x as *mut u16;
    unsafe {
        *p.add(1) = 0xabcd;
    }
    x
}

pub fn case_write_a_byte_of_a_field() -> [u16; 3] {
    let mut s: NoPadding = NoPadding {
        a: 0x0201,
        b: 3,
        c: 4,
    };
    let p: *mut u8 = &raw mut s as *mut u8;
    unsafe {
        *p.add(1) = 9;
    }
    [s.a, s.b as u16, s.c as u16]
}

// An uninitialised integer, whose bytes are written one after the other.
pub fn case_initialised_by_bytes() -> u32 {
    let mut m: MaybeUninit<u32> = MaybeUninit::uninit();
    let p: *mut u8 = m.as_mut_ptr() as *mut u8;
    unsafe {
        p.add(3).write(4);
        p.add(0).write(1);
        p.add(2).write(3);
        p.add(1).write(2);
        m.assume_init()
    }
}

pub fn case_two_halves() -> [u16; 2] {
    let x: u32 = 0x04030201;
    let p: *const u16 = &raw const x as *const u16;
    unsafe { [*p, *p.add(1)] }
}

pub fn case_larger_integers_from_smaller_ones() -> [u64; 2] {
    let mut a: [u64; 2] = [0; 2];
    unsafe {
        *(&raw mut a as *mut [u32; 4]) = [1, 2, 3, 4];
    }
    a
}

pub fn case_bytes_as_integer() -> u32 {
    let a: [u8; 4] = [1, 2, 3, 4];
    unsafe { (&raw const a as *const u32).read_unaligned() }
}

pub fn case_bytes_from_the_middle() -> u16 {
    let a: [u8; 5] = [1, 2, 3, 4, 5];
    let p: *const u8 = &raw const a as *const u8;
    unsafe { (p.add(1) as *const u16).read_unaligned() }
}

// Half of one element, and half of the next.
pub fn case_across_two_elements() -> u32 {
    let a: [u32; 2] = [0x04030201, 0x08070605];
    let p: *const u8 = &raw const a as *const u8;
    unsafe { (p.add(2) as *const u32).read_unaligned() }
}

pub fn case_write_across_two_elements() -> [u32; 2] {
    let mut a: [u32; 2] = [0x04030201, 0x08070605];
    let p: *mut u8 = &raw mut a as *mut u8;
    unsafe {
        (p.add(2) as *mut u32).write_unaligned(0);
    }
    a
}

pub fn case_middle_of_an_integer() -> u16 {
    let x: u64 = 0x0807060504030201;
    let p: *const u8 = &raw const x as *const u8;
    unsafe { *(p.add(2) as *const u16) }
}

pub fn case_nested_array_as_flat() -> [u8; 3] {
    let a: [[u8; 2]; 3] = [[1, 2], [3, 4], [5, 6]];
    let p: *const u8 = &raw const a as *const u8;
    unsafe { [*p.add(1), *p.add(2), *p.add(5)] }
}

pub fn case_flat_array_as_nested() -> [u8; 2] {
    let a: [u8; 6] = [1, 2, 3, 4, 5, 6];
    let p: *const [u8; 2] = &raw const a as *const [u8; 2];
    unsafe { *p.add(2) }
}

// The distance counts elements of the type of the pointers.
pub fn case_distance_in_bytes() -> [isize; 2] {
    let a: [u32; 4] = [1, 2, 3, 4];
    let p: *const u32 = &raw const a as *const u32;
    unsafe {
        let q: *const u32 = p.add(3);
        [
            q.offset_from(p),
            (q as *const u8).offset_from(p as *const u8),
        ]
    }
}

pub fn case_bytes_and_back() -> u32 {
    let a: [u32; 4] = [1, 2, 3, 4];
    let p: *const u32 = &raw const a as *const u32;
    unsafe {
        let q: *const u32 = (p as *const u8).add(8) as *const u32;
        *q * 10 + q.offset_from(p) as u32
    }
}

pub fn case_struct_as_slice_of_bytes() -> u32 {
    let s: NoPadding = NoPadding {
        a: 0x0201,
        b: 3,
        c: 4,
    };
    let p: *const NoPadding = &s;
    sum(unsafe { std::slice::from_raw_parts(p as *const u8, size_of::<NoPadding>()) })
}

pub fn case_array_as_slice_of_bytes() -> u32 {
    let a: [u32; 3] = [0x0101, 0x02020202, 0x03000000];
    let b: &[u8] = bytes_of(&a[1..]);
    sum(b) * 100 + b.len() as u32
}

pub fn case_vec_as_slice_of_bytes() -> u32 {
    let v: Vec<u32> = vec![0x0101, 0x02020202];
    sum(bytes_of(&v))
}

pub fn case_write_through_a_slice_of_bytes() -> [u32; 2] {
    let mut a: [u32; 2] = [0; 2];
    let b: &mut [u8] = unsafe { std::slice::from_raw_parts_mut(&raw mut a as *mut u8, 8) };
    b[0] = 1;
    b[7] = 2;
    a
}

pub fn case_bytes_of_str() -> [u8; 2] {
    let s: &str = "xyz";
    let p: *const u8 = s.as_bytes().as_ptr();
    unsafe { [*p, *p.add(2)] }
}

pub fn case_copy_integers_byte_by_byte() -> [u32; 3] {
    let a: [u32; 3] = [0x04030201, 5, 0xffffffff];
    let mut b: [u32; 3] = [0; 3];
    let p: *const u8 = &raw const a as *const u8;
    let q: *mut u8 = &raw mut b as *mut u8;
    let mut i: usize = 0;
    while i < size_of::<[u32; 3]>() {
        unsafe {
            *q.add(i) = *p.add(i);
        }
        i += 1;
    }
    b
}

pub fn case_copy_with_padding() -> [u32; 2] {
    let s: Padding = Padding { a: 1, b: 2 };
    let mut t: Padding = Padding { a: 0, b: 0 };
    unsafe {
        std::ptr::copy_nonoverlapping(
            &raw const s as *const u8,
            &raw mut t as *mut u8,
            size_of::<Padding>(),
        );
    }
    [t.a as u32, t.b]
}

pub fn case_copy_a_reference() -> i32 {
    let x: i32 = 5;
    let s: Named = Named { name: &x, n: 6 };
    let t: ManuallyDrop<Named> = copy_of(&s);
    *t.name * 10 + t.n
}

pub fn case_copy_a_box() -> i32 {
    let b: ManuallyDrop<Box<i32>> = ManuallyDrop::new(Box::new(7));
    let mut m: MaybeUninit<Box<i32>> = MaybeUninit::uninit();
    copy_bytes(&raw const b as *const Box<i32>, m.as_mut_ptr());
    let c: Box<i32> = unsafe { m.assume_init() };
    *c
}

pub fn case_copy_a_vec() -> i32 {
    let v: Vec<i32> = vec![1, 2, 3];
    let w: ManuallyDrop<Vec<i32>> = copy_of(&v);
    w[2] * 10 + w.len() as i32
}

pub fn case_copy_enums() -> [u32; 3] {
    let a: ManuallyDrop<Shape> = copy_of(&Shape::Point);
    let b: ManuallyDrop<Shape> = copy_of(&Shape::Circle(7));
    let c: ManuallyDrop<Shape> = copy_of(&Shape::Line(3, 4));
    [area(&a), area(&b), area(&c)]
}

pub fn case_copy_an_option() -> i32 {
    let x: i32 = 5;
    let a: ManuallyDrop<Option<&i32>> = copy_of(&Some(&x));
    let b: ManuallyDrop<Option<&i32>> = copy_of(&None);
    let m: i32 = match *a {
        Some(r) => *r,
        None => 0,
    };
    if b.is_none() { m * 10 } else { m }
}

// Both halves of the pointer are copied, and make a pointer again.
pub fn case_copy_a_pointer_in_halves() -> i32 {
    let x: i32 = 5;
    let p: *const i32 = &x;
    let mut q: *const i32 = std::ptr::null();
    let from: *const MaybeUninit<u32> = &raw const p as *const MaybeUninit<u32>;
    let to: *mut MaybeUninit<u32> = &raw mut q as *mut MaybeUninit<u32>;
    unsafe {
        *to = *from;
        *to.add(1) = *from.add(1);
        *q
    }
}

pub fn case_exchange_bytes() -> [u16; 2] {
    let mut a: [u16; 2] = [0x0201, 0x0403];
    let p: *mut u8 = &raw mut a as *mut u8;
    unsafe {
        std::ptr::swap(p, p.add(3));
    }
    a
}

// The bytes around the padding may be read.
pub fn case_beside_the_padding() -> [u8; 2] {
    let s: Padding = Padding { a: 1, b: 0x0302 };
    let p: *const u8 = &raw const s as *const u8;
    unsafe { [*p, *p.add(5)] }
}

// The padding can be written, and then read.
pub fn case_padding_written() -> u8 {
    let mut s: Padding = Padding { a: 1, b: 2 };
    let p: *mut u8 = &raw mut s as *mut u8;
    unsafe {
        *p.add(1) = 9;
        *p.add(1) + *p
    }
}

pub fn case_no_bytes() -> usize {
    let u: () = ();
    let s: &[u8] =
        unsafe { std::slice::from_raw_parts(&raw const u as *const u8, size_of::<()>()) };
    s.len()
}

pub fn case_field_to_field() -> [i32; 3] {
    let s: Same = Same { a: 1, b: 2, c: 3 };
    let p: *const i32 = &raw const s as *const i32;
    unsafe { [*p, *p.add(1), *p.add(2)] }
}

pub fn case_struct_as_array() -> [i32; 3] {
    let s: Same = Same { a: 1, b: 2, c: 3 };
    unsafe { *(&raw const s as *const [i32; 3]) }
}

pub fn case_write_from_field_to_field() -> [i32; 3] {
    let mut s: Same = Same { a: 1, b: 2, c: 3 };
    let mut p: *mut i32 = &raw mut s as *mut i32;
    unsafe {
        let end: *mut i32 = p.add(3);
        while p != end {
            *p *= 10;
            p = p.add(1);
        }
    }
    [s.a, s.b, s.c]
}

pub fn case_first_field() -> u8 {
    let s: Padding = Padding { a: 5, b: 2 };
    unsafe { *(&raw const s as *const u8) }
}

pub fn case_reference_to_other_type() -> u32 {
    let mut x: i32 = -1;
    let r: &mut u32 = unsafe { &mut *(&raw mut x as *mut u32) };
    *r -= 1;
    *r - x as u32 + 5
}

// The first bytes of a message say what follows.
pub fn case_message_in_a_buffer() -> u32 {
    let buffer: [u8; 7] = [2, 0, 3, 0, 10, 20, 30];
    let p: *const u8 = &raw const buffer as *const u8;
    unsafe {
        let h: Header = (p as *const Header).read_unaligned();
        let body: &[u8] = std::slice::from_raw_parts(p.add(size_of::<Header>()), h.len as usize);
        sum(body) * h.kind as u32
    }
}
