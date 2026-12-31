// R. addresses that are aligned, and ones that need not be

use std::mem::{align_of, size_of};

#[derive(Clone, Copy)]
#[repr(C, packed)]
struct Packed {
    a: u8,
    b: u32,
    c: u16,
}

#[repr(C, packed(2))]
struct PackedTwo {
    a: u8,
    b: u32,
}

#[repr(packed)]
struct PackedBox {
    a: u8,
    b: Box<i32>,
}

#[repr(align(16))]
struct Aligned(u8);

#[repr(align(64))]
struct Line {
    a: [u8; 3],
}

struct Around {
    a: u8,
    b: Aligned,
}

fn aligned<T>(p: *const T) -> bool {
    p as usize % align_of::<T>() == 0
}

pub fn case_read_a_packed_field() -> u32 {
    let p: Packed = Packed { a: 1, b: 2, c: 3 };
    let b: u32 = p.b;
    b * 100 + p.c as u32 * 10 + p.a as u32
}

pub fn case_write_a_packed_field() -> (u8, u32, u16) {
    let mut p: Packed = Packed { a: 1, b: 2, c: 3 };
    p.b = 0xffff_ffff;
    p.c += 1;
    (p.a, p.b, p.c)
}

pub fn case_packed_field_through_a_pointer() -> u32 {
    let mut p: Packed = Packed { a: 1, b: 2, c: 3 };
    let q: *mut u32 = &raw mut p.b;
    unsafe {
        q.write_unaligned(q.read_unaligned() + 5);
    }
    p.b
}

// The place says that it may be unaligned; the pointer `*q` would not.
pub fn case_packed_field_behind_a_pointer() -> u32 {
    let mut p: Packed = Packed { a: 1, b: 2, c: 3 };
    let q: *mut Packed = &raw mut p;
    unsafe {
        (*q).b += 5;
        (*q).b
    }
}

pub fn case_packed_field_behind_a_reference() -> u32 {
    fn get(p: &Packed) -> u32 {
        p.b
    }
    let p: Packed = Packed { a: 1, b: 7, c: 3 };
    get(&p)
}

// A byte is always aligned.
pub fn case_reference_to_a_packed_byte() -> u8 {
    let mut p: Packed = Packed { a: 1, b: 2, c: 3 };
    let r: &mut u8 = &mut p.a;
    *r += 1;
    p.a
}

pub fn case_offsets_in_a_packed_struct() -> [usize; 2] {
    let p: Packed = Packed { a: 1, b: 2, c: 3 };
    let start: usize = &raw const p as usize;
    [
        &raw const p.b as usize - start,
        &raw const p.c as usize - start,
    ]
}

pub fn case_packed_two() -> (usize, u32) {
    let mut p: PackedTwo = PackedTwo { a: 1, b: 2 };
    let q: *mut u32 = &raw mut p.b;
    unsafe {
        q.write_unaligned(6);
    }
    (q as usize - &raw const p as usize, p.b)
}

pub fn case_array_of_packed_structs() -> u32 {
    let mut a: [Packed; 3] = [Packed { a: 1, b: 2, c: 3 }; 3];
    a[1].b = 5;
    a[2].b = 6;
    a[0].b * 100 + a[1].b * 10 + a[2].b
}

pub fn case_bytes_as_packed_struct() -> u32 {
    let a: [u8; 8] = [9, 1, 2, 0, 0, 0, 3, 0];
    let p: *const Packed = unsafe { (&raw const a as *const u8).add(1) as *const Packed };
    let s: Packed = unsafe { *p };
    s.a as u32 * 100 + s.b * 10 + s.c as u32
}

// The box is moved out of the struct before it is used.
pub fn case_box_in_a_packed_struct() -> i32 {
    let p: PackedBox = PackedBox {
        a: 1,
        b: Box::new(5),
    };
    let b: Box<i32> = p.b;
    *b * 10 + p.a as i32
}

pub fn case_copy_out_of_a_packed_struct() -> u32 {
    let p: Packed = Packed { a: 1, b: 2, c: 3 };
    let r: &u32 = &{ p.b };
    *r
}

pub fn case_unaligned_in_the_middle() -> [u64; 2] {
    let mut a: [u8; 20] = [0; 20];
    let p: *mut u8 = &raw mut a as *mut u8;
    unsafe {
        (p.add(1) as *mut u64).write_unaligned(5);
        (p.add(9) as *mut u64).write_unaligned(6);
        [
            (p.add(1) as *const u64).read_unaligned(),
            (p.add(9) as *const u64).read_unaligned(),
        ]
    }
}

// One of these four addresses is aligned.
pub fn case_aligned_part_of_a_buffer() -> (usize, u32) {
    let mut a: [u8; 7] = [0; 7];
    let p: *mut u8 = &raw mut a as *mut u8;
    let mut found: usize = 0;
    let mut n: u32 = 0;
    for i in 0..4 {
        let q: *mut u32 = p.wrapping_add(i) as *mut u32;
        if q.is_aligned() {
            found += 1;
            unsafe {
                *q = 7;
                n = *q;
            }
        }
    }
    (found, n)
}

pub fn case_copy_nonoverlapping_as_bytes() -> u32 {
    let a: [u8; 5] = [0, 1, 2, 3, 4];
    let mut x: u32 = 0;
    unsafe {
        std::ptr::copy_nonoverlapping((&raw const a as *const u8).add(1), &raw mut x as *mut u8, 4);
    }
    x
}

pub fn case_aligned_variables() -> [bool; 4] {
    let x: Aligned = Aligned(1);
    let y: Line = Line { a: [1; 3] };
    let z: Around = Around {
        a: 1,
        b: Aligned(2),
    };
    let a: [Aligned; 2] = [Aligned(1), Aligned(2)];
    [aligned(&x), aligned(&y), aligned(&z.b), aligned(&a[1])]
}

pub fn case_aligned_on_the_heap() -> [bool; 3] {
    let b: Box<Line> = Box::new(Line { a: [1; 3] });
    let v: Vec<Aligned> = vec![Aligned(1), Aligned(2), Aligned(3)];
    [aligned(&*b), aligned(&v[0]), aligned(&v[1])]
}

pub fn case_distance_of_aligned_elements() -> usize {
    let a: [Line; 2] = [Line { a: [1; 3] }, Line { a: [2; 3] }];
    &raw const a[1] as usize - &raw const a[0] as usize
}

pub fn case_every_element_is_aligned() -> bool {
    let a: [(u8, u32); 3] = [(1, 2), (3, 4), (5, 6)];
    let mut all: bool = size_of::<(u8, u32)>() % align_of::<(u8, u32)>() == 0;
    for i in 0..3 {
        all = all && aligned(&a[i]) && aligned(&a[i].1);
    }
    all
}

// Nothing is read, so the pointer may be unaligned.
pub fn case_unaligned_pointer_not_used() -> bool {
    let x: [u32; 2] = [1, 2];
    let p: *const u32 = (&raw const x as *const u8).wrapping_add(1) as *const u32;
    let q: *const u32 = unsafe { &raw const *p };
    p == q && !p.is_aligned()
}

pub fn case_larger_alignment_than_needed() -> bool {
    let a: Aligned = Aligned(1);
    let p: *const u64 = &raw const a as *const u64;
    p.is_aligned()
}
