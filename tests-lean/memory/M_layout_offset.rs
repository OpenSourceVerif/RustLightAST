// M. offset_of! for structs whose fields stay in their order

use std::mem::{align_of, offset_of, size_of};

#[repr(C)]
struct Three {
    a: u8,
    b: u32,
    c: u8,
}

#[repr(C)]
struct Gaps {
    a: u8,
    b: u16,
    c: u8,
    d: u64,
    e: u8,
}

#[repr(C)]
struct Nested {
    a: u8,
    b: Three,
    c: u16,
}

#[repr(C)]
struct Fields(u16, u64, u8);

#[repr(C)]
struct WithUnits {
    a: u8,
    b: (),
    c: [u32; 0],
    d: u8,
}

#[repr(C)]
struct WithArray {
    a: u8,
    b: [u16; 3],
    c: u32,
}

#[repr(C)]
struct Pair<A, B> {
    a: A,
    b: B,
}

#[repr(C, packed)]
struct Packed {
    a: u8,
    b: u32,
    c: u16,
    d: u64,
}

#[repr(C, packed(2))]
struct PackedTwo {
    a: u8,
    b: u32,
    c: u8,
    d: u16,
}

#[repr(align(16))]
struct Aligned(u8);

#[repr(C)]
struct AroundAligned {
    a: u8,
    b: Aligned,
    c: u8,
}

struct One {
    a: u64,
}

fn second<A, B>() -> usize {
    offset_of!(Pair<A, B>, b)
}

pub fn case_c() -> [usize; 3] {
    [
        offset_of!(Three, a),
        offset_of!(Three, b),
        offset_of!(Three, c),
    ]
}

pub fn case_gaps() -> [usize; 5] {
    [
        offset_of!(Gaps, a),
        offset_of!(Gaps, b),
        offset_of!(Gaps, c),
        offset_of!(Gaps, d),
        offset_of!(Gaps, e),
    ]
}

pub fn case_struct_in_a_struct() -> [usize; 2] {
    [offset_of!(Nested, b), offset_of!(Nested, c)]
}

pub fn case_field_of_a_field() -> [usize; 2] {
    [offset_of!(Nested, b.a), offset_of!(Nested, b.c)]
}

pub fn case_fields_without_names() -> [usize; 3] {
    [
        offset_of!(Fields, 0),
        offset_of!(Fields, 1),
        offset_of!(Fields, 2),
    ]
}

pub fn case_units() -> [usize; 3] {
    [
        offset_of!(WithUnits, b),
        offset_of!(WithUnits, c),
        offset_of!(WithUnits, d),
    ]
}

pub fn case_after_an_array() -> [usize; 2] {
    [offset_of!(WithArray, b), offset_of!(WithArray, c)]
}

pub fn case_generic() -> [usize; 4] {
    [
        offset_of!(Pair<u8, u32>, b),
        second::<u8, u8>(),
        second::<u16, u64>(),
        second::<Vec<u8>, bool>(),
    ]
}

pub fn case_packed() -> [usize; 3] {
    [
        offset_of!(Packed, b),
        offset_of!(Packed, c),
        offset_of!(Packed, d),
    ]
}

pub fn case_packed_two() -> [usize; 3] {
    [
        offset_of!(PackedTwo, b),
        offset_of!(PackedTwo, c),
        offset_of!(PackedTwo, d),
    ]
}

pub fn case_aligned() -> [usize; 2] {
    [offset_of!(AroundAligned, b), offset_of!(AroundAligned, c)]
}

// The only field of a struct is at its start.
pub fn case_one_field() -> usize {
    offset_of!(One, a)
}

// Between the end of one field and the start of the next one is padding.
pub fn case_padding() -> [usize; 2] {
    [
        offset_of!(Three, b) - (offset_of!(Three, a) + size_of::<u8>()),
        size_of::<Three>() - (offset_of!(Three, c) + size_of::<u8>()),
    ]
}

pub fn case_aligned_offsets() -> bool {
    offset_of!(Gaps, b) % align_of::<u16>() == 0 && offset_of!(Gaps, d) % align_of::<u64>() == 0
}
