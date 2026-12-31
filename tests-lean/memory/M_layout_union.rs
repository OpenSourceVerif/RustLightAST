// M. size and alignment of unions

use std::mem::{ManuallyDrop, align_of, offset_of, size_of};

union IntOrByte {
    i: u32,
    b: u8,
}

union IntOrBytes {
    i: u32,
    b: [u8; 5],
}

#[repr(C)]
union C {
    a: u16,
    b: [u8; 3],
}

union One {
    a: u64,
}

union Units {
    a: (),
    b: [u16; 0],
}

union Owner {
    b: ManuallyDrop<Box<i32>>,
    n: u8,
}

union Flag {
    a: bool,
}

union Any<T: Copy> {
    value: T,
    nothing: (),
}

union Pairs {
    a: (u8, u32),
    b: (u16, u16),
}

#[repr(C)]
struct Tagged {
    tag: u8,
    value: IntOrByte,
}

#[repr(C)]
union Overlay {
    whole: [u32; 2],
    parts: (u8, u8),
    one: Tagged2,
}

#[derive(Clone, Copy)]
#[repr(C)]
struct Tagged2 {
    a: u8,
    b: u64,
}

#[repr(C, packed)]
union Packed {
    a: u32,
    b: [u8; 6],
}

#[repr(align(16))]
union Aligned {
    a: u32,
}

fn layout<T>() -> (usize, usize) {
    (size_of::<T>(), align_of::<T>())
}

pub fn case_largest_field() -> [(usize, usize); 3] {
    [layout::<IntOrByte>(), layout::<Owner>(), layout::<Pairs>()]
}

// The size is a multiple of the alignment.
pub fn case_padding_at_the_end() -> [(usize, usize); 3] {
    [layout::<IntOrBytes>(), layout::<C>(), layout::<Overlay>()]
}

pub fn case_one_field() -> [(usize, usize); 2] {
    [layout::<One>(), layout::<Units>()]
}

pub fn case_generic() -> [(usize, usize); 3] {
    [
        layout::<Any<u16>>(),
        layout::<Any<(u8, u64)>>(),
        layout::<Any<&str>>(),
    ]
}

pub fn case_in_other_types() -> [(usize, usize); 3] {
    [
        layout::<Tagged>(),
        layout::<[C; 3]>(),
        layout::<(IntOrBytes, u8)>(),
    ]
}

// A union has no value that is missing.
pub fn case_in_an_option() -> [(usize, usize); 4] {
    [
        layout::<Option<IntOrByte>>(),
        layout::<Option<Flag>>(),
        layout::<Option<Owner>>(),
        layout::<Option<Units>>(),
    ]
}

pub fn case_packed_and_aligned() -> [(usize, usize); 2] {
    [layout::<Packed>(), layout::<Aligned>()]
}

pub fn case_offsets() -> [usize; 3] {
    [
        offset_of!(C, a),
        offset_of!(C, b),
        offset_of!(Tagged, value),
    ]
}
