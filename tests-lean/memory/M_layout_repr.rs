// M. size and alignment of structs with repr

use std::marker::PhantomData;
use std::mem::{align_of, align_of_val, size_of, size_of_val};

// In a struct with repr(C) the fields stay in their order.
#[repr(C)]
struct Two {
    a: u8,
    b: u32,
}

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
struct NoGaps {
    a: u64,
    b: u32,
    c: u16,
    d: u8,
    e: u8,
}

#[repr(C)]
struct WithU128 {
    a: u8,
    b: u128,
}

#[repr(C)]
struct Nested {
    a: u8,
    b: Three,
    c: u8,
}

#[repr(C)]
struct WithArray {
    a: u8,
    b: [u16; 3],
    c: u32,
}

#[repr(C)]
struct WithUnits {
    a: u8,
    b: (),
    c: [u32; 0],
}

#[repr(C)]
struct Fields(u16, u64, u16);

#[repr(C)]
struct NoFields;

#[repr(C)]
struct Header {
    kind: u8,
    next: *const Header,
    len: usize,
    last: bool,
}

#[repr(C)]
struct WithOptions<'a> {
    a: Option<u8>,
    b: Option<&'a u8>,
    c: Option<bool>,
}

#[repr(C)]
struct Pair<A, B> {
    a: A,
    b: B,
}

struct OfC {
    a: u8,
    b: Three,
    c: u8,
}

#[repr(packed)]
struct Packed {
    a: u8,
    b: u32,
    c: u16,
}

#[repr(C, packed)]
struct PackedC {
    a: u8,
    b: u64,
}

#[repr(packed(2))]
struct PackedTwo {
    a: u8,
    b: u32,
    c: u8,
}

#[repr(C, packed(2))]
struct PackedTwoC {
    a: u8,
    b: u32,
    c: u8,
}

// Never more than what the fields have.
#[repr(C, packed(8))]
struct PackedEight {
    a: u8,
    b: u16,
    c: u8,
}

#[repr(C, packed(4))]
struct PackedFour {
    a: u8,
    b: u64,
    c: u16,
}

#[repr(C)]
struct AroundPacked {
    a: u8,
    b: PackedC,
    c: u16,
}

#[repr(C, packed)]
struct PackedAround {
    a: u8,
    b: Three,
}

#[repr(packed)]
struct PackedPair<A, B> {
    a: A,
    b: B,
}

#[repr(align(16))]
struct Aligned {
    a: u8,
}

#[repr(align(16))]
struct AlignedMore {
    a: [u8; 17],
}

#[repr(C, align(8))]
struct AlignedC {
    a: u8,
    b: u32,
    c: u8,
}

// Less than what the field has changes nothing.
#[repr(align(2))]
struct AlignedLess {
    a: u64,
}

#[repr(align(32))]
struct AlignedUnit;

#[repr(align(128))]
struct CacheLine(u64);

#[repr(C)]
struct AroundAligned {
    a: u8,
    b: Aligned,
    c: u8,
}

#[repr(align(4))]
struct AlignedBytes([u8; 6]);

#[repr(transparent)]
struct Meters(u32);

#[repr(transparent)]
struct Owner(Box<i32>);

#[repr(transparent)]
struct Tagged<T> {
    value: T,
    kind: PhantomData<u64>,
}

fn layout<T>() -> (usize, usize) {
    (size_of::<T>(), align_of::<T>())
}

pub fn case_c() -> [(usize, usize); 5] {
    [
        layout::<Two>(),
        layout::<Three>(),
        layout::<Gaps>(),
        layout::<NoGaps>(),
        layout::<WithU128>(),
    ]
}

pub fn case_c_in_c() -> [(usize, usize); 2] {
    [layout::<Nested>(), layout::<[Three; 3]>()]
}

pub fn case_c_with_an_array() -> (usize, usize) {
    layout::<WithArray>()
}

pub fn case_c_with_units() -> [(usize, usize); 2] {
    [layout::<WithUnits>(), layout::<NoFields>()]
}

pub fn case_c_without_names() -> (usize, usize) {
    layout::<Fields>()
}

pub fn case_c_with_pointers() -> [(usize, usize); 2] {
    [layout::<Header>(), layout::<WithOptions>()]
}

pub fn case_c_generic() -> [(usize, usize); 5] {
    [
        layout::<Pair<u8, u32>>(),
        layout::<Pair<u32, u8>>(),
        layout::<Pair<Pair<u8, u16>, u8>>(),
        layout::<Pair<u8, Pair<u8, u64>>>(),
        layout::<Pair<(), Vec<u8>>>(),
    ]
}

pub fn case_c_in_an_ordinary_struct() -> (usize, usize) {
    layout::<OfC>()
}

pub fn case_c_in_an_option() -> [(usize, usize); 3] {
    [
        layout::<Option<Three>>(),
        layout::<Option<Pair<u32, bool>>>(),
        layout::<Option<Header>>(),
    ]
}

pub fn case_packed() -> [(usize, usize); 2] {
    [layout::<Packed>(), layout::<PackedC>()]
}

pub fn case_packed_two() -> [(usize, usize); 2] {
    [layout::<PackedTwo>(), layout::<PackedTwoC>()]
}

pub fn case_packed_more() -> [(usize, usize); 2] {
    [layout::<PackedFour>(), layout::<PackedEight>()]
}

pub fn case_packed_in_a_struct() -> (usize, usize) {
    layout::<AroundPacked>()
}

// The struct inside keeps its padding.
pub fn case_struct_in_packed() -> (usize, usize) {
    layout::<PackedAround>()
}

pub fn case_packed_generic() -> [(usize, usize); 3] {
    [
        layout::<PackedPair<u8, u64>>(),
        layout::<PackedPair<&u8, bool>>(),
        layout::<PackedPair<(u8, u32), u8>>(),
    ]
}

pub fn case_packed_in_arrays_and_options() -> [(usize, usize); 3] {
    [
        layout::<[Packed; 3]>(),
        layout::<Option<Packed>>(),
        layout::<Option<PackedPair<u32, bool>>>(),
    ]
}

pub fn case_aligned() -> [(usize, usize); 6] {
    [
        layout::<Aligned>(),
        layout::<AlignedMore>(),
        layout::<AlignedC>(),
        layout::<AlignedLess>(),
        layout::<AlignedBytes>(),
        layout::<CacheLine>(),
    ]
}

pub fn case_aligned_unit() -> [(usize, usize); 2] {
    [layout::<AlignedUnit>(), layout::<(AlignedUnit, u8)>()]
}

pub fn case_aligned_in_other_types() -> [(usize, usize); 5] {
    [
        layout::<AroundAligned>(),
        layout::<[Aligned; 3]>(),
        layout::<(Aligned, u8)>(),
        layout::<Option<Aligned>>(),
        layout::<Box<Aligned>>(),
    ]
}

pub fn case_transparent() -> [(usize, usize); 4] {
    [
        layout::<Meters>(),
        layout::<Owner>(),
        layout::<Tagged<u16>>(),
        layout::<Tagged<&str>>(),
    ]
}

// The niche is the one of the field.
pub fn case_transparent_in_an_option() -> [(usize, usize); 4] {
    [
        layout::<Option<Meters>>(),
        layout::<Option<Owner>>(),
        layout::<Option<Tagged<bool>>>(),
        layout::<Option<Tagged<&u8>>>(),
    ]
}

pub fn case_values() -> [usize; 4] {
    let a: Aligned = Aligned { a: 1 };
    let p: Packed = Packed { a: 1, b: 2, c: 3 };
    [
        size_of_val(&a),
        align_of_val(&a),
        size_of_val(&p),
        align_of_val(&p),
    ]
}
