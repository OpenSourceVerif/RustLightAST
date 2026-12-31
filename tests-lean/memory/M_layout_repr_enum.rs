// M. size and alignment of enums with discriminants or repr

use std::mem::{align_of, size_of};

enum Small {
    A = 0,
    B = 255,
}

enum Signed {
    A = -1,
    B = 127,
}

// No byte has both values.
enum SignedAndLarge {
    A = -1,
    B = 128,
}

enum Large {
    A = 1,
    B = 256,
}

enum Larger {
    A,
    B = 65536,
}

enum Largest {
    A,
    B = 0x1_0000_0000,
}

// One variant needs no tag, whatever its number is.
enum OnlyLarge {
    A = 70000,
}

enum AfterLarge {
    A = 255,
    B,
}

#[repr(u8)]
enum U8 {
    A,
    B,
}

#[repr(u8)]
enum U8One {
    A,
}

#[repr(i16)]
enum I16 {
    A,
    B,
    C,
}

#[repr(u32)]
enum U32 {
    A = 7,
    B = 9,
}

#[repr(u64)]
enum U64 {
    A,
}

#[repr(isize)]
enum Isize {
    A = -1,
    B,
}

#[repr(C)]
enum C {
    A,
    B,
}

#[repr(C)]
enum COne {
    A,
}

// Every variant is a struct that begins with the tag.
#[repr(u8)]
enum Fields {
    A(u32),
    B(u8),
    C,
}

#[repr(u8)]
enum Two {
    A(u8, u32),
    B(u8),
}

// The tag, and after it the union of the variants.
#[repr(C, u8)]
enum TwoC {
    A(u8, u32),
    B(u8),
}

// The tag has the size of an int in C.
#[repr(C)]
enum TwoInt {
    A(u8, u32),
    B(u8),
}

#[repr(C)]
enum Bytes {
    A(u8),
    B([u8; 3]),
}

#[repr(u8)]
enum OrderKept {
    A(u8, u32, u8),
}

#[repr(u16)]
enum Named {
    Point { x: u8, y: u8 },
    Line { from: u32, to: u32 },
    Nothing,
}

#[repr(C, u16)]
enum WithPointer<'a> {
    A(&'a u8),
    B(bool),
}

#[repr(u8)]
enum Generic<T> {
    None,
    Some(T),
}

#[repr(align(16))]
enum Aligned {
    A(u8),
    B,
}

#[repr(u8, align(8))]
enum AlignedByte {
    A,
    B,
}

fn layout<T>() -> (usize, usize) {
    (size_of::<T>(), align_of::<T>())
}

pub fn case_tag_of_one_byte() -> [(usize, usize); 2] {
    [layout::<Small>(), layout::<Signed>()]
}

pub fn case_tag_of_two_bytes() -> [(usize, usize); 3] {
    [
        layout::<SignedAndLarge>(),
        layout::<Large>(),
        layout::<AfterLarge>(),
    ]
}

pub fn case_larger_tags() -> [(usize, usize); 2] {
    [layout::<Larger>(), layout::<Largest>()]
}

pub fn case_one_variant_with_a_number() -> (usize, usize) {
    layout::<OnlyLarge>()
}

pub fn case_options_with_numbers() -> [usize; 3] {
    [
        size_of::<Option<Signed>>(),
        size_of::<Option<Large>>(),
        size_of::<Option<OnlyLarge>>(),
    ]
}

pub fn case_repr_integer() -> [(usize, usize); 6] {
    [
        layout::<U8>(),
        layout::<U8One>(),
        layout::<I16>(),
        layout::<U32>(),
        layout::<U64>(),
        layout::<Isize>(),
    ]
}

pub fn case_repr_c() -> [(usize, usize); 2] {
    [layout::<C>(), layout::<COne>()]
}

pub fn case_options_of_repr() -> [(usize, usize); 5] {
    [
        layout::<Option<U8>>(),
        layout::<Option<U8One>>(),
        layout::<Option<U32>>(),
        layout::<Option<C>>(),
        layout::<Option<Option<I16>>>(),
    ]
}

pub fn case_repr_integer_with_fields() -> [(usize, usize); 3] {
    [layout::<Fields>(), layout::<Two>(), layout::<Named>()]
}

pub fn case_repr_c_with_fields() -> [(usize, usize); 4] {
    [
        layout::<TwoC>(),
        layout::<TwoInt>(),
        layout::<Bytes>(),
        layout::<WithPointer>(),
    ]
}

pub fn case_order_of_fields_kept() -> (usize, usize) {
    layout::<OrderKept>()
}

// repr(u8) forbids the niche of the reference, but not the one of the tag.
pub fn case_repr_generic() -> [(usize, usize); 4] {
    [
        layout::<Generic<u8>>(),
        layout::<Generic<&u8>>(),
        layout::<Generic<()>>(),
        layout::<Option<Generic<&u8>>>(),
    ]
}

pub fn case_aligned() -> [(usize, usize); 3] {
    [
        layout::<Aligned>(),
        layout::<AlignedByte>(),
        layout::<Option<Aligned>>(),
    ]
}
