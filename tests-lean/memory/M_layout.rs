// M. size and alignment of types, without enums and attributes

use std::cell::{Cell, RefCell, UnsafeCell};
use std::marker::PhantomData;
use std::mem::{ManuallyDrop, MaybeUninit, align_of, align_of_val, size_of, size_of_val};
use std::ptr::NonNull;
use std::rc::{Rc, Weak};

struct Unit;

struct Braces {}

struct Newtype(u32);

struct Two {
    a: u8,
    b: u32,
}

struct Three {
    a: u8,
    b: u32,
    c: u8,
}

struct Four {
    a: u8,
    b: u16,
    c: u8,
    d: u32,
}

struct Falling {
    a: u64,
    b: u32,
    c: u16,
    d: u8,
}

struct Rising {
    a: u8,
    b: u16,
    c: u32,
    d: u64,
}

struct Mixed {
    a: bool,
    b: char,
    c: bool,
    d: u16,
    e: u64,
    f: bool,
}

struct Wide {
    a: u8,
    b: u128,
}

struct Outer {
    a: u8,
    b: Three,
    c: u8,
}

struct WithArray {
    n: u16,
    bytes: [u8; 5],
}

struct WithUnit {
    a: u16,
    u: Unit,
    b: (),
}

struct Empty64 {
    a: [u64; 0],
    b: u8,
}

struct Node {
    value: i32,
    next: *mut Node,
}

struct Parts<'a> {
    name: &'a str,
    items: &'a [u16],
    first: &'a u16,
}

struct Pair<A, B> {
    a: A,
    b: B,
}

struct Marked<T> {
    n: u32,
    kind: PhantomData<T>,
}

struct Buffer<T> {
    items: [T; 4],
    len: u8,
}

fn layout<T>() -> (usize, usize) {
    (size_of::<T>(), align_of::<T>())
}

fn layout_of_slice<T>(x: &[T]) -> (usize, usize) {
    (size_of_val(x), align_of_val(x))
}

fn layout_of_str(x: &str) -> (usize, usize) {
    (size_of_val(x), align_of_val(x))
}

fn sizes_with<T>() -> [usize; 4] {
    [
        size_of::<T>(),
        size_of::<[T; 3]>(),
        size_of::<(T, u8)>(),
        size_of::<Pair<T, T>>(),
    ]
}

pub fn case_size_of() -> usize {
    size_of::<u32>()
}

pub fn case_align_of() -> usize {
    align_of::<u16>()
}

pub fn case_unsigned_integers() -> [(usize, usize); 6] {
    [
        layout::<u8>(),
        layout::<u16>(),
        layout::<u32>(),
        layout::<u64>(),
        layout::<u128>(),
        layout::<usize>(),
    ]
}

pub fn case_signed_integers() -> [(usize, usize); 6] {
    [
        layout::<i8>(),
        layout::<i16>(),
        layout::<i32>(),
        layout::<i64>(),
        layout::<i128>(),
        layout::<isize>(),
    ]
}

pub fn case_bool_char_unit() -> [(usize, usize); 3] {
    [layout::<bool>(), layout::<char>(), layout::<()>()]
}

pub fn case_tuples_of_two() -> [(usize, usize); 6] {
    [
        layout::<(u8, u8)>(),
        layout::<(u8, u16)>(),
        layout::<(u8, u32)>(),
        layout::<(u64, u8)>(),
        layout::<(u8, u128)>(),
        layout::<(bool, char)>(),
    ]
}

pub fn case_tuple_of_one() -> [(usize, usize); 2] {
    [layout::<(u8,)>(), layout::<(u64,)>()]
}

// The fields are put into an order without gaps.
pub fn case_tuples_of_more() -> [(usize, usize); 5] {
    [
        layout::<(u8, u32, u8)>(),
        layout::<(u8, u32, u8, u16)>(),
        layout::<(u8, u16, u8, u16, u8)>(),
        layout::<(u32, u64, u32)>(),
        layout::<(u8, u8, u8, u16)>(),
    ]
}

// The padding at the end of the inner tuple is not used for the outer one.
pub fn case_nested_tuples() -> [(usize, usize); 4] {
    [
        layout::<((u8, u32), u8)>(),
        layout::<(u8, (u8, u32))>(),
        layout::<((u8, u16), (u8, u16))>(),
        layout::<(((u8, u16), u8), u32)>(),
    ]
}

pub fn case_tuples_with_units() -> [(usize, usize); 4] {
    [
        layout::<((), u8)>(),
        layout::<((), ())>(),
        layout::<(u16, (), u8)>(),
        layout::<((), [u32; 0], u8)>(),
    ]
}

pub fn case_arrays() -> [(usize, usize); 6] {
    [
        layout::<[u8; 3]>(),
        layout::<[u16; 5]>(),
        layout::<[u32; 3]>(),
        layout::<[bool; 7]>(),
        layout::<[u128; 2]>(),
        layout::<[char; 1]>(),
    ]
}

pub fn case_arrays_without_elements() -> [(usize, usize); 4] {
    [
        layout::<[u8; 0]>(),
        layout::<[u32; 0]>(),
        layout::<[u128; 0]>(),
        layout::<[[u16; 0]; 5]>(),
    ]
}

pub fn case_arrays_of_units() -> [(usize, usize); 2] {
    [layout::<[(); 5]>(), layout::<[Unit; 100]>()]
}

pub fn case_arrays_of_arrays() -> [(usize, usize); 3] {
    [
        layout::<[[u16; 2]; 3]>(),
        layout::<[[u8; 3]; 3]>(),
        layout::<[[[u8; 2]; 2]; 2]>(),
    ]
}

// Every element is padded, the last one too.
pub fn case_arrays_of_padded_elements() -> [(usize, usize); 4] {
    [
        layout::<[(u8, u32); 2]>(),
        layout::<[Two; 3]>(),
        layout::<[Three; 3]>(),
        layout::<[(u16, u8); 4]>(),
    ]
}

pub fn case_structs_without_fields() -> [(usize, usize); 2] {
    [layout::<Unit>(), layout::<Braces>()]
}

pub fn case_structs() -> [(usize, usize); 7] {
    [
        layout::<Newtype>(),
        layout::<Two>(),
        layout::<Three>(),
        layout::<Four>(),
        layout::<Falling>(),
        layout::<Rising>(),
        layout::<Mixed>(),
    ]
}

pub fn case_struct_with_u128() -> (usize, usize) {
    layout::<Wide>()
}

pub fn case_struct_in_a_struct() -> (usize, usize) {
    layout::<Outer>()
}

pub fn case_struct_with_an_array() -> (usize, usize) {
    layout::<WithArray>()
}

pub fn case_struct_with_units() -> (usize, usize) {
    layout::<WithUnit>()
}

// No bytes, but the alignment counts.
pub fn case_struct_with_an_empty_array() -> (usize, usize) {
    layout::<Empty64>()
}

pub fn case_struct_with_a_pointer_to_itself() -> (usize, usize) {
    layout::<Node>()
}

pub fn case_struct_with_references() -> (usize, usize) {
    layout::<Parts>()
}

pub fn case_thin_pointers() -> [(usize, usize); 7] {
    [
        layout::<&u8>(),
        layout::<&mut u128>(),
        layout::<*const u16>(),
        layout::<*mut ()>(),
        layout::<&[u8; 100]>(),
        layout::<&&str>(),
        layout::<*const Outer>(),
    ]
}

// A pointer to a slice has a length besides the address.
pub fn case_fat_pointers() -> [(usize, usize); 6] {
    [
        layout::<&[u8]>(),
        layout::<&mut [u64]>(),
        layout::<&str>(),
        layout::<*const [u32]>(),
        layout::<*mut [()]>(),
        layout::<&[&str]>(),
    ]
}

pub fn case_pointers_to_closures() -> [(usize, usize); 2] {
    [layout::<&dyn Fn(i32) -> i32>(), layout::<Box<dyn Fn()>>()]
}

pub fn case_boxes() -> [(usize, usize); 4] {
    [
        layout::<Box<u8>>(),
        layout::<Box<[u8; 100]>>(),
        layout::<Box<Box<i32>>>(),
        layout::<Box<[i32]>>(),
    ]
}

pub fn case_shared_owners() -> [(usize, usize); 4] {
    [
        layout::<Rc<u8>>(),
        layout::<Weak<u8>>(),
        layout::<Rc<RefCell<i32>>>(),
        layout::<Rc<[i32]>>(),
    ]
}

pub fn case_growing_containers() -> [(usize, usize); 4] {
    [
        layout::<Vec<u8>>(),
        layout::<Vec<u128>>(),
        layout::<Vec<()>>(),
        layout::<String>(),
    ]
}

pub fn case_cells() -> [(usize, usize); 4] {
    [
        layout::<Cell<u8>>(),
        layout::<Cell<i32>>(),
        layout::<UnsafeCell<u16>>(),
        layout::<Cell<(u8, u16)>>(),
    ]
}

// A RefCell counts its borrows in an isize.
pub fn case_ref_cells() -> [(usize, usize); 5] {
    [
        layout::<RefCell<()>>(),
        layout::<RefCell<u8>>(),
        layout::<RefCell<i32>>(),
        layout::<RefCell<u64>>(),
        layout::<RefCell<u128>>(),
    ]
}

pub fn case_maybe_uninit() -> [(usize, usize); 4] {
    [
        layout::<MaybeUninit<u8>>(),
        layout::<MaybeUninit<u32>>(),
        layout::<MaybeUninit<[u16; 3]>>(),
        layout::<[MaybeUninit<Two>; 2]>(),
    ]
}

pub fn case_manually_drop() -> [(usize, usize); 3] {
    [
        layout::<ManuallyDrop<u64>>(),
        layout::<ManuallyDrop<Box<i32>>>(),
        layout::<ManuallyDrop<Three>>(),
    ]
}

pub fn case_nonnull() -> [(usize, usize); 3] {
    [
        layout::<NonNull<u8>>(),
        layout::<NonNull<Outer>>(),
        layout::<NonNull<[u8]>>(),
    ]
}

pub fn case_generic_struct() -> [(usize, usize); 6] {
    [
        layout::<Pair<u8, u8>>(),
        layout::<Pair<u8, u64>>(),
        layout::<Pair<u32, ()>>(),
        layout::<Pair<Pair<u8, u16>, u8>>(),
        layout::<Pair<&u8, bool>>(),
        layout::<Pair<Vec<u8>, char>>(),
    ]
}

pub fn case_phantom_data() -> [(usize, usize); 3] {
    [
        layout::<PhantomData<u64>>(),
        layout::<Marked<u64>>(),
        layout::<Marked<Vec<u8>>>(),
    ]
}

pub fn case_generic_array_in_a_struct() -> [(usize, usize); 3] {
    [
        layout::<Buffer<u8>>(),
        layout::<Buffer<u32>>(),
        layout::<Buffer<(u8, u16)>>(),
    ]
}

pub fn case_sizes_in_a_generic_function() -> [[usize; 4]; 3] {
    [
        sizes_with::<u8>(),
        sizes_with::<u32>(),
        sizes_with::<(u16, u8)>(),
    ]
}

pub fn case_size_of_values() -> [usize; 5] {
    let a: [u16; 3] = [1, 2, 3];
    let t: (u8, u32) = (1, 2);
    let s: Falling = Falling {
        a: 1,
        b: 2,
        c: 3,
        d: 4,
    };
    [
        size_of_val(&7u8),
        size_of_val(&a),
        size_of_val(&a[0]),
        size_of_val(&t),
        size_of_val(&s),
    ]
}

pub fn case_align_of_values() -> [usize; 4] {
    let a: [u16; 3] = [1, 2, 3];
    let s: Falling = Falling {
        a: 1,
        b: 2,
        c: 3,
        d: 4,
    };
    [
        align_of_val(&a),
        align_of_val(&s),
        align_of_val(&s.b),
        align_of_val(&s.d),
    ]
}

// The size of a slice is the one of its elements.
pub fn case_values_of_slices() -> [(usize, usize); 4] {
    let a: [u32; 5] = [1, 2, 3, 4, 5];
    let v: Vec<u16> = vec![1, 2, 3];
    [
        layout_of_slice(&a[1..3]),
        layout_of_slice(&a[2..2]),
        layout_of_slice(&a),
        layout_of_slice(&v),
    ]
}

pub fn case_values_of_str() -> [(usize, usize); 3] {
    let s: String = String::from("four");
    [
        layout_of_str("hello"),
        layout_of_str(""),
        layout_of_str(&s[1..]),
    ]
}

// Not the thing behind the reference, but the reference.
pub fn case_reference_to_a_reference() -> [usize; 4] {
    let a: [u8; 5] = [0; 5];
    let r: &[u8; 5] = &a;
    let s: &[u8] = &a;
    [
        size_of_val(r),
        size_of_val(&r),
        size_of_val(s),
        size_of_val(&s),
    ]
}

pub fn case_value_in_a_box() -> [usize; 4] {
    let b: Box<[u16; 4]> = Box::new([0; 4]);
    let c: Box<[u16]> = Box::new([0; 5]);
    [
        size_of_val(&b),
        size_of_val(&*b),
        size_of_val(&c),
        size_of_val(&*c),
    ]
}

// A closure is a struct of what it captures.
pub fn case_closures() -> [usize; 4] {
    let x: u32 = 1;
    let y: u8 = 2;
    let nothing = |z: u32| z + 1;
    let by_reference = |z: u32| x + z;
    let by_value = move |z: u32| x + z;
    let two = move || x + y as u32;
    [
        size_of_val(&nothing),
        size_of_val(&by_reference),
        size_of_val(&by_value),
        size_of_val(&two),
    ]
}

pub fn case_number_of_elements() -> usize {
    let a: [u32; 7] = [0; 7];
    size_of_val(&a) / size_of::<u32>()
}
