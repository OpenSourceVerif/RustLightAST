// M. transmute and transmute_copy

use std::mem::{ManuallyDrop, MaybeUninit, transmute, transmute_copy};
use std::ptr::NonNull;

#[derive(Clone, Copy)]
#[repr(C)]
struct Halves {
    a: u16,
    b: u16,
}

#[repr(C)]
struct Point {
    x: i32,
    y: i32,
    z: i32,
}

#[repr(u8)]
#[derive(Clone, Copy)]
enum Color {
    Red,
    Green,
    Blue,
}

#[repr(transparent)]
struct Meters(u32);

struct Unit;

fn number(c: Color) -> i32 {
    match c {
        Color::Red => 1,
        Color::Green => 2,
        Color::Blue => 3,
    }
}

pub fn case_array_to_integer() -> u32 {
    let a: [u8; 4] = [1, 2, 3, 4];
    unsafe { transmute::<[u8; 4], u32>(a) }
}

pub fn case_integer_to_array() -> [u8; 8] {
    unsafe { transmute::<u64, [u8; 8]>(0x0807060504030201) }
}

pub fn case_array_to_array() -> [u32; 2] {
    let a: [u16; 4] = [1, 2, 3, 4];
    unsafe { transmute::<[u16; 4], [u32; 2]>(a) }
}

pub fn case_nested_array_to_flat() -> [u8; 4] {
    let a: [[u8; 2]; 2] = [[1, 2], [3, 4]];
    unsafe { transmute::<[[u8; 2]; 2], [u8; 4]>(a) }
}

pub fn case_other_sign() -> [i8; 2] {
    let a: [u8; 2] = [255, 127];
    unsafe { transmute::<[u8; 2], [i8; 2]>(a) }
}

// The types come from the annotations.
pub fn case_types_inferred() -> i64 {
    let x: u64 = 0xffff_ffff_ffff_ffff;
    let y: i64 = unsafe { transmute(x) };
    y
}

pub fn case_struct_to_array() -> [i32; 3] {
    let p: Point = Point { x: 1, y: 2, z: 3 };
    unsafe { transmute::<Point, [i32; 3]>(p) }
}

pub fn case_array_to_struct() -> i32 {
    let p: Point = unsafe { transmute::<[i32; 3], Point>([1, 2, 3]) };
    p.x * 100 + p.y * 10 + p.z
}

pub fn case_struct_to_integer() -> u32 {
    let h: Halves = Halves {
        a: 0x0201,
        b: 0x0403,
    };
    unsafe { transmute::<Halves, u32>(h) }
}

pub fn case_integer_to_struct() -> [u16; 2] {
    let h: Halves = unsafe { transmute::<u32, Halves>(0x04030201) };
    [h.a, h.b]
}

pub fn case_transparent() -> [u32; 2] {
    let m: Meters = unsafe { transmute::<u32, Meters>(5) };
    let n: u32 = m.0 + 1;
    [n, unsafe { transmute::<Meters, u32>(m) }]
}

pub fn case_integer_to_char() -> bool {
    let c: char = unsafe { transmute::<u32, char>(0x78) };
    c == 'x'
}

pub fn case_char_to_integer() -> u32 {
    unsafe { transmute::<char, u32>('a') }
}

pub fn case_byte_to_bool() -> [bool; 2] {
    unsafe { transmute::<[u8; 2], [bool; 2]>([1, 0]) }
}

pub fn case_bool_to_byte() -> u8 {
    unsafe { transmute::<bool, u8>(true) }
}

pub fn case_byte_to_enum() -> i32 {
    number(unsafe { transmute::<u8, Color>(2) })
}

pub fn case_enum_to_byte() -> u8 {
    unsafe { transmute::<Color, u8>(Color::Green) }
}

// The value None is the null pointer.
pub fn case_option_of_box_to_pointer() -> i32 {
    let b: Option<Box<i32>> = Some(Box::new(5));
    let p: *mut i32 = unsafe { transmute::<Option<Box<i32>>, *mut i32>(b) };
    let q: *mut i32 = unsafe { transmute::<Option<Box<i32>>, *mut i32>(None) };
    let c: Box<i32> = unsafe { Box::from_raw(p) };
    if q.is_null() { *c } else { 0 }
}

pub fn case_pointer_to_option_of_box() -> i32 {
    let p: *mut i32 = Box::into_raw(Box::new(5));
    let b: Option<Box<i32>> = unsafe { transmute::<*mut i32, Option<Box<i32>>>(p) };
    let c: Option<Box<i32>> =
        unsafe { transmute::<*mut i32, Option<Box<i32>>>(std::ptr::null_mut()) };
    match (b, c) {
        (Some(x), None) => *x,
        _ => 0,
    }
}

pub fn case_option_of_reference_to_pointer() -> i32 {
    let x: i32 = 5;
    let p: *const i32 = unsafe { transmute::<Option<&i32>, *const i32>(Some(&x)) };
    let q: *const i32 = unsafe { transmute::<Option<&i32>, *const i32>(None) };
    if q.is_null() { unsafe { *p } } else { 0 }
}

pub fn case_pointer_to_option_of_reference() -> [bool; 2] {
    let x: i32 = 5;
    let r: Option<&i32> = unsafe { transmute::<*const i32, Option<&i32>>(&raw const x) };
    let s: Option<&i32> = unsafe { transmute::<*const i32, Option<&i32>>(std::ptr::null()) };
    [r.is_some(), s.is_some()]
}

pub fn case_option_of_nonnull() -> i32 {
    let mut x: i32 = 5;
    let n: Option<NonNull<i32>> = NonNull::new(&raw mut x);
    let p: *mut i32 = unsafe { transmute::<Option<NonNull<i32>>, *mut i32>(n) };
    unsafe {
        *p += 1;
    }
    let none: Option<NonNull<i32>> = unsafe { transmute::<usize, Option<NonNull<i32>>>(0) };
    if none.is_none() { x } else { 0 }
}

pub fn case_reference_to_pointer() -> i32 {
    let x: i32 = 5;
    let p: *const i32 = unsafe { transmute::<&i32, *const i32>(&x) };
    unsafe { *p }
}

pub fn case_pointer_to_reference() -> i32 {
    let mut x: i32 = 5;
    let r: &mut i32 = unsafe { transmute::<*mut i32, &mut i32>(&raw mut x) };
    *r += 1;
    x
}

pub fn case_reference_to_another_type() -> u32 {
    let x: [u16; 2] = [1, 2];
    let r: &Halves = unsafe { transmute::<&[u16; 2], &Halves>(&x) };
    r.a as u32 * 10 + r.b as u32
}

// Only the borrow checker looks at lifetimes.
pub fn case_longer_lifetime() -> i32 {
    fn longer<'a, 'b>(r: &'a i32) -> &'b i32 {
        unsafe { transmute::<&'a i32, &'b i32>(r) }
    }
    let b: Box<i32> = Box::new(5);
    let r: &i32 = longer(&b);
    *r + 1
}

pub fn case_box_to_pointer() -> i32 {
    let p: *mut i32 = unsafe { transmute::<Box<i32>, *mut i32>(Box::new(5)) };
    let b: Box<i32> = unsafe { transmute::<*mut i32, Box<i32>>(p) };
    *b
}

pub fn case_array_of_boxes() -> i32 {
    let a: [Box<i32>; 2] = [Box::new(1), Box::new(2)];
    let p: [*mut i32; 2] = unsafe { transmute::<[Box<i32>; 2], [*mut i32; 2]>(a) };
    let b: Box<i32> = unsafe { Box::from_raw(p[1]) };
    let c: Box<i32> = unsafe { Box::from_raw(p[0]) };
    *b * 10 + *c
}

pub fn case_maybe_uninit_to_value() -> [i32; 2] {
    let mut a: [MaybeUninit<i32>; 2] = [MaybeUninit::uninit(); 2];
    a[1].write(2);
    a[0].write(1);
    unsafe { transmute::<[MaybeUninit<i32>; 2], [i32; 2]>(a) }
}

pub fn case_bytes_of_maybe_uninit() -> u32 {
    let mut a: [MaybeUninit<u8>; 4] = [MaybeUninit::uninit(); 4];
    for i in 0..4 {
        a[i].write(i as u8);
    }
    unsafe { transmute::<[MaybeUninit<u8>; 4], u32>(a) }
}

pub fn case_out_of_manually_drop() -> i32 {
    let m: ManuallyDrop<Box<i32>> = ManuallyDrop::new(Box::new(5));
    let b: Box<i32> = unsafe { transmute::<ManuallyDrop<Box<i32>>, Box<i32>>(m) };
    *b
}

pub fn case_no_bytes() {
    let _u: Unit = unsafe { transmute::<(), Unit>(()) };
    unsafe { transmute::<Unit, ()>(Unit) }
}

pub fn case_copy_of_the_same_size() -> u32 {
    let a: [u8; 4] = [1, 2, 3, 4];
    unsafe { transmute_copy::<[u8; 4], u32>(&a) }
}

// It reads only as many bytes as the result has.
pub fn case_copy_of_the_start() -> [i32; 2] {
    let p: Point = Point { x: 1, y: 2, z: 3 };
    unsafe { transmute_copy::<Point, [i32; 2]>(&p) }
}

pub fn case_copy_of_an_owner() -> i32 {
    let m: ManuallyDrop<Box<i32>> = ManuallyDrop::new(Box::new(5));
    let b: Box<i32> = unsafe { transmute_copy::<ManuallyDrop<Box<i32>>, Box<i32>>(&m) };
    *b
}
