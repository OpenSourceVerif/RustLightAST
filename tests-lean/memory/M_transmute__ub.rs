// M. transmute to values that the type does not have

use std::mem::{MaybeUninit, transmute, transmute_copy};
use std::ptr::NonNull;

#[repr(u8)]
#[derive(Clone, Copy)]
enum Color {
    Red,
    Green,
}

#[repr(i8)]
#[derive(Clone, Copy)]
enum Sign {
    Minus = -1,
    Plus = 1,
}

#[repr(u8)]
#[derive(Clone, Copy)]
enum FromOne {
    A = 1,
    B,
}

#[derive(Clone, Copy)]
#[repr(C)]
struct Padding {
    a: u8,
    b: u16,
}

// expect: ub invalid
pub fn case_bool_in_an_array() {
    let _b: [bool; 2] = unsafe { transmute::<u16, [bool; 2]>(0x0201) };
}

// expect: ub invalid
pub fn case_char_too_large() {
    let _c: char = unsafe { transmute::<u32, char>(0x110000) };
}

// The numbers from 0xd800 to 0xdfff are no characters.
// expect: ub invalid
pub fn case_char_from_a_surrogate() {
    let _c: char = unsafe { transmute::<u32, char>(0xd800) };
}

// expect: ub invalid
pub fn case_enum() {
    let _c: Color = unsafe { transmute::<u8, Color>(2) };
}

// Zero is between the two discriminants.
// expect: ub invalid
pub fn case_enum_with_a_gap() {
    let _s: Sign = unsafe { transmute::<i8, Sign>(0) };
}

// expect: ub invalid
pub fn case_nonnull_from_zero() {
    let _p: NonNull<i32> = unsafe { transmute::<usize, NonNull<i32>>(0) };
}

// expect: ub null
pub fn case_reference_from_zero() {
    let _r: &i32 = unsafe { transmute::<usize, &i32>(0) };
}

// expect: ub null
pub fn case_reference_from_a_number() {
    let _r: &i32 = unsafe { transmute::<usize, &i32>(64) };
}

// expect: ub null
pub fn case_box_from_null() {
    let _b: Box<i32> = unsafe { transmute::<*mut i32, Box<i32>>(std::ptr::null_mut()) };
}

// A pointer that became a number leads nowhere any more.
// expect: ub null
pub fn case_pointer_as_a_number_and_back() -> i32 {
    let x: i32 = 5;
    let n: usize = unsafe { transmute::<*const i32, usize>(&raw const x) };
    let p: *const i32 = unsafe { transmute::<usize, *const i32>(n) };
    unsafe { *p }
}

// expect: ub dangling
pub fn case_reference_to_freed_memory() {
    let p: *mut i32 = Box::into_raw(Box::new(5));
    unsafe {
        drop(Box::from_raw(p));
        let _r: &i32 = transmute::<*mut i32, &i32>(p);
    }
}

// expect: ub uninit
pub fn case_maybe_uninit() -> u32 {
    let mut a: [MaybeUninit<u8>; 4] = [MaybeUninit::new(1); 4];
    a[2] = MaybeUninit::uninit();
    unsafe { transmute::<[MaybeUninit<u8>; 4], u32>(a) }
}

// expect: ub uninit
pub fn case_padding() -> [u8; 4] {
    let s: Padding = Padding { a: 1, b: 2 };
    unsafe { transmute::<Padding, [u8; 4]>(s) }
}

// expect: ub invalid
pub fn case_copy_of_the_first_byte() -> bool {
    let x: u32 = 0x0102;
    unsafe { transmute_copy::<u32, bool>(&x) }
}

// expect: ub null
pub fn case_reference_without_an_address() {
    let _r: &i32 = unsafe { MaybeUninit::zeroed().assume_init() };
}

// expect: ub invalid
pub fn case_discriminant_zero_is_missing() {
    let _e: FromOne = unsafe { MaybeUninit::zeroed().assume_init() };
}
