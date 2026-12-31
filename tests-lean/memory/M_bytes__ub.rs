// M. bytes that are missing, or that make no value of the type

use std::mem::MaybeUninit;

#[repr(C)]
struct Padding {
    a: u8,
    b: u32,
}

#[derive(Clone, Copy)]
#[repr(C)]
struct PaddingAtTheEnd {
    a: u16,
    b: u8,
}

#[repr(u8)]
#[derive(Clone, Copy)]
enum Color {
    Red,
    Green,
    Blue,
}

fn copy_as_u8<T>(from: *const T, to: *mut T) {
    let mut i: usize = 0;
    while i < size_of::<T>() {
        unsafe {
            *(to as *mut u8).add(i) = *(from as *const u8).add(i);
        }
        i += 1;
    }
}

// expect: ub uninit
pub fn case_padding() -> u8 {
    let s: Padding = Padding { a: 1, b: 2 };
    let p: *const u8 = &raw const s as *const u8;
    unsafe { *p.add(1) }
}

// expect: ub uninit
pub fn case_padding_at_the_end() -> u8 {
    let s: PaddingAtTheEnd = PaddingAtTheEnd { a: 1, b: 2 };
    let p: *const u8 = &raw const s as *const u8;
    unsafe { *p.add(3) }
}

// expect: ub uninit
pub fn case_padding_in_a_slice() -> u8 {
    let s: Padding = Padding { a: 1, b: 2 };
    let b: &[u8] =
        unsafe { std::slice::from_raw_parts(&raw const s as *const u8, size_of::<Padding>()) };
    b[0] + b[3]
}

// expect: ub uninit
pub fn case_copy_padding_as_u8() -> u32 {
    let s: Padding = Padding { a: 1, b: 2 };
    let mut t: Padding = Padding { a: 0, b: 0 };
    copy_as_u8(&raw const s, &raw mut t);
    t.b
}

// A copy of the struct does not copy the padding.
// expect: ub uninit
pub fn case_padding_after_a_copy() -> u8 {
    let mut s: PaddingAtTheEnd = PaddingAtTheEnd { a: 1, b: 2 };
    unsafe {
        *(&raw mut s as *mut u8).add(3) = 9;
    }
    let t: PaddingAtTheEnd = s;
    unsafe { *(&raw const t as *const u8).add(3) }
}

// expect: ub uninit
pub fn case_padding_after_an_assignment() -> u8 {
    let mut s: PaddingAtTheEnd = PaddingAtTheEnd { a: 1, b: 2 };
    let p: *mut PaddingAtTheEnd = &raw mut s;
    unsafe {
        *(p as *mut u8).add(3) = 9;
        *p = PaddingAtTheEnd { a: 3, b: 4 };
        *(p as *mut u8).add(3)
    }
}

// expect: ub uninit
pub fn case_byte_not_written() -> u8 {
    let mut m: MaybeUninit<u32> = MaybeUninit::uninit();
    let p: *mut u8 = m.as_mut_ptr() as *mut u8;
    unsafe {
        *p = 1;
        *p.add(1)
    }
}

// expect: ub uninit
pub fn case_integer_not_complete() -> u32 {
    let mut m: MaybeUninit<u32> = MaybeUninit::uninit();
    let p: *mut u8 = m.as_mut_ptr() as *mut u8;
    unsafe {
        *p = 1;
        *p.add(1) = 2;
        *p.add(3) = 4;
        m.assume_init()
    }
}

// expect: ub uninit
pub fn case_half_of_the_integer() -> u64 {
    let mut m: MaybeUninit<u64> = MaybeUninit::uninit();
    unsafe {
        *(m.as_mut_ptr() as *mut u32) = 1;
        *m.as_ptr()
    }
}

// The bool is changed by a pointer to its byte.
// expect: ub invalid
pub fn case_bool_of_byte_two() -> bool {
    let mut b: bool = true;
    let p: *mut u8 = &raw mut b as *mut u8;
    unsafe {
        *p += 1;
    }
    b
}

// expect: ub invalid
pub fn case_bool_in_an_array() -> bool {
    let a: [u8; 3] = [0, 1, 7];
    let b: [bool; 3] = unsafe { *(&raw const a as *const [bool; 3]) };
    b[0]
}

// expect: ub invalid
pub fn case_enum_without_the_discriminant() -> i32 {
    let mut c: Color = Color::Blue;
    unsafe {
        *(&raw mut c as *mut u8) = 3;
    }
    match c {
        Color::Red => 0,
        Color::Green => 1,
        Color::Blue => 2,
    }
}

// expect: ub invalid
pub fn case_char_too_large() -> char {
    let mut c: char = 'a';
    unsafe {
        *(&raw mut c as *mut u8).add(2) = 0x11;
    }
    c
}

// Pointers are more than numbers: the byte written is not a part of one.
// expect: ub null
pub fn case_byte_of_a_pointer_overwritten() -> i32 {
    let x: i32 = 5;
    let mut p: *const i32 = &x;
    unsafe {
        let b: *mut u8 = &raw mut p as *mut u8;
        *b = *b;
        *p
    }
}

// expect: ub null
pub fn case_pointer_copied_as_u8() -> i32 {
    let x: i32 = 5;
    let p: *const i32 = &x;
    let mut q: *const i32 = std::ptr::null();
    copy_as_u8(&raw const p, &raw mut q);
    unsafe { *q }
}

// expect: ub null
pub fn case_pointer_copied_as_integer() -> i32 {
    let x: i32 = 5;
    let p: *const i32 = &x;
    let mut q: *const i32 = std::ptr::null();
    unsafe {
        *(&raw mut q as *mut usize) = *(&raw const p as *const usize);
        *q
    }
}

// expect: ub null
pub fn case_reference_of_zeros() -> i32 {
    let x: i32 = 5;
    let mut r: &i32 = &x;
    unsafe {
        *(&raw mut r as *mut usize) = 0;
    }
    *r
}

// expect: ub bounds
pub fn case_one_byte_behind() -> u8 {
    let x: u32 = 1;
    let p: *const u8 = &raw const x as *const u8;
    unsafe { *p.add(4) }
}

// Only the last byte is outside.
// expect: ub bounds
pub fn case_integer_ends_behind() -> u32 {
    let a: [u32; 2] = [1, 2];
    let p: *const u8 = &raw const a as *const u8;
    unsafe { (p.add(5) as *const u32).read_unaligned() }
}

// expect: ub bounds
pub fn case_larger_type() -> u32 {
    let x: u16 = 1;
    unsafe { (&raw const x as *const u32).read_unaligned() }
}

// expect: ub bounds
pub fn case_write_one_byte_behind() -> u16 {
    let mut a: [u16; 2] = [1, 2];
    let p: *mut u8 = &raw mut a as *mut u8;
    unsafe {
        p.add(3).cast::<u16>().write_unaligned(0);
    }
    a[1]
}

// expect: ub bounds
pub fn case_slice_one_byte_too_long() -> usize {
    let x: u32 = 1;
    let b: &[u8] = unsafe { std::slice::from_raw_parts(&raw const x as *const u8, 5) };
    b.len()
}
