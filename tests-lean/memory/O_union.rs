// O. unions

use std::mem::{ManuallyDrop, MaybeUninit};

#[derive(Clone, Copy)]
#[repr(C)]
struct Halves {
    low: u16,
    high: u16,
}

#[repr(C)]
union Number {
    n: u32,
    bytes: [u8; 4],
    halves: Halves,
    signed: i32,
}

#[repr(C)]
union Sizes {
    small: u8,
    middle: u16,
    large: u64,
}

union Owner {
    b: ManuallyDrop<Box<i32>>,
    n: u8,
}

#[repr(C)]
union Letter {
    c: char,
    n: u32,
}

#[repr(C)]
union Address<'a> {
    r: &'a i32,
    p: *const i32,
}

union Maybe<T: Copy> {
    value: T,
    nothing: (),
}

union Slot<T> {
    value: ManuallyDrop<T>,
    next: usize,
}

#[repr(C)]
union Outer {
    inner: Letter2,
    n: u64,
}

#[derive(Clone, Copy)]
#[repr(C)]
union Letter2 {
    a: u16,
    b: [u8; 2],
}

// A number or a bool, and a tag that says which.
struct Tagged {
    is_number: bool,
    value: Value,
}

union Value {
    number: i32,
    flag: bool,
}

struct D(i32);

static mut DROPPED: i32 = 0;

impl Drop for D {
    fn drop(&mut self) {
        unsafe {
            DROPPED = DROPPED * 10 + self.0;
        }
    }
}

fn dropped() -> i32 {
    unsafe {
        let n: i32 = DROPPED;
        DROPPED = 0;
        n
    }
}

fn number(n: i32) -> Tagged {
    Tagged {
        is_number: true,
        value: Value { number: n },
    }
}

fn flag(b: bool) -> Tagged {
    Tagged {
        is_number: false,
        value: Value { flag: b },
    }
}

fn show(t: &Tagged) -> i32 {
    unsafe {
        if t.is_number {
            t.value.number
        } else if t.value.flag {
            -1
        } else {
            -2
        }
    }
}

pub fn case_same_field() -> u32 {
    let mut u: Number = Number { n: 5 };
    u.n = 6;
    unsafe { u.n }
}

pub fn case_integer_as_bytes() -> [u8; 4] {
    let u: Number = Number { n: 0x04030201 };
    unsafe { u.bytes }
}

pub fn case_one_byte() -> u8 {
    let u: Number = Number { n: 0x04030201 };
    unsafe { u.bytes[2] }
}

pub fn case_bytes_as_integer() -> u32 {
    let u: Number = Number {
        bytes: [1, 2, 3, 4],
    };
    unsafe { u.n }
}

pub fn case_other_sign() -> i32 {
    let u: Number = Number { n: 0xffff_ffff };
    unsafe { u.signed }
}

pub fn case_struct_field() -> [u16; 2] {
    let u: Number = Number { n: 0x04030201 };
    unsafe { [u.halves.low, u.halves.high] }
}

pub fn case_write_a_part_of_a_struct() -> u32 {
    let mut u: Number = Number { n: 0x04030201 };
    u.halves.high = 0x0909;
    unsafe { u.n }
}

pub fn case_write_a_part_of_an_array() -> u32 {
    let mut u: Number = Number { n: 0x04030201 };
    unsafe {
        u.bytes[0] = 9;
        u.n
    }
}

// The bytes that the small field does not have stay as they were.
pub fn case_write_a_smaller_field() -> u64 {
    let mut u: Sizes = Sizes {
        large: 0x0807060504030201,
    };
    u.middle = 0x0a09;
    u.small = 7;
    unsafe { u.large }
}

pub fn case_read_a_smaller_field() -> (u8, u16) {
    let u: Sizes = Sizes {
        large: 0x0807060504030201,
    };
    unsafe { (u.small, u.middle) }
}

pub fn case_char_and_number() -> bool {
    let mut u: Letter = Letter { c: 'a' };
    unsafe {
        u.n += 1;
        u.c == 'b'
    }
}

pub fn case_reference_as_pointer() -> i32 {
    let x: i32 = 5;
    let u: Address = Address { r: &x };
    unsafe { *u.p }
}

pub fn case_pointer_as_reference() -> i32 {
    let x: i32 = 5;
    let u: Address = Address { p: &raw const x };
    let r: &i32 = unsafe { u.r };
    *r
}

pub fn case_reference_to_a_field() -> u32 {
    let mut u: Number = Number { n: 1 };
    let r: &mut u32 = unsafe { &mut u.n };
    *r += 5;
    let s: &u32 = unsafe { &u.n };
    *s
}

pub fn case_pointers_to_two_fields() -> u32 {
    let mut u: Number = Number { n: 0 };
    let p: *mut u32 = &raw mut u.n;
    let q: *mut [u8; 4] = &raw mut u.bytes;
    unsafe {
        *p = 0x04030201;
        (*q)[3] = 0;
        *p
    }
}

// All fields begin at the start of the union.
pub fn case_same_address() -> bool {
    let u: Sizes = Sizes { large: 1 };
    let p: *const u8 = &raw const u.small;
    let q: *const u16 = &raw const u.middle;
    let r: *const u64 = &raw const u.large;
    p == q as *const u8 && p == r as *const u8 && p == &raw const u as *const u8
}

pub fn case_through_a_reference() -> u32 {
    fn low(u: &Number) -> u32 {
        unsafe { u.halves.low as u32 }
    }
    fn set(u: &mut Number, n: u32) {
        u.n = n;
    }
    let mut u: Number = Number { n: 1 };
    set(&mut u, 0x00070008);
    low(&u)
}

pub fn case_moved() -> u32 {
    let u: Number = Number {
        halves: Halves { low: 1, high: 2 },
    };
    let v: Number = u;
    unsafe { v.n }
}

pub fn case_copied() -> [u16; 2] {
    let u: Letter2 = Letter2 { a: 0x0201 };
    let mut v: Letter2 = u;
    v.a = 5;
    unsafe { [u.a, v.a] }
}

// The bytes that the last field written does not have move too.
pub fn case_moved_as_a_whole() -> u64 {
    let mut u: Sizes = Sizes { large: 0x0100 };
    u.small = 5;
    let v: Sizes = u;
    unsafe { v.large }
}

pub fn case_union_in_a_union() -> u8 {
    let u: Outer = Outer { n: 0x0201 };
    unsafe { u.inner.b[1] }
}

pub fn case_array_of_unions() -> u32 {
    let mut a: [Letter2; 2] = [Letter2 { a: 1 }, Letter2 { b: [2, 0] }];
    a[0].b = [3, 0];
    unsafe { a[0].a as u32 * 10 + a[1].a as u32 }
}

pub fn case_with_a_tag() -> [i32; 3] {
    let mut a: Tagged = number(5);
    let x: i32 = show(&a);
    a = flag(true);
    [x, show(&a), show(&flag(false))]
}

pub fn case_owner_taken_out() -> i32 {
    let mut u: Owner = Owner {
        b: ManuallyDrop::new(Box::new(5)),
    };
    unsafe {
        **u.b += 1;
        let b: Box<i32> = ManuallyDrop::take(&mut u.b);
        *b
    }
}

// A union does not drop its fields.
pub fn case_not_dropped() -> i32 {
    {
        let _u: Slot<D> = Slot {
            value: ManuallyDrop::new(D(1)),
        };
        let _d: D = D(2);
    }
    dropped()
}

pub fn case_dropped_by_hand() -> i32 {
    {
        let mut u: Slot<D> = Slot {
            value: ManuallyDrop::new(D(1)),
        };
        unsafe {
            ManuallyDrop::drop(&mut u.value);
        }
        u.next = 5;
        let _d: D = D(2);
    }
    dropped()
}

pub fn case_generic() -> (i32, u32) {
    let a: Maybe<i32> = Maybe { value: 5 };
    let mut b: Maybe<(u8, u32)> = Maybe { nothing: () };
    b.value = (1, 7);
    unsafe { (a.value, b.value.1) }
}

// Like MaybeUninit: nothing is there until it is written.
pub fn case_written_later() -> i32 {
    let mut u: Maybe<[i32; 2]> = Maybe { nothing: () };
    let p: *mut i32 = &raw mut u.value as *mut i32;
    unsafe {
        p.write(1);
        p.add(1).write(2);
        u.value[0] * 10 + u.value[1]
    }
}

pub fn case_uninitialised() -> u32 {
    let u: MaybeUninit<Number> = MaybeUninit::uninit();
    let mut v: Number = unsafe { u.assume_init() };
    v.n = 5;
    unsafe { v.n }
}

// The free slots of the table make a list.
pub fn case_table_with_a_free_list() -> i32 {
    let mut table: [Slot<Box<i32>>; 3] = [Slot { next: 1 }, Slot { next: 2 }, Slot { next: 3 }];
    let mut free: usize = 0;
    unsafe {
        let i: usize = free;
        free = table[i].next;
        table[i].value = ManuallyDrop::new(Box::new(7));
        let j: usize = free;
        free = table[j].next;
        table[j].value = ManuallyDrop::new(Box::new(8));
        let x: i32 = *ManuallyDrop::take(&mut table[i].value);
        table[i].next = free;
        free = i;
        let y: i32 = *ManuallyDrop::take(&mut table[j].value);
        x * 100 + y * 10 + free as i32 + table[free].next as i32
    }
}
