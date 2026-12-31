// O. unions

use std::mem::ManuallyDrop;

#[repr(C)]
union Sizes {
    small: u8,
    large: u32,
}

#[derive(Clone, Copy)]
#[repr(C)]
struct Padding {
    a: u8,
    b: u16,
}

#[repr(C)]
union Bytes {
    s: Padding,
    bytes: [u8; 4],
}

#[repr(C)]
union Flag {
    b: bool,
    n: u8,
}

#[repr(C)]
union Letter {
    c: char,
    n: u32,
}

#[repr(C)]
union Pair {
    a: u32,
    b: [u16; 2],
}

#[repr(C)]
union Owner {
    b: ManuallyDrop<Box<i32>>,
    n: usize,
}

#[repr(C)]
union Address<'a> {
    r: &'a i32,
    n: usize,
}

union Maybe<T: Copy> {
    value: T,
    nothing: (),
}

#[repr(u8)]
#[derive(Clone, Copy)]
enum Color {
    Red,
    Green,
}

#[repr(C)]
union Paint {
    n: u8,
    c: Color,
}

fn write_both(a: &mut u32, b: *mut u16) {
    *a = 1;
    unsafe {
        *b = 2;
    }
}

// expect: ub uninit
pub fn case_larger_field() -> u32 {
    let u: Sizes = Sizes { small: 1 };
    unsafe { u.large }
}

// expect: ub uninit
pub fn case_padding_of_the_other_field() -> u8 {
    let u: Bytes = Bytes {
        s: Padding { a: 1, b: 2 },
    };
    unsafe { u.bytes[1] }
}

// expect: ub uninit
pub fn case_nothing() -> i32 {
    let u: Maybe<i32> = Maybe { nothing: () };
    unsafe { u.value }
}

// expect: ub uninit
pub fn case_element_not_written() -> i32 {
    let mut u: Maybe<[i32; 2]> = Maybe { nothing: () };
    unsafe {
        u.value[0] = 1;
        u.value[1]
    }
}

// expect: ub invalid
pub fn case_bool() -> bool {
    let u: Flag = Flag { n: 2 };
    unsafe { u.b }
}

// expect: ub invalid
pub fn case_char() -> char {
    let u: Letter = Letter { n: 0xdfff };
    unsafe { u.c }
}

// expect: ub invalid
pub fn case_enum() -> bool {
    let u: Paint = Paint { n: 2 };
    match unsafe { u.c } {
        Color::Red => true,
        Color::Green => false,
    }
}

// expect: ub null
pub fn case_reference_from_a_number() -> i32 {
    let u: Address = Address { n: 64 };
    let r: &i32 = unsafe { u.r };
    *r
}

// expect: ub null
pub fn case_owner_overwritten() -> i32 {
    let mut u: Owner = Owner {
        b: ManuallyDrop::new(Box::new(5)),
    };
    u.n = 0;
    unsafe { **u.b }
}

// The fields are at the same place.
// expect: ub alias
pub fn case_references_to_two_fields() -> u32 {
    let mut u: Pair = Pair { a: 0 };
    let p: *mut Pair = &raw mut u;
    unsafe {
        let a: &mut u32 = &mut (*p).a;
        let b: &mut u16 = &mut (*p).b[1];
        *a = 1;
        *b = 2;
        *a
    }
}

// expect: ub alias
pub fn case_other_field_while_borrowed() -> u32 {
    let mut u: Pair = Pair { a: 0 };
    let p: *mut Pair = &raw mut u;
    unsafe {
        let a: &u32 = &(*p).a;
        (*p).b[0] = 5;
        *a
    }
}

// expect: ub alias
pub fn case_other_field_of_an_argument() {
    let mut u: Pair = Pair { a: 0 };
    let p: *mut Pair = &raw mut u;
    unsafe {
        write_both(&mut (*p).a, &raw mut (*p).b[1]);
    }
}

// The box is taken out twice.
// expect: ub dangling
pub fn case_owner_taken_twice() -> i32 {
    let mut u: Owner = Owner {
        b: ManuallyDrop::new(Box::new(5)),
    };
    unsafe {
        let b: Box<i32> = ManuallyDrop::take(&mut u.b);
        drop(b);
        let c: Box<i32> = ManuallyDrop::take(&mut u.b);
        *c
    }
}
