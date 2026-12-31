// V. Unions: which fields a union may have, and how many a value of it has

use std::mem::ManuallyDrop;

#[derive(Clone, Copy)]
union Word {
    n: u32,
    half: u16,
}

union Text {
    text: String,
    n: i32,
}

// expect: rejected E0740
pub fn case_field_string() -> i32 {
    let t = Text { n: 1 };
    unsafe { t.n }
}

struct Plain {
    n: i32,
}

union OfStruct {
    plain: Plain,
    n: i32,
}

// expect: rejected E0740
pub fn case_field_not_copy() -> i32 {
    let u = OfStruct { n: 1 };
    unsafe { u.n }
}

union Nested {
    pair: (i32, [Box<i32>; 2]),
    n: i32,
}

// expect: rejected E0740
pub fn case_field_in_tuple() -> i32 {
    let u = Nested { n: 1 };
    unsafe { u.n }
}

union Generic<T> {
    value: T,
    n: i32,
}

// expect: rejected E0740
pub fn case_field_generic() -> i32 {
    let u = Generic { value: 1i32 };
    unsafe { u.n }
}

#[derive(Clone)]
union OnlyClone {
    n: i32,
}

// expect: rejected E0277
pub fn case_derive_clone() -> i32 {
    let u = OnlyClone { n: 1 };
    unsafe { u.n }
}

// expect: rejected E0784
pub fn case_no_field() -> u32 {
    let w = Word {};
    unsafe { w.n }
}

// expect: rejected E0784
pub fn case_two_fields() -> u32 {
    let w = Word { n: 1, half: 2 };
    unsafe { w.n }
}

// expect: rejected E0436
pub fn case_update() -> u32 {
    let w = Word { n: 1 };
    let v = Word { half: 2, ..w };
    unsafe { v.n }
}

// expect: rejected E0560
pub fn case_unknown_field() -> u32 {
    let w = Word { m: 1 };
    unsafe { w.n }
}

// expect: rejected E0609
pub fn case_no_such_field() -> u32 {
    let w = Word { n: 1 };
    unsafe { w.m }
}

// expect: rejected E0308
pub fn case_type_of_field() -> u32 {
    let w = Word { half: 1u32 };
    unsafe { w.n }
}

union Kept {
    text: ManuallyDrop<String>,
    n: i32,
}

// expect: rejected E0308
pub fn case_field_without_wrapper() -> i32 {
    let k = Kept { text: String::new() };
    unsafe { k.n }
}
