// W. `repr(packed)`: a field that may not be aligned has no reference

use std::cell::RefCell;

#[repr(C, packed)]
#[derive(Clone, Copy)]
struct Header {
    kind: u8,
    length: u32,
    pair: (u16, u8),
    next: Option<u16>,
}

#[repr(packed(2))]
struct Wide {
    kind: u8,
    port: u16,
    length: u32,
    header: Header,
}

#[repr(packed)]
struct Generic<T> {
    kind: u8,
    value: T,
}

#[repr(packed)]
struct Owner {
    kind: u8,
    values: Vec<i32>,
    count: RefCell<u8>,
}

#[repr(packed)]
union Word {
    n: u32,
    bytes: [u8; 4],
}

const HEADER: Header = Header { kind: 1, length: 2, pair: (3, 4), next: None };

// expect: rejected E0793
pub fn case_shared() -> u32 {
    let h = HEADER;
    let r = &h.length;
    *r
}

// expect: rejected E0793
pub fn case_mutable() -> u32 {
    let mut h = HEADER;
    let r = &mut h.length;
    *r = 1;
    h.length
}

// expect: rejected E0793
pub fn case_part_of_field() -> u16 {
    let h = HEADER;
    let r = &h.pair.0;
    *r
}

// expect: rejected E0793
pub fn case_enum() -> bool {
    let h = HEADER;
    let r = &h.next;
    r.is_none()
}

// expect: rejected E0793
pub fn case_packed_by_two() -> u32 {
    let w = Wide { kind: 1, port: 2, length: 3, header: HEADER };
    let r = &w.length;
    *r
}

// expect: rejected E0793
pub fn case_packed_in_packed() -> u16 {
    let w = Wide { kind: 1, port: 2, length: 3, header: HEADER };
    let r = &w.header.pair.0;
    *r
}

// expect: rejected E0793
pub fn case_through_reference() -> u32 {
    let h = HEADER;
    let r = &h;
    let s = &r.length;
    *s
}

// expect: rejected E0793
pub fn case_method() -> u32 {
    let h = HEADER;
    h.length.clone()
}

fn value<T>(g: &Generic<T>) -> &T {
    &g.value
}

// expect: rejected E0793
pub fn case_type_parameter() -> u8 {
    let g = Generic { kind: 1u8, value: 2u8 };
    *value(&g)
}

// expect: rejected E0793
pub fn case_type_argument() -> u32 {
    let g = Generic { kind: 1u8, value: 2u32 };
    let r = &g.value;
    *r
}

// expect: rejected E0793
pub fn case_pattern_by_reference() -> u32 {
    let h = HEADER;
    let Header { length, .. } = &h;
    *length
}

// expect: rejected E0793
pub fn case_guard() -> u32 {
    let h = HEADER;
    match h.length {
        n if n > 1 => n,
        _ => 0,
    }
}

// expect: rejected E0793
pub fn case_index_of_vector() -> i32 {
    let o = Owner { kind: 1, values: vec![1, 2], count: RefCell::new(1) };
    o.values[1]
}

// expect: rejected E0793
pub fn case_refcell() -> u8 {
    let o = Owner { kind: 1, values: vec![1, 2], count: RefCell::new(1) };
    let c = o.count.borrow();
    *c
}

// expect: rejected E0793
pub fn case_in_closure() -> u32 {
    let h = HEADER;
    let f = || {
        let r = &h.length;
        *r
    };
    f()
}

// expect: rejected E0506
pub fn case_closure_captures_whole() -> u8 {
    let mut h = HEADER;
    let mut f = || h.length = 5;
    h.kind = 2;
    f();
    h.kind
}

// expect: rejected E0793
pub fn case_union() -> u32 {
    let w = Word { n: 1 };
    let r = unsafe { &w.n };
    *r
}
