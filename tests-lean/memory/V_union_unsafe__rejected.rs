// V. Unions: what is read from one, or borrowed, needs `unsafe`

#[derive(Clone, Copy)]
struct Pair {
    x: i32,
    y: i32,
}

#[derive(Clone, Copy)]
union Word {
    n: u32,
    halves: [u16; 2],
    pair: Pair,
}

union Address {
    pointer: *mut i32,
    n: usize,
}

struct Outer {
    word: Word,
}

// expect: rejected E0133
pub fn case_read() -> u32 {
    let w = Word { n: 1 };
    w.n
}

// expect: rejected E0133
pub fn case_read_of_struct() -> i32 {
    let w = Word { pair: Pair { x: 1, y: 2 } };
    w.pair.y
}

// expect: rejected E0133
pub fn case_borrow() -> u32 {
    let w = Word { n: 1 };
    let r = &w.n;
    *r
}

// expect: rejected E0133
pub fn case_borrow_mut() -> u32 {
    let mut w = Word { n: 1 };
    let r = &mut w.n;
    *r = 2;
    0
}

// expect: rejected E0133
pub fn case_compound_assignment() -> u32 {
    let mut w = Word { n: 1 };
    w.n += 1;
    0
}

// expect: rejected E0133
pub fn case_assign_element() -> u32 {
    let mut w = Word { halves: [1, 2] };
    w.halves[0] = 3;
    0
}

// expect: rejected E0133
pub fn case_through_reference() -> u32 {
    let mut w = Word { n: 1 };
    let r = &mut w;
    r.n = 2;
    r.n
}

// expect: rejected E0133
pub fn case_raw_of_part() -> i32 {
    let w = Word { pair: Pair { x: 1, y: 2 } };
    let p = &raw const w.pair.y;
    unsafe { *p }
}

// expect: rejected E0133
pub fn case_raw_of_element() -> u16 {
    let w = Word { halves: [1, 2] };
    let p = &raw const w.halves[1];
    unsafe { *p }
}

// expect: rejected E0133
pub fn case_raw_through_pointer() -> u32 {
    let mut w = Word { n: 1 };
    let p = &raw mut w;
    let q = &raw const (*p).n;
    unsafe { *q }
}

// expect: rejected E0133
pub fn case_assign_through_pointer() -> u32 {
    let mut w = Word { n: 1 };
    let p = &raw mut w;
    (*p).n = 2;
    0
}

// expect: rejected E0133
pub fn case_pointer_in_union() -> i32 {
    let mut n = 1;
    let a = Address { pointer: &raw mut n };
    let p = a.pointer;
    unsafe { *p }
}

// expect: rejected E0133
pub fn case_pattern() -> u32 {
    let w = Word { n: 1 };
    let Word { n } = w;
    n
}

// expect: rejected E0133
pub fn case_pattern_literal() -> u32 {
    let w = Word { n: 1 };
    match w {
        Word { n: 1 } => 2,
        _ => 3,
    }
}

// expect: rejected E0133
pub fn case_pattern_nested() -> i32 {
    let o = Outer { word: Word { n: 1 } };
    if let Outer { word: Word { pair: Pair { x: 1, y: _ } } } = o { 1 } else { 0 }
}

// expect: rejected E0133
pub fn case_pattern_in_closure() -> u32 {
    let f = |Word { n }: Word| n;
    f(Word { n: 1 })
}

fn parameter(Word { n }: Word) -> u32 {
    n
}

// expect: rejected E0133
pub fn case_pattern_of_parameter() -> u32 {
    parameter(Word { n: 1 })
}
