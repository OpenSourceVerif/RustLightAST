// I. reborrows

fn add(r: &mut i32) {
    *r += 1;
}

fn get(r: &i32) -> i32 {
    *r
}

fn same(r: &mut i32) -> &mut i32 {
    r
}

// add(r) means add(&mut *r), so r stays usable.
pub fn case_implicit() -> i32 {
    let mut x: i32 = 5;
    let r: &mut i32 = &mut x;
    add(r);
    add(r);
    *r += 1;
    x
}

// The type written at s makes this a reborrow, not a move.
pub fn case_let_with_a_type() -> i32 {
    let mut x: i32 = 5;
    let r: &mut i32 = &mut x;
    let s: &mut i32 = r;
    *s += 1;
    *r += 1;
    x
}

pub fn case_as_shared() -> i32 {
    let mut x: i32 = 5;
    let r: &mut i32 = &mut x;
    let a: i32 = get(r);
    let s: &i32 = r;
    let b: i32 = *s;
    *r += 1;
    a * 100 + b * 10 + x
}

// From a reference to a box to one to its content.
pub fn case_content_of_a_box() -> i32 {
    let mut b: Box<i32> = Box::new(5);
    add(&mut b);
    let r: &i32 = &b;
    get(&b) * 10 + *r
}

pub fn case_through_a_result() -> i32 {
    let mut x: i32 = 5;
    let r: &mut i32 = &mut x;
    *same(r) += 1;
    *same(same(r)) += 1;
    *r * 10 + x
}

pub fn case_reference_to_reference() -> i32 {
    let mut x: i32 = 5;
    let mut r: &mut i32 = &mut x;
    let rr: &mut &mut i32 = &mut r;
    **rr += 1;
    add(*rr);
    *r += 1;
    x
}
