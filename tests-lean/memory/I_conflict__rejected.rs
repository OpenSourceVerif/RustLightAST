// I. two uses of a place that exclude each other

struct P {
    x: i32,
    y: i32,
}

fn swap(a: &mut i32, b: &mut i32) {
    let t: i32 = *a;
    *a = *b;
    *b = t;
}

// expect: rejected E0499
pub fn case_two_mutable() -> i32 {
    let mut x: i32 = 5;
    let r: &mut i32 = &mut x;
    let s: &mut i32 = &mut x;
    *r = 1;
    *s = 2;
    x
}

// expect: rejected E0499
pub fn case_two_mutable_arguments() -> i32 {
    let mut x: i32 = 5;
    swap(&mut x, &mut x);
    x
}

// expect: rejected E0502
pub fn case_mutable_while_shared() -> i32 {
    let mut x: i32 = 5;
    let r: &i32 = &x;
    let s: &mut i32 = &mut x;
    *s = 6;
    *r
}

// expect: rejected E0502
pub fn case_field_and_whole() -> i32 {
    let mut p: P = P { x: 1, y: 2 };
    let r: &mut i32 = &mut p.x;
    let q: &P = &p;
    *r = 5;
    q.y
}

// expect: rejected E0503
pub fn case_read_while_mutable() -> i32 {
    let mut x: i32 = 5;
    let r: &mut i32 = &mut x;
    let y: i32 = x + 1;
    *r = y;
    x
}

// expect: rejected E0506
pub fn case_write_while_shared() -> i32 {
    let mut x: i32 = 5;
    let r: &i32 = &x;
    x = 6;
    *r
}

// expect: rejected E0506
pub fn case_box_while_its_content_is_borrowed() -> i32 {
    let mut b: Box<i32> = Box::new(5);
    let r: &i32 = &*b;
    b = Box::new(6);
    *r + *b
}

// r cannot be used while the reborrow s is.
// expect: rejected E0506
pub fn case_reborrowed() -> i32 {
    let mut x: i32 = 5;
    let r: &mut i32 = &mut x;
    let s: &mut i32 = &mut *r;
    *r = 6;
    *s = 7;
    x
}
