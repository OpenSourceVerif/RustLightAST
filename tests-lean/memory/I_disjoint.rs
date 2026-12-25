// I. borrows of different fields

struct P {
    x: i32,
    y: i32,
    t: (i32, i32),
}

struct Q {
    a: Box<i32>,
    b: Box<i32>,
}

fn swap(a: &mut i32, b: &mut i32) {
    let t: i32 = *a;
    *a = *b;
    *b = t;
}

pub fn case_two_fields() -> i32 {
    let mut p: P = P {
        x: 1,
        y: 2,
        t: (3, 4),
    };
    let a: &mut i32 = &mut p.x;
    let b: &mut i32 = &mut p.t.1;
    *a = *b;
    p.y = 7;
    *b = 5;
    p.x * 1000 + p.y * 100 + p.t.0 * 10 + p.t.1
}

pub fn case_through_a_reference() -> i32 {
    let mut p: P = P {
        x: 1,
        y: 2,
        t: (3, 4),
    };
    let r: &mut P = &mut p;
    let a: &mut i32 = &mut r.x;
    let b: &i32 = &r.y;
    *a = *b + 5;
    r.t.0 * 10 + r.x
}

pub fn case_one_field_moved() -> i32 {
    let q: Q = Q {
        a: Box::new(1),
        b: Box::new(2),
    };
    let r: &i32 = &*q.b;
    let a: Box<i32> = q.a;
    *a * 10 + *r
}

pub fn case_by_pattern() -> i32 {
    let mut p: P = P {
        x: 1,
        y: 2,
        t: (3, 4),
    };
    let P { x, y, t: _ } = &mut p;
    swap(x, y);
    p.x * 10 + p.y
}
