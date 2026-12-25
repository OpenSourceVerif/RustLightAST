// 038. Expressions & Operations / Construction / Struct: P { x: 1, y: 2 }, P { x, ..p }, P(1, 2)

struct P {
    x: i32,
    y: i32,
}

struct Q(i32, i32);

pub fn case_named() -> i32 {
    let p = P { y: 1, x: 2 };
    p.x * 10 + p.y
}

pub fn case_shorthand() -> i32 {
    let x = 3;
    let y = 4;
    let p = P { x, y };
    p.x * 10 + p.y
}

pub fn case_tuple_struct() -> i32 {
    let q = Q(1, 2);
    q.0 * 10 + q.1
}
