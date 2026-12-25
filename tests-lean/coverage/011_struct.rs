// 011. Types / Compound / Struct: struct P { x: i32 }, struct P(i32, u8), struct P;

#[derive(Clone, Copy)]
struct P {
    x: i32,
    y: i32,
}

struct Q(i32, u8);
struct Unit;

struct Line {
    from: P,
    to: P,
}

fn unit(_u: Unit) -> i32 {
    1
}

pub fn case_named() -> i32 {
    let mut p = P { x: 1, y: 2 };
    p.x = 10;
    p.x + p.y
}

pub fn case_tuple_struct() -> i32 {
    let q = Q(5, 6);
    q.0 * q.1 as i32
}

pub fn case_unit_struct() -> i32 {
    unit(Unit)
}

pub fn case_nested() -> i32 {
    let p = P { y: 1, x: 2 };
    let l = Line {
        to: p,
        from: P { x: 3, y: 4 },
    };
    l.from.x * 10 + l.to.y
}
