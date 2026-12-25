// 038. Expressions & Operations / Construction / Struct: P { x: 1, y: 2 }, P { x, ..p }, P(1, 2)
// part: functional update

struct P {
    x: i32,
    y: i32,
}

pub fn case_update() -> i32 {
    let p = P { x: 1, y: 2 };
    let q = P { x: 5, ..p };
    q.x * 10 + q.y
}
