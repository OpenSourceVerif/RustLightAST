// 064. Pattern Matching / Pattern Kind / Tuple & Struct: (a, b), P { x, y: 0 }, P(a, _)

struct P {
    x: i32,
    y: i32,
}

struct Q(i32, i32);

fn f(p: P) -> i32 {
    match p {
        P { x, y: 0 } => x,
        P { x: 0, y } => y * 10,
        P { x, y } => x * y,
    }
}

pub fn case_struct() -> i32 {
    f(P { x: 3, y: 0 }) + f(P { x: 0, y: 4 }) + f(P { x: 10, y: 10 }) * 10
}

pub fn case_tuple_struct() -> i32 {
    let Q(a, _) = Q(6, 7);
    a
}
