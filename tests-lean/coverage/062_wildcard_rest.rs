// 062. Pattern Matching / Pattern Kind / Wildcard & Rest: _, (a, ..), P { x, .. }

struct P {
    x: i32,
    y: i32,
    z: i32,
}

pub fn case_wildcard() -> i32 {
    let (_, b) = (1, 2);
    let _ = b;
    b
}

pub fn case_struct_rest() -> i32 {
    let P { y, .. } = P { x: 1, y: 2, z: 3 };
    y
}

pub fn case_wildcard_does_not_move() -> i32 {
    let b = Box::new(4);
    let _ = b;
    *b
}
