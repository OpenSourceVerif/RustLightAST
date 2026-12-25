// 126. Traits / Implementation / Derive: #[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
// part: equality and default

#[derive(Clone, Debug, PartialEq, Eq, Default)]
struct P {
    x: i32,
    y: (u8, bool),
}

pub fn case_equal() -> bool {
    let p = P { x: 4, y: (5, true) };
    p == p.clone()
}

pub fn case_default() -> i32 {
    let p = P::default();
    p.x + p.y.0 as i32
}

pub fn case_debug() -> usize {
    format!("{:?}", P::default()).len()
}
