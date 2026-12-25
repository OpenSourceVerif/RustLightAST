// 126. Traits / Implementation / Derive: #[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct P {
    x: i32,
    y: (u8, bool),
}

pub fn case_clone_copy() -> i32 {
    let p = P { x: 4, y: (5, true) };
    let q = p;
    let r = p.clone();
    q.x * 10 + r.y.0 as i32
}
