// 080. Functions & Methods / Method / Inherent Impl: impl P { fn norm(&self) -> i32 { .. } }

struct P {
    x: i32,
    y: i32,
}

impl P {
    fn norm(p: &P) -> i32 {
        p.x * p.x + p.y * p.y
    }
}

pub fn case_function() -> i32 {
    let p = P { x: 3, y: 4 };
    P::norm(&p)
}
