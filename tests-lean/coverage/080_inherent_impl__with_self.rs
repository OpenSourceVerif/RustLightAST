// 080. Functions & Methods / Method / Inherent Impl: impl P { fn norm(&self) -> i32 { .. } }
// part: with self

struct P {
    x: i32,
    y: i32,
}

impl P {
    fn norm(&self) -> i32 {
        self.x * self.x + self.y * self.y
    }
}

pub fn case_method() -> i32 {
    let p = P { x: 3, y: 4 };
    p.norm()
}
