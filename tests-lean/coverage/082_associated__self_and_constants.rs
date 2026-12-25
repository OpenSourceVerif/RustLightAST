// 082. Functions & Methods / Method / Associated Function & Constant: P::new(), P::ORIGIN, Self::new()
// part: Self and constants

struct P {
    x: i32,
}

impl P {
    const ORIGIN: P = P { x: 7 };
    fn new() -> Self {
        Self { x: 1 }
    }
    fn two() -> Self {
        let mut p = Self::new();
        p.x += 1;
        p
    }
}

pub fn case_self() -> i32 {
    P::ORIGIN.x * 10 + P::two().x
}
