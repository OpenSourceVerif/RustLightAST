// 082. Functions & Methods / Method / Associated Function & Constant: P::new(), P::ORIGIN, Self::new()

struct P {
    x: i32,
}

impl P {
    fn new(x: i32) -> P {
        P { x: x }
    }
    fn double(x: i32) -> P {
        P::new(2 * x)
    }
}

pub fn case_functions() -> i32 {
    P::new(3).x * 10 + P::double(4).x
}
