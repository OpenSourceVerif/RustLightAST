// 079. Functions & Methods / Parameter & Return / Return Value: fn pair() -> (i32, i32), fn make() -> P, fn boxed() -> Box<i32>

struct P {
    x: i32,
}

fn pair() -> (i32, i32) {
    (1, 2)
}

fn make() -> P {
    P { x: 3 }
}

fn boxed() -> Box<i32> {
    Box::new(4)
}

pub fn case_all() -> i32 {
    let (a, b) = pair();
    a * 1000 + b * 100 + make().x * 10 + *boxed()
}
