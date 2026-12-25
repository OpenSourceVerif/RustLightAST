// 138. Closures / Capture / Disjoint Field Capture: || p.x + 1 captures only p.x (edition 2021)

struct P {
    x: i32,
    y: Box<i32>,
}

pub fn case_other_field_writable() -> i32 {
    let mut p = P {
        x: 1,
        y: Box::new(2),
    };
    let f = || p.x + 1;
    *p.y = 7;
    f() * 10 + *p.y
}

pub fn case_other_field_movable() -> i32 {
    let p = P {
        x: 1,
        y: Box::new(2),
    };
    let f = || p.x + 1;
    let y = p.y;
    f() * 10 + *y
}
