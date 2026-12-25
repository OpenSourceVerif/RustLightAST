// 036. Expressions & Operations / Assignment / Assignment: x = 1, p.x = 2, *r = 3, a[i] = 4

struct P {
    x: i32,
}

pub fn case_places() -> i32 {
    let mut x = 0;
    let mut p = P { x: 0 };
    let mut y = 0;
    let mut a = [0, 0];
    let i = 1usize;
    x = 1;
    p.x = 2;
    let r = &mut y;
    *r = 3;
    a[i] = 4;
    x * 1000 + p.x * 100 + y * 10 + a[1]
}

pub fn case_value_first() -> i32 {
    let mut a = [0, 0];
    let mut i = 0usize;
    a[i] = {
        i = 1;
        5
    };
    a[0] * 10 + a[1]
}
