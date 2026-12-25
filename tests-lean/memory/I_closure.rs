// I. closures that borrow

struct P {
    x: i32,
    y: i32,
}

// The variable is free again after the last call.
pub fn case_mutable() -> i32 {
    let mut x: i32 = 5;
    let mut f = |a: i32| x += a;
    f(1);
    f(2);
    x += 10;
    x
}

pub fn case_only_one_field() -> i32 {
    let mut p: P = P { x: 1, y: 2 };
    let mut f = || p.x += 1;
    p.y = 7;
    f();
    p.x * 10 + p.y
}

pub fn case_move_copies() -> i32 {
    let mut x: i32 = 5;
    let mut f = move || {
        x += 1;
        x
    };
    x = 1;
    f() * 10 + x
}
