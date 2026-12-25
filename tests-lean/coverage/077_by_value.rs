// 077. Functions & Methods / Parameter & Return / By Value: fn f(x: i32), fn take(s: String)

struct Name {
    id: Box<i32>,
}

fn change(mut x: i32) -> i32 {
    x += 1;
    x
}

fn take(n: Name) -> i32 {
    *n.id
}

pub fn case_copy() -> i32 {
    let x = 3;
    change(x) * 10 + x
}

pub fn case_move() -> i32 {
    let n = Name { id: Box::new(6) };
    take(n)
}
