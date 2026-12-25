// 107. Borrowing & Lifetime / Lifetime / Lifetime Elision: fn first(s: &str) -> &str (lifetimes inferred)

struct P {
    x: i32,
}

fn field(p: &P) -> &i32 {
    &p.x
}

fn field_mut(p: &mut P) -> &mut i32 {
    &mut p.x
}

pub fn case_functions() -> i32 {
    let mut p = P { x: 3 };
    *field_mut(&mut p) += 1;
    *field(&p)
}
