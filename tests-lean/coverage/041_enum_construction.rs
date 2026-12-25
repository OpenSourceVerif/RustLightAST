// 041. Expressions & Operations / Construction / Enum Variant: E::A, E::B(3), E::C { x: 1 }, Some(5)

enum E {
    A,
    B(i32),
    C { x: i32 },
}

fn n(e: E) -> i32 {
    match e {
        E::A => 7,
        E::B(n) => n,
        E::C { x } => x,
    }
}

pub fn case_variants() -> i32 {
    n(E::A) * 100 + n(E::B(3)) * 10 + n(E::C { x: 1 })
}

pub fn case_as_function() -> i32 {
    let f = E::B;
    n(f(4))
}
