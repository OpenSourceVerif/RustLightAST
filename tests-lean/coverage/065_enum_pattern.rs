// 065. Pattern Matching / Pattern Kind / Enum Variant: Some(x), None, E::C { x }

enum E {
    A,
    B(i32, i32),
    C { x: i32, y: i32 },
}

fn f(e: E) -> i32 {
    match e {
        E::A => 1,
        E::B(a, 2) => a,
        E::B(_, b) => b,
        E::C { x, .. } => x,
    }
}

pub fn case_variants() -> i32 {
    f(E::A) * 1000 + f(E::B(3, 2)) * 100 + f(E::B(3, 4)) * 10 + f(E::C { x: 5, y: 6 })
}
