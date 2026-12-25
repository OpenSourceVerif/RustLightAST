// 069. Pattern Matching / Pattern Kind / Or: 1 | 2 | 3, Some(0) | None

enum Opt {
    Some(i32),
    None,
}

fn f(o: Opt) -> i32 {
    match o {
        Opt::Some(0) | Opt::None => 1,
        Opt::Some(1 | 2) => 2,
        Opt::Some(x) => x,
    }
}

pub fn case_nested() -> i32 {
    f(Opt::None) * 1000 + f(Opt::Some(0)) * 100 + f(Opt::Some(2)) * 10 + f(Opt::Some(7))
}

pub fn case_binding() -> u8 {
    match (1u8, 5u8) {
        (0, x) | (x, 5) => x,
        _ => 9,
    }
}

pub fn case_binding_with_inferred_types() -> i32 {
    match (1, 5) {
        (0, x) | (x, 5) => x,
        _ => 9,
    }
}
