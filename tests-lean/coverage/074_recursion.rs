// 074. Functions & Methods / Function / Recursion: fn fact(n: u32) -> u32 { if n == 0 { 1 } else { n * fact(n - 1) } }, mutual recursion

fn fact(n: u32) -> u32 {
    if n == 0 { 1 } else { n * fact(n - 1) }
}

fn even(n: u32) -> bool {
    if n == 0 { true } else { odd(n - 1) }
}

fn odd(n: u32) -> bool {
    if n == 0 { false } else { even(n - 1) }
}

pub fn case_factorial() -> u32 {
    fact(10)
}

pub fn case_mutual() -> bool {
    even(31)
}
