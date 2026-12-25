// 076. Functions & Methods / Function / Const Function: const fn square(x: i32) -> i32 { x * x }

const fn square(x: i32) -> i32 {
    x * x
}

const N: i32 = square(5);

pub fn case_in_constant() -> i32 {
    N + square(2)
}
