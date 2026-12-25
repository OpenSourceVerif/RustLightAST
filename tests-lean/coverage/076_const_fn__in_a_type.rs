// 076. Functions & Methods / Function / Const Function: const fn square(x: i32) -> i32 { x * x }
// part: in a type

const fn square(x: usize) -> usize {
    x * x
}

static A: [u8; square(2)] = [1; 4];

pub fn case_in_type() -> usize {
    A.len()
}
