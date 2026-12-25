// A. static variables

struct P {
    x: i32,
    y: i32,
}

const SIZE: i32 = 8;
static N: i32 = 5;
static SUM: i32 = 2 * SIZE + 1;
static A: [i32; 3] = [1, 2, 3];
static ORIGIN: P = P { x: 3, y: 4 };
static R: &i32 = &N;

fn number() -> &'static i32 {
    &N
}

fn norm(p: &P) -> i32 {
    p.x * p.x + p.y * p.y
}

pub fn case_read() -> i32 {
    N * 100 + SUM
}

pub fn case_array_element() -> i32 {
    let i: usize = 1;
    A[i] * 10 + A[2]
}

pub fn case_field() -> i32 {
    ORIGIN.x * 100 + norm(&ORIGIN)
}

pub fn case_reference_leaves_a_function() -> i32 {
    let r: &i32 = number();
    let s: &i32 = number();
    *r * 10 + *s
}

// The value of a static can be a reference to another one.
pub fn case_reference_to_another_static() -> i32 {
    *R
}
