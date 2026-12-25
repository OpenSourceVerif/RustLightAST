// A. references to constants, which live as long as the program

struct P {
    x: i32,
    y: i32,
}

const N: i32 = 4;
const TABLE: &[i32; 3] = &[1, 2, 3];

fn five() -> &'static i32 {
    &5
}

fn sum() -> &'static i32 {
    &(2 + 3)
}

fn constant() -> &'static i32 {
    &N
}

fn point() -> &'static P {
    &P { x: 1, y: 2 }
}

fn array() -> &'static [i32] {
    &[7, 8, 9]
}

pub fn case_literal() -> i32 {
    let r: &'static i32 = five();
    *r + *five()
}

pub fn case_expression() -> i32 {
    *sum() * 10 + *constant()
}

pub fn case_struct() -> i32 {
    let p: &P = point();
    p.x * 10 + p.y
}

pub fn case_array_as_slice() -> i32 {
    let s: &[i32] = array();
    s[0] * 10 + s[2]
}

pub fn case_constant_reference() -> i32 {
    TABLE[1]
}

pub fn case_outlives_the_block() -> i32 {
    let mut r: &i32 = &0;
    let old: i32 = *r;
    {
        r = &7;
    }
    old + *r
}
