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

struct Rest<'a, 'b> { left: &'a mut [&'b mut u32] }

fn nothing<'a, 'b>() -> Rest<'a, 'b> { Rest { left: &mut [] } }

// `&mut []` is a constant, too, the only one behind a `&mut`.
pub fn case_empty_and_mutable() -> usize {
    let mut x = 1u32;
    let mut r = nothing();
    let n = r.left.len();
    let mut one = [&mut x];
    r.left = &mut one;
    *r.left[0] += 1;
    r.left = &mut [];
    n + r.left.len() + *one[0] as usize
}

pub fn case_empty_from_a_function() -> usize {
    fn rest(v: &mut [u32], n: usize) -> &mut [u32] { if n < v.len() { &mut v[n..] } else { &mut [] } }
    let mut a = [1u32, 2, 3];
    rest(&mut a, 1)[0] = 5;
    let s: &'static mut [u64; 0] = &mut [];
    rest(&mut a, 7).len() + s.len() + a[1] as usize
}
