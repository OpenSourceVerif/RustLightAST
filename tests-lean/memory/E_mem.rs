// E. swap, replace, take, forget

use std::mem;

struct P {
    b: Box<i32>,
    n: i32,
}

fn pop(p: &mut P) -> Box<i32> {
    p.n += 1;
    mem::replace(&mut p.b, Box::new(0))
}

pub fn case_swap() -> i32 {
    let mut a: Box<i32> = Box::new(1);
    let mut b: Box<i32> = Box::new(2);
    mem::swap(&mut a, &mut b);
    *a * 10 + *b
}

// The way to move a value out from behind a reference.
pub fn case_replace_an_owner() -> i32 {
    let mut p: P = P {
        b: Box::new(5),
        n: 1,
    };
    let b: Box<i32> = pop(&mut p);
    *b * 100 + *p.b * 10 + p.n
}

pub fn case_take() -> i32 {
    let mut x: i32 = 5;
    let old: i32 = mem::take(&mut x);
    old * 10 + x
}

pub fn case_forget() -> i32 {
    let b: Box<i32> = Box::new(5);
    let p: *const i32 = &raw const *b;
    mem::forget(b);
    unsafe { *p }
}
