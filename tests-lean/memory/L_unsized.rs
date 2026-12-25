// L. boxes of slices, `expect`, a panic that is caught

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::rc::Rc;

pub fn case_box_of_slice() -> i32 {
    let mut b: Box<[i32]> = Box::new([1, 2, 3]);
    b[0] = 4;
    b[1..][0] += 5;
    let mut s = 0;
    for x in b.iter() {
        s = s * 10 + x;
    }
    s * 10 + b.len() as i32
}

fn boxed(n: i32) -> Box<[i32]> {
    if n == 1 { Box::new([5]) } else { Box::new([6, 7]) }
}

pub fn case_two_lengths() -> usize {
    boxed(1).len() * 10 + boxed(2).len()
}

pub fn case_rc_of_slice() -> usize {
    let a: Rc<[u8]> = Rc::new([1, 2]);
    let b = a.clone();
    b[1] as usize * 10 + Rc::strong_count(&a)
}

pub fn case_dropped() -> usize {
    let r = Rc::new(1);
    let b: Box<[Rc<i32>]> = Box::new([r.clone(), r.clone()]);
    let n = Rc::strong_count(&r);
    drop(b);
    n * 10 + Rc::strong_count(&r)
}

pub fn case_expect() -> i32 {
    let mut v = vec![Box::new(1), Box::new(2)];
    *v.pop().expect("not empty")
}

pub fn case_expect_nothing() -> i32 {
    let v: Vec<i32> = Vec::new();
    *v.first().expect("no element")
}

pub fn case_caught() -> usize {
    let a = Rc::new(1);
    let b = a.clone();
    let mut n = 0;
    let r = catch_unwind(AssertUnwindSafe(|| {
        let _c = a.clone();
        n += 1;
        if n == 1 {
            panic!("caught");
        }
        5
    }));
    Rc::strong_count(&b) * 10 + r.is_err() as usize + n
}
