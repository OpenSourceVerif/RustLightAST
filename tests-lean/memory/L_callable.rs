// L. closures that own or borrow, as arguments of generic functions

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::rc::Rc;

fn apply<F: Fn(i32) -> i32>(f: F, x: i32) -> i32 {
    f(x)
}

fn twice<F>(f: F, x: i32) -> i32
where
    F: Fn(i32) -> i32,
{
    apply(|y| f(f(y)), x)
}

fn repeat<F: FnMut()>(mut f: F, n: i32) {
    for _ in 0..n {
        f();
    }
}

fn once<T, F: FnOnce() -> T>(f: F) -> T {
    f()
}

fn double(x: i32) -> i32 {
    x * 2
}

pub fn case_shared() -> i32 {
    let k = vec![3];
    let f = |x| x + k[0];
    apply(f, 1) * 100 + twice(f, 1) * 10 + twice(double, 1)
}

pub fn case_mutable() -> i32 {
    let mut n = 1;
    let mut v = Vec::new();
    repeat(|| n *= 2, 5);
    repeat(|| v.push(n), 2);
    n * 10 + v.len() as i32
}

pub fn case_once() -> i32 {
    let b = Box::new(5);
    let v = once(|| b);
    let w = once(move || *v + 1);
    w
}

pub fn case_drop_of_closure() -> usize {
    let r = Rc::new(1);
    let s = r.clone();
    let n = once(move || Rc::strong_count(&s));
    n * 10 + Rc::strong_count(&r)
}

struct Callback<F: Fn(&i32) -> i32> {
    f: F,
    x: i32,
}

impl<F: Fn(&i32) -> i32> Callback<F> {
    fn new(f: F, x: i32) -> Callback<F> {
        Callback { f, x }
    }
    fn run(&self) -> i32 {
        (self.f)(&self.x)
    }
}

pub fn case_in_struct() -> i32 {
    let k = Box::new(7);
    let c = Callback::new(|x| *x * *k, 3);
    c.run() * 2 + c.x
}

pub fn case_option() -> i32 {
    let mut log = Vec::new();
    let a = Some(2).map(|x| {
        log.push(x);
        x + 1
    });
    let b: Option<i32> = None;
    let c = b.unwrap_or_else(|| log.len() as i32);
    a.unwrap() * 10 + c
}

pub fn case_caught_by_reference() -> i32 {
    let mut n = 1;
    let r = catch_unwind(AssertUnwindSafe(|| {
        n += 1;
        if n == 2 {
            panic!("caught");
        }
    }));
    n * 10 + r.is_err() as i32
}

pub fn case_boxed() -> i32 {
    fn make<F: Fn(i32) -> i32 + 'static>(f: F) -> Box<dyn Fn(i32) -> i32> {
        Box::new(f)
    }
    let k = 4;
    let f = make(move |x| x * k);
    f(5)
}
