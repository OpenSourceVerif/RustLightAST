// 143. Closures / Closure as Value / Returning Closure: fn adder(n: i32) -> impl Fn(i32) -> i32 { move |x| x + n }, Box<dyn Fn(i32) -> i32>

use std::rc::Rc;

fn adder(n: i32) -> Box<dyn Fn(i32) -> i32> {
    Box::new(move |x: i32| x + n)
}

fn curried(a: i32) -> Rc<dyn Fn(i32) -> Rc<dyn Fn(i32) -> i32>> {
    Rc::new(move |b: i32| Rc::new(move |c: i32| a * 100 + b * 10 + c) as Rc<dyn Fn(i32) -> i32>)
}

pub fn case_boxed() -> i32 {
    let f = adder(3);
    let g = adder(4);
    f(1) * 10 + g(1)
}

pub fn case_curried() -> i32 {
    curried(1)(2)(3)
}
