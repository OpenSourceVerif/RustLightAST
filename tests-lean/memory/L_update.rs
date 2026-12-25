// L. `S { a: x, ..e }` moves or copies the other fields out of `e`

use std::cell::RefCell;
use std::rc::Rc;

struct S {
    n: i32,
    b: Box<i32>,
    v: Vec<i32>,
}

pub fn case_copy_and_move() -> i32 {
    let s = S { n: 1, b: Box::new(2), v: vec![3, 4] };
    let t = S { b: Box::new(5), ..s };
    // `s.b` has not been moved.
    t.n * 1000 + *t.b * 100 + t.v[1] * 10 + *s.b
}

pub fn case_only_copies() -> i32 {
    let s = S { n: 1, b: Box::new(2), v: vec![3] };
    let t = S { b: Box::new(5), v: Vec::new(), ..s };
    t.n + s.v[0] * 10 + *s.b * 100
}

#[derive(Clone, Copy)]
struct P {
    x: i32,
    y: i32,
    z: i32,
}

pub fn case_through_reference() -> i32 {
    let mut p = P { x: 1, y: 2, z: 3 };
    let r = &mut p;
    *r = P { x: 9, ..*r };
    let q = P { z: 7, ..p };
    q.x * 100 + q.y * 10 + q.z
}

struct Log(Rc<RefCell<Vec<i32>>>, i32);

impl Drop for Log {
    fn drop(&mut self) {
        self.0.borrow_mut().push(self.1);
    }
}

struct Three {
    a: Log,
    b: Log,
    c: Log,
}

pub fn case_order() -> i32 {
    let log = Rc::new(RefCell::new(Vec::new()));
    let new = |i: i32| {
        log.borrow_mut().push(i);
        Log(log.clone(), i)
    };
    {
        let t = Three { b: new(4), ..Three { a: new(1), b: new(2), c: new(3) } };
        log.borrow_mut().push(5);
        drop(t.c);
    }
    let mut s = 0;
    for i in log.borrow().iter() {
        s = s * 10 + i;
    }
    s
}

fn default() -> S {
    S { n: 0, b: Box::new(0), v: vec![6] }
}

pub fn case_value() -> i32 {
    let s = S { n: 4, ..default() };
    s.n * 10 + s.v[0]
}
