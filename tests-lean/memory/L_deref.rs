// L. `Deref` and `DerefMut` of a type of the program

use std::cell::Cell;
use std::ops::{Deref, DerefMut};
use std::rc::Rc;

struct MyBox<T> {
    pointer: *mut T,
}

impl<T> MyBox<T> {
    fn new(value: T) -> MyBox<T> {
        MyBox { pointer: Box::into_raw(Box::new(value)) }
    }
}

impl<T> Deref for MyBox<T> {
    type Target = T;
    fn deref(&self) -> &T {
        unsafe { &*self.pointer }
    }
}

impl<T> DerefMut for MyBox<T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        unsafe { &mut *self.pointer }
    }
}

impl<T> Drop for MyBox<T> {
    fn drop(&mut self) {
        drop(unsafe { Box::from_raw(self.pointer) });
    }
}

struct P {
    x: i32,
    y: Vec<i32>,
}

impl P {
    fn sum(&self) -> i32 {
        let mut s = self.x;
        for y in &self.y {
            s += y;
        }
        s
    }
    fn add(&mut self, y: i32) {
        self.y.push(y);
    }
}

pub fn case_read() -> i32 {
    let b = MyBox::new(5);
    let c = MyBox::new(P { x: 1, y: vec![2, 3] });
    *b * 1000 + c.x * 100 + c.y[1] * 10 + c.sum()
}

pub fn case_write() -> i32 {
    let mut b = MyBox::new(5);
    *b += 1;
    *b = *b * 2;
    let r = &mut *b;
    *r += 1;
    *b
}

pub fn case_parts() -> i32 {
    let mut b = MyBox::new(P { x: 1, y: vec![2, 3] });
    b.x = 7;
    b.x += 1;
    b.y[0] = 4;
    b.y.push(5);
    b.add(6);
    let r = &mut b.y[1];
    *r += 5;
    b.sum()
}

fn length(v: &[i32]) -> usize {
    v.len()
}

fn double(x: &mut i32) {
    *x *= 2;
}

pub fn case_coercion() -> usize {
    let mut v = MyBox::new(vec![1, 2, 3]);
    double(&mut v[1]);
    let mut n = MyBox::new(4);
    double(&mut n);
    let r: &Vec<i32> = &v;
    length(&v) * 100 + r.len() * 10 + *n as usize
}

pub fn case_nested() -> i32 {
    let mut b = MyBox::new(MyBox::new(P { x: 1, y: Vec::new() }));
    b.x += 1;
    b.add(3);
    (**b).x * 10 + b.sum()
}

pub fn case_in_rc_and_box() -> i32 {
    let r = Rc::new(MyBox::new(P { x: 2, y: vec![5] }));
    let mut b = Box::new(MyBox::new(P { x: 3, y: vec![6] }));
    b.x += 1;
    r.x * 1000 + r.y[0] * 100 + b.x * 10 + b.y[0]
}

pub fn case_loop() -> i32 {
    let mut v = MyBox::new(vec![1, 2, 3]);
    for x in v.iter_mut() {
        *x += 1;
    }
    for x in &mut *v {
        *x += 1;
    }
    let mut s = 0;
    for x in v.iter() {
        s = s * 10 + x;
    }
    s
}

struct Count<'a> {
    reads: &'a Cell<i32>,
    writes: &'a Cell<i32>,
    value: i32,
}

impl Deref for Count<'_> {
    type Target = i32;
    fn deref(&self) -> &Self::Target {
        self.reads.set(self.reads.get() + 1);
        &self.value
    }
}

impl DerefMut for Count<'_> {
    fn deref_mut(&mut self) -> &mut i32 {
        self.writes.set(self.writes.get() + 1);
        &mut self.value
    }
}

pub fn case_which_function() -> i32 {
    let (reads, writes) = (Cell::new(0), Cell::new(0));
    let mut c = Count { reads: &reads, writes: &writes, value: 1 };
    *c = 5;
    *c += *c;
    let a = *c;
    let r: &i32 = &c;
    let b = *r;
    let m: &mut i32 = &mut c;
    *m += 1;
    a * 10000 + b * 1000 + reads.get() * 100 + writes.get() * 10 + c.value
}

pub fn case_dropped_once() -> usize {
    let r = Rc::new(1);
    {
        let b = MyBox::new(r.clone());
        let c = (*b).clone();
        drop(c);
    }
    Rc::strong_count(&r)
}
