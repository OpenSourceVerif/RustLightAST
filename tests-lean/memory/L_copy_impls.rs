// L. `impl Copy` for a type whose arguments are not `Copy`, receivers behind two pointers

use std::rc::Rc;

struct Pointer<T>(*const T);

impl<T> Clone for Pointer<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Pointer<T> {}

impl<T> Pointer<T> {
    fn get(self) -> &'static T {
        unsafe { &*self.0 }
    }
}

pub fn case_copies() -> usize {
    let s = String::from("ab");
    let p = Pointer(&s);
    let q = p;
    p.get().len() * 100 + q.get().len() * 10 + q.clone().get().len()
}

#[derive(Clone, Copy)]
struct Two {
    p: Pointer<String>,
    n: i32,
}

pub fn case_in_other_types() -> usize {
    let s = String::from("abc");
    let two = Two { p: Pointer(&s), n: 1 };
    let copies = [two; 3];
    let q = (two.p, two);
    q.0.get().len() * 100 + copies[2].p.get().len() * 10 + (q.1.n + two.n) as usize
}

struct Only<T: Copy>(T);

impl<T: Copy> Clone for Only<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: Copy> Copy for Only<T> {}

pub fn case_with_a_bound() -> i32 {
    let a = Only(3);
    let b = a;
    a.0 * 10 + b.0
}

struct Number(i32);

impl Number {
    fn by_rc(self: &Rc<Self>) -> i32 {
        self.0
    }
    fn by_box(self: &Box<Self>) -> i32 {
        self.0
    }
    fn change(self: &mut Box<Self>) {
        self.0 = 3;
    }
}

pub fn case_receivers() -> i32 {
    let r = Rc::new(Number(1));
    let mut b = Box::new(Number(2));
    b.change();
    r.by_rc() * 100 + b.by_box() * 10 + Number::by_rc(&r)
}
