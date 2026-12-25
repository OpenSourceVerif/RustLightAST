// K. which function a method call means

use std::cell::{Cell, RefCell};
use std::rc::Rc;

#[derive(Clone, Copy)]
struct S {
    x: i32,
}

trait Who {
    fn who(&self) -> i32;
    fn twice(&self) -> i32 {
        self.who() * 2
    }
    fn make() -> i32 {
        77
    }
}

impl S {
    const fn new(x: i32) -> Self {
        Self { x }
    }
    fn who(&self) -> i32 {
        self.x
    }
    fn next(self) -> i32 {
        self.x + 1
    }
    fn set(&mut self, x: i32) -> &mut Self {
        self.x = x;
        self
    }
    fn both(&self, o: &Self) -> i32 {
        Self::helper(self.x, o.x)
    }
    fn helper(a: i32, b: i32) -> i32 {
        a * 10 + b
    }
}

impl Who for S {
    fn who(&self) -> i32 {
        -self.x
    }
}

pub fn case_own_before_trait() -> i32 {
    let s = S::new(5);
    s.who() * 100 + Who::who(&s) * 10 + <S as Who>::who(&s) + s.twice()
}

pub fn case_receivers() -> i32 {
    let mut s = S::new(1);
    s.set(2).set(3).x += 1;
    let r = &mut s;
    r.set(r.x + 1);
    r.set(6);
    let b = Box::new(s);
    let c = Rc::new(s);
    b.who() * 1000 + c.next() * 100 + (&&s).who() * 10 + s.both(&b)
}

trait Level {
    fn level(&self) -> i32;
    fn by_value(self) -> i32
    where
        Self: Sized;
}

impl Level for S {
    fn level(&self) -> i32 {
        1
    }
    fn by_value(self) -> i32 {
        3
    }
}

impl Level for &S {
    fn level(&self) -> i32 {
        2
    }
    fn by_value(self) -> i32 {
        4
    }
}

pub fn case_level_of_reference() -> i32 {
    let s = S::new(0);
    let r = &s;
    s.level() * 1000 + r.level() * 100 + (&r).level() * 10 + s.by_value() * 10000 + r.by_value()
}

struct G<T> {
    a: T,
    n: Cell<i32>,
}

impl<T> G<T> {
    fn new(a: T) -> G<T> {
        G { a, n: Cell::new(0) }
    }
    fn get(&self) -> &T {
        self.n.set(self.n.get() + 1);
        &self.a
    }
    fn change<U>(self, b: U) -> G<U> {
        G { a: b, n: self.n }
    }
    fn count(&self) -> i32 {
        self.n.get()
    }
}

impl<T: Who> Who for G<T> {
    fn who(&self) -> i32 {
        self.a.who() - 1
    }
}

pub fn case_generic() -> i32 {
    let g = G::new(true);
    let h = G::<S>::new(S::new(4));
    let _ = g.get();
    if *g.get() && h.who() == -5 { g.change(3u8).count() + h.twice() } else { 0 }
}

fn through_bound<T: Who>(t: &T) -> i32 {
    T::make() + t.twice()
}

pub fn case_bound() -> i32 {
    through_bound(&G::new(S::new(3)))
}

trait Consume {
    fn consume(self: Box<Self>) -> i32;
    fn share(self: Rc<Self>) -> usize;
}

impl Consume for S {
    fn consume(self: Box<Self>) -> i32 {
        self.x
    }
    fn share(self: Rc<Self>) -> usize {
        Rc::strong_count(&self)
    }
}

pub fn case_smart_receivers() -> usize {
    let r = Rc::new(S::new(1));
    let n = r.clone().share();
    n * 100 + r.share() * 10 + Box::new(S::new(8)).consume() as usize
}

pub fn case_library_receivers() -> i32 {
    let c = Rc::new(RefCell::new(vec![1, 2, 3]));
    c.borrow_mut().push(4);
    c.borrow_mut()[0] = 9;
    let n = c.borrow().len() as i32;
    let last = *c.borrow().last().unwrap();
    let first = c.borrow()[0];
    let a = [5, 6];
    first * 1000 + n * 100 + last * 10 + a.first().copied_or(0)
}

trait CopiedOr {
    fn copied_or(self, d: i32) -> i32;
}

impl CopiedOr for Option<&i32> {
    fn copied_or(self, d: i32) -> i32 {
        match self {
            Some(x) => *x,
            None => d,
        }
    }
}

struct F {
    f: Box<dyn Fn(i32) -> i32>,
}

impl F {
    fn f(&self, x: i32) -> i32 {
        (self.f)(x) + 1
    }
}

pub fn case_field_and_method() -> i32 {
    let s = F { f: Box::new(|x| x * 2) };
    s.f(3) * 10 + (s.f)(3)
}

struct Count(i32);

impl Clone for Count {
    fn clone(&self) -> Count {
        Count(self.0 + 1)
    }
}

#[derive(Clone)]
struct Holds {
    a: Count,
    b: Vec<Count>,
}

pub fn case_written_clone() -> i32 {
    let h = Holds { a: Count(1), b: vec![Count(5)] };
    let r = &h;
    let k = r.clone();
    let c = Box::new(Count(7)).clone();
    k.a.0 * 100 + k.b[0].0 * 10 + c.0 + Clone::clone(&h.a).0
}

unsafe trait Danger {
    unsafe fn act(&mut self) -> i32;
}

unsafe impl Danger for i32 {
    unsafe fn act(&mut self) -> i32 {
        *self += 1;
        *self
    }
}

pub fn case_unsafe_method() -> i32 {
    let mut x = 4;
    unsafe { x.act() * 10 + Danger::act(&mut x) }
}
