// L. `Pin`: values that point into themselves

use std::marker::PhantomPinned;
use std::pin::Pin;
use std::ptr::NonNull;
use std::rc::Rc;

struct Unmovable {
    data: String,
    slice: NonNull<String>,
    _pin: PhantomPinned,
}

impl Unmovable {
    fn new(data: String) -> Pin<Box<Self>> {
        let value = Unmovable { data, slice: NonNull::dangling(), _pin: PhantomPinned };
        let mut boxed = Box::pin(value);
        let slice = NonNull::from(&boxed.data);
        unsafe {
            let mut_ref: Pin<&mut Self> = Pin::as_mut(&mut boxed);
            Pin::get_unchecked_mut(mut_ref).slice = slice;
        }
        boxed
    }
}

pub fn case_box() -> usize {
    let value = Unmovable::new(String::from("hello"));
    let still = value;
    assert_eq!(still.slice, NonNull::from(&still.data));
    unsafe { still.slice.as_ref().len() * 10 + still.data.len() }
}

struct Local {
    a: String,
    b: *const String,
    _marker: PhantomPinned,
}

impl Local {
    fn new(text: &str) -> Self {
        Local { a: String::from(text), b: std::ptr::null(), _marker: PhantomPinned }
    }
    fn init(self: Pin<&mut Self>) {
        let p: *const String = &self.a;
        let this = unsafe { self.get_unchecked_mut() };
        this.b = p;
    }
    fn a(self: Pin<&Self>) -> &str {
        &self.get_ref().a
    }
    fn b(self: Pin<&Self>) -> &String {
        assert!(!self.b.is_null());
        unsafe { &*(self.b) }
    }
}

pub fn case_on_the_stack() -> usize {
    let mut local = Local::new("test");
    let mut pinned = unsafe { Pin::new_unchecked(&mut local) };
    Local::init(pinned.as_mut());
    pinned.as_mut().init();
    let first = pinned.as_ref().a().len();
    Local::a(pinned.as_ref()).len() * 10 + Local::b(pinned.as_ref()).len() + first * 100
}

pub fn case_values_that_may_move() -> i32 {
    let mut x = 5;
    let mut p = Pin::new(&mut x);
    *p = 6;
    *p += 1;
    p.set(*p + 1);
    let r = p.as_ref();
    let y = *r;
    *p.as_mut().get_mut() = y + 1;
    x
}

struct Number {
    n: i32,
    other: u8,
}

pub fn case_fields() -> i32 {
    let mut b = Box::pin(Number { n: 1, other: 2 });
    b.n = 2;
    let r = &mut b.n;
    *r += 1;
    b.n * 10 + b.other as i32
}

pub fn case_shared() -> i32 {
    let r = Rc::pin(4);
    let s = r.clone();
    *r + *s * 10 + *r.as_ref().get_ref() * 100
}

pub fn case_into_inner() -> i32 {
    let a = unsafe { Pin::into_inner_unchecked(Box::pin(4)) };
    let b = Pin::into_inner(Pin::new(Box::new(3)));
    *a * 10 + *b
}

pub fn case_projection() -> i32 {
    let mut s = Number { n: 1, other: 2 };
    let p = Pin::new(&mut s);
    let mut q = unsafe { p.map_unchecked_mut(|s| &mut s.n) };
    *q = 4;
    q.set(*q + 1);
    s.n
}

pub fn case_sizes() -> usize {
    size_of::<Pin<Box<i32>>>() * 100 + size_of::<Pin<&mut [u8]>>() + size_of::<Option<Pin<Box<i32>>>>()
}

pub fn case_from_a_box() -> i32 {
    let p: Pin<Box<i32>> = Box::new(3).into();
    let q = Pin::from(Box::new(4));
    let r = Box::into_pin(Box::new(5));
    *p + *q * 10 + *r * 100
}

struct Always {
    _pin: PhantomPinned,
    n: i32,
}

impl Unpin for Always {}

pub fn case_implementation_of_unpin() -> i32 {
    let mut s = Always { _pin: PhantomPinned, n: 2 };
    let mut p = Pin::new(&mut s);
    p.n = 3;
    Pin::new(&mut *p).get_mut().n += 1;
    s.n
}

fn size<T>(mut p: Pin<&mut T>) -> usize {
    let r = p.as_mut();
    size_of_val(&*r)
}

fn content<T: Unpin>(p: Pin<&mut T>) -> &mut T {
    p.get_mut()
}

pub fn case_generic() -> usize {
    let mut x = 5u16;
    *content(Pin::new(&mut x)) += 1;
    size(Pin::new(&mut x)) * 10 + x as usize
}

pub fn case_callable() -> i32 {
    let p: Pin<Box<dyn Fn(i32) -> i32>> = Box::pin(|x| x + 1);
    p(3)
}

struct Outer {
    inner: Pin<Box<Inner>>,
}

struct Inner {
    n: i32,
    me: *const Inner,
    _pin: PhantomPinned,
}

pub fn case_in_a_struct() -> i32 {
    let mut outer = Outer { inner: Box::pin(Inner { n: 7, me: std::ptr::null(), _pin: PhantomPinned }) };
    let p: *const Inner = &*outer.inner;
    unsafe { outer.inner.as_mut().get_unchecked_mut().me = p };
    let moved = outer;
    unsafe { (*moved.inner.me).n }
}

struct Counter {
    n: i32,
}

impl Counter {
    fn add(&mut self) {
        self.n += 1;
    }
    fn get(&self) -> i32 {
        self.n
    }
}

pub fn case_methods() -> i32 {
    let mut b = Box::pin(Counter { n: 1 });
    b.add();
    b.as_mut().add();
    let mut p = b.as_mut();
    p.add();
    p.get()
}

pub fn case_copies() -> i32 {
    let x = 1;
    let p = Pin::new(&x);
    let q = p;
    *p + *q
}
