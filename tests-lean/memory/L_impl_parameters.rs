// L. `impl B` as the type of a parameter, and closures as arguments of the methods of traits

use std::cell::Cell;

struct Lazy<T> {
    value: Cell<Option<Box<T>>>,
}

impl<T> Lazy<T> {
    fn get_or(&self, f: impl FnOnce() -> T) -> &T {
        let b = match self.value.take() {
            Some(b) => b,
            None => Box::new(f()),
        };
        self.value.set(Some(b));
        unsafe { &**(*self.value.as_ptr()).as_ref().unwrap() }
    }
}

pub fn case_once() -> i32 {
    let l = Lazy { value: Cell::new(None) };
    let a = *l.get_or(|| 5);
    let b = *l.get_or(|| 6);
    a * 10 + b
}

fn compose(a: impl Fn(i32) -> i32, b: impl Fn(i32) -> i32) -> i32 {
    a(b(1))
}

fn double(x: i32) -> i32 {
    x * 2
}

pub fn case_two() -> i32 {
    let p: fn(i32) -> i32 = double;
    compose(|x| x + 1, |x| x * 10) * 100 + compose(double, p)
}

fn visit(v: &[i32], mut f: impl FnMut(&i32)) {
    for x in v {
        f(x);
    }
}

pub fn case_mutable() -> i32 {
    let mut n = 0;
    visit(&[1, 2], |x| n = n * 10 + *x);
    n
}

fn first<T: Copy, R>(v: &[T], f: impl Fn(T) -> R) -> R {
    f(v[0])
}

pub fn case_type_arguments() -> i32 {
    first(&[1, 2], |x| x + 1) + first::<u8, i32>(&[7], |x| x as i32)
}

fn by_reference(f: &impl Fn(i32) -> i32, g: &mut impl FnMut(i32)) {
    g(f(1));
    g(f(2));
}

pub fn case_reference() -> i32 {
    let mut n = 0;
    by_reference(&|x| x * 3, &mut |x| n = n * 10 + x);
    n
}

fn inside(f: Option<impl Fn() -> i32>, (g, n): (impl Fn() -> i32, i32)) -> i32 {
    match f {
        Some(f) => f() + g() * n,
        None => g(),
    }
}

pub fn case_in_other_types() -> i32 {
    inside(Some(|| 3), (|| 4, 5))
}

trait Shape {
    fn area(&self) -> i32;
}

impl Shape for i32 {
    fn area(&self) -> i32 {
        *self
    }
}

impl Shape for (i32, i32) {
    fn area(&self) -> i32 {
        self.0 * self.1
    }
}

fn areas(a: impl Shape, b: &impl Shape, c: impl Shape + Copy) -> i32 {
    let d = c;
    a.area() * 100 + b.area() * 10 + c.area() + d.area()
}

pub fn case_traits() -> i32 {
    areas((2, 3), &4, 1)
}

trait Each {
    fn each(&self, f: impl FnMut(i32));

    fn total(&self) -> i32 {
        let mut n = 0;
        self.each(|x| n += x);
        n
    }

    fn apply<R>(&self, r: R, f: impl Fn(R, i32) -> R) -> R {
        f(r, self.total())
    }
}

struct Pair(i32, i32);

impl Each for Pair {
    fn each(&self, mut f: impl FnMut(i32)) {
        f(self.0);
        f(self.1);
    }
}

fn of_bound<E: Each>(e: &E) -> i32 {
    let mut n = 1;
    e.each(|x| n *= x);
    n
}

pub fn case_methods_of_traits() -> i32 {
    let p = Pair(3, 4);
    let mut last = 0;
    p.each(|x| last = x);
    last * 1000 + p.apply(100, |a, b| a + b) + p.apply::<i32>(1, |a, b| a * b) + of_bound(&p)
}

trait Named {
    fn with<F: FnOnce(i32) -> R, R>(self, f: F) -> R;
}

impl Named for i32 {
    fn with<F: FnOnce(i32) -> R, R>(self, f: F) -> R {
        f(self)
    }
}

pub fn case_named_parameter() -> usize {
    let s = String::from("ab");
    5.with(move |x| s.len() + x as usize)
}

pub fn case_function_in_a_block() -> i32 {
    fn twice(mut f: impl FnMut() -> i32) -> i32 {
        f() * 10 + f()
    }
    let mut n = 0;
    twice(|| {
        n += 1;
        n
    })
}

struct Noisy<'a>(&'a Cell<i32>);

impl Drop for Noisy<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() * 10 + 1);
    }
}

fn logged(log: &Cell<i32>, f: impl FnOnce()) {
    log.set(5);
    f();
    log.set(log.get() * 10 + 6);
}

pub fn case_captures_end_with_the_call() -> i32 {
    let log = Cell::new(0);
    let noisy = Noisy(&log);
    logged(&log, move || {
        let _seen = &noisy;
    });
    log.get()
}
