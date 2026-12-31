// L. `dyn FnMut` and `dyn FnOnce`: in boxes, behind references and pointers, as arguments for
// bounds; when what they have captured ends

use std::cell::{Cell, RefCell};
use std::rc::Rc;

pub fn case_vector() -> u32 {
    let mut v: Vec<Box<dyn FnMut(u32) -> u32>> = Vec::new();
    let mut n = 0;
    v.push(Box::new(move |x| {
        n += x;
        n
    }));
    v.push(Box::new(|x| x * 2));
    let mut sum = 0;
    for f in v.iter_mut() {
        sum += f(3);
        sum += f(4);
    }
    sum + (v[0])(1)
}

fn counter() -> Box<dyn FnMut() -> i32> {
    let mut n = 0;
    Box::new(move || {
        n += 1;
        n
    })
}

pub fn case_box() -> i32 {
    let mut f = counter();
    f();
    f() * 10 + size_of_val(&f) as i32
}

pub fn case_once() -> i32 {
    let v = vec![1, 2];
    let f: Box<dyn FnOnce() -> Vec<i32>> = Box::new(move || v);
    f()[1]
}

fn countdown(f: &mut dyn FnMut(i32), d: i32) {
    if d > 0 {
        f(d);
        countdown(f, d - 1);
    }
}

pub fn case_reference() -> i32 {
    let mut n = 0;
    let mut g = |x| n = n * 10 + x;
    countdown(&mut g, 3);
    countdown(&mut g, 2);
    n
}

fn doubled(f: &mut dyn FnMut(i32) -> i32) -> i32 {
    [1, 2].iter().map(|x| f(*x)).sum()
}

pub fn case_in_a_closure() -> i32 {
    let mut n = 0;
    let sum = doubled(&mut |x| {
        n += x;
        x * 2
    });
    sum * 10 + n
}

struct Machine<'a> {
    step: Box<dyn FnMut(i32) -> i32 + 'a>,
    state: i32,
}

impl Machine<'_> {
    fn go(&mut self) -> i32 {
        self.state = (self.step)(self.state);
        self.state
    }
}

pub fn case_field() -> i32 {
    let mut calls = 0;
    let mut m = Machine {
        step: Box::new(|x| {
            calls += 1;
            x * 2 + calls
        }),
        state: 1,
    };
    m.go();
    let last = m.go();
    drop(m);
    last * 10 + calls
}

struct Queue {
    jobs: Vec<Box<dyn FnOnce(&mut i32)>>,
}

impl Queue {
    fn run(&mut self, n: &mut i32) {
        while let Some(job) = self.jobs.pop() {
            job(n);
        }
    }
}

pub fn case_queue() -> i32 {
    let mut q = Queue { jobs: vec![] };
    let k = 5;
    q.jobs.push(Box::new(move |n| *n += k));
    q.jobs.push(Box::new(|n| *n *= 2));
    let mut n = 3;
    q.run(&mut n);
    n
}

pub fn case_options() -> i32 {
    let mut once: Option<Box<dyn FnOnce() -> i32>> = Some(Box::new(|| 7));
    let first = once.take().map(|f| f()).unwrap_or(0);
    let mut n = 1;
    let mut more: Option<Box<dyn FnMut() -> i32>> = Some(Box::new(move || {
        n *= 3;
        n
    }));
    let second = if let Some(f) = &mut more { f() + f() } else { 0 };
    first * 100 + second
}

fn apply_twice<F: FnMut(i32)>(mut f: F) {
    f(1);
    f(2);
}

fn apply_once<F: FnOnce() -> i32>(f: F) -> i32 {
    f()
}

fn apply_shared<F: Fn() -> i32>(f: F) -> i32 {
    f() + f()
}

fn forward(f: &mut dyn FnMut(i32)) {
    apply_twice(&mut *f);
    apply_twice(f);
}

pub fn case_for_bounds() -> i32 {
    let mut n = 0;
    {
        let mut b: Box<dyn FnMut(i32)> = Box::new(|x| n += x);
        apply_twice(&mut b);
        forward(&mut *b);
        apply_twice(b);
    }
    let once: Box<dyn FnOnce() -> i32> = Box::new(|| 100);
    let shared: Box<dyn Fn() -> i32> = Box::new(|| 1000);
    n + apply_once(once) + apply_shared(&shared) + apply_shared(shared)
}

pub fn case_from_dyn_fn() -> i32 {
    let f: Box<dyn Fn() -> i32> = Box::new(|| 1);
    let mut g: Box<dyn FnMut() -> i32> = f;
    let one = g();
    let h: Box<dyn FnOnce() -> i32> = g;
    one * 10 + h()
}

fn double(x: i32) -> i32 {
    x * 2
}

pub fn case_functions() -> i32 {
    let mut f: Box<dyn FnMut(i32) -> i32> = Box::new(double);
    let g: &mut dyn FnMut(i32) -> i32 = &mut double;
    let h = Box::new(|x| x + 1) as Box<dyn FnOnce(i32) -> i32>;
    f(2) * 100 + g(3) * 10 + h(4)
}

pub fn case_cells() -> i32 {
    let mut n = 0;
    let r: RefCell<Box<dyn FnMut() -> i32>> = RefCell::new(Box::new(move || {
        n += 1;
        n
    }));
    (r.borrow_mut())();
    let x = (r.borrow_mut())();
    let shared: Rc<RefCell<dyn FnMut() -> i32>> = Rc::new(RefCell::new(|| 5));
    let mut f = shared.borrow_mut();
    x * 10 + f()
}

pub fn case_raw_pointers() -> i32 {
    let mut n = 0;
    let mut g = |x: i32| {
        n += x;
        n
    };
    let p: *mut dyn FnMut(i32) -> i32 = &mut g;
    let a = unsafe { (*p)(1) + (*p)(2) };
    let q = Box::into_raw(counter());
    let b = unsafe {
        (*q)();
        let mut back = Box::from_raw(q);
        back()
    };
    a * 10 + b
}

struct Noisy(Rc<Cell<i32>>);

impl Drop for Noisy {
    fn drop(&mut self) {
        self.0.set(self.0.get() * 10 + 1);
    }
}

fn note(log: &Cell<i32>) -> i32 {
    log.set(log.get() * 10 + 2);
    0
}

fn noisy_call<F: FnOnce() -> i32>(f: F, log: &Cell<i32>) -> i32 {
    f() + note(log)
}

// A call of a `FnOnce` ends what it has captured, before the rest of the expression.
pub fn case_captures_end() -> i32 {
    let log = Rc::new(Cell::new(0));
    let noisy = Noisy(log.clone());
    let f: Box<dyn FnOnce() -> i32> = Box::new(move || {
        let _seen = &noisy;
        0
    });
    let _zero = f() + note(&log);
    let noisy = Noisy(log.clone());
    noisy_call(
        move || {
            let _seen = &noisy;
            0
        },
        &log,
    );
    {
        let noisy = Noisy(log.clone());
        let _never: Box<dyn FnOnce()> = Box::new(move || drop(noisy));
    }
    log.get()
}

pub fn case_used_after_the_call() -> i32 {
    let mut n = 1;
    let f: Box<dyn FnOnce() -> i32> = Box::new(|| {
        n += 1;
        n
    });
    f() + n
}
