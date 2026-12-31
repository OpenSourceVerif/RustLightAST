// Function pointers: functions and closures without captures become one, calls go through
// it, it is copied, and it is accepted where `F: Fn(..)` is asked for.

fn add(a: i32, b: i32) -> i32 {
    a + b
}

fn sub(a: i32, b: i32) -> i32 {
    a - b
}

fn same<T>(x: T) -> T {
    x
}

fn twice(f: fn(i32) -> i32, x: i32) -> i32 {
    f(f(x))
}

fn apply<F: Fn(i32) -> i32>(f: F, x: i32) -> i32 {
    f(x)
}

fn apply_mut(mut f: impl_mut::Counter, n: i32) -> i32 {
    f.count += n;
    (f.step)(f.count)
}

mod impl_mut {
    pub struct Counter {
        pub count: i32,
        pub step: fn(i32) -> i32,
    }
}

#[derive(Clone, Copy)]
struct Op {
    name: u8,
    run: fn(i32, i32) -> i32,
}

static TABLE: [Op; 2] = [Op { name: b'+', run: add }, Op { name: b'-', run: sub }];
static mut HOOK: Option<fn(i32) -> i32> = None;
const DEFAULT: fn(i32, i32) -> i32 = add;

pub fn case_annotation() -> i32 {
    let f: fn(i32, i32) -> i32 = add;
    let mut g = f;
    let a = g(1, 2);
    g = sub;
    a * 100 + f(3, 4) * 10 + g(9, 4)
}

pub fn case_closure() -> i32 {
    let f: fn(i32) -> i32 = |x| x * 3;
    twice(f, 2) + twice(|x| x + 1, 5)
}

pub fn case_closure_variable() -> i32 {
    let f = |x: i32| x - 1;
    let g: fn(i32) -> i32 = f;
    f(10) * g(4)
}

pub fn case_generic_function() -> i32 {
    let f: fn(i32) -> i32 = same;
    let g: fn(u8) -> u8 = same::<u8>;
    f(40) + g(2) as i32
}

pub fn case_casts() -> i32 {
    let f = add as fn(i32, i32) -> i32;
    let g = sub as fn(_, _) -> _;
    let h = (|a, b| a * b) as fn(i32, i32) -> i32;
    f(1, 2) * 100 + g(9, 2) * 10 + h(2, 3)
}

pub fn case_field() -> i32 {
    let op = Op { name: b'x', run: |a, b| a * b };
    let copy = op;
    (op.run)(3, 4) * 1000 + (copy.run)(5, 6) * 10 + (op.name == copy.name) as i32
}

pub fn case_static_table() -> i32 {
    let mut result = 20;
    for op in TABLE.iter() {
        result = (op.run)(result, op.name as i32);
    }
    result + (TABLE[1].run)(3, 1)
}

pub fn case_static_mut() -> i32 {
    unsafe {
        HOOK = Some(|x| x + 7);
        match HOOK {
            Some(f) => f(1),
            None => 0,
        }
    }
}

pub fn case_constant() -> i32 {
    DEFAULT(20, 3)
}

pub fn case_array() -> i32 {
    let fs: [fn(i32, i32) -> i32; 3] = [add, sub, |a, b| a * b];
    let mut sum = 0;
    let mut i = 0;
    while i < fs.len() {
        sum = sum * 10 + fs[i](3, 2);
        i += 1;
    }
    sum
}

fn all(fs: &[fn(i32, i32) -> i32]) -> i32 {
    let mut sum = 0;
    for f in fs {
        sum = sum * 10 + f(5, 1);
    }
    sum
}

pub fn case_different_functions() -> i32 {
    let fs = [add, sub];
    let f = if fs.len() == 2 { add } else { sub };
    let g = match fs.len() {
        0 => sub,
        1 => add,
        _ => |a: i32, b: i32| a * b,
    };
    all(&fs) * 100 + all(&[f, g])
}

pub fn case_bound() -> i32 {
    let f: fn(i32) -> i32 = |x| x + 1;
    let op = Op { name: 0, run: add };
    let with = |g: fn(i32, i32) -> i32| g(1, 1);
    apply(f, 1) * 100 + apply(&f, 2) * 10 + with(op.run)
}

pub fn case_generic_in_generic() -> i32 {
    fn both<F: Fn(i32) -> i32>(f: F) -> i32 {
        apply(&f, 1) + apply(f, 2)
    }
    let f: fn(i32) -> i32 = |x| x * 5;
    both(f)
}

pub fn case_struct_with_counter() -> i32 {
    apply_mut(impl_mut::Counter { count: 1, step: same }, 4)
}

struct Wrapper<F: Fn(i32) -> i32> {
    f: F,
}

impl<F: Fn(i32) -> i32> Wrapper<F> {
    fn run(&self, x: i32) -> i32 {
        (self.f)(x)
    }
}

pub fn case_type_argument() -> i32 {
    let w: Wrapper<fn(i32) -> i32> = Wrapper { f: |x| x + 2 };
    let v = Wrapper::<fn(i32) -> i32> { f: same };
    w.run(1) * 10 + v.run(4) + apply::<fn(i32) -> i32>(same, 100)
}

struct Pair(i32, i32);

pub fn case_constructor() -> i32 {
    let f: fn(i32, i32) -> Pair = Pair;
    let g: fn(i32) -> Option<i32> = Some;
    let p = f(4, 2);
    p.0 * 10 + p.1 + g(100).unwrap()
}

impl Pair {
    fn new(x: i32) -> Pair {
        Pair(x, x)
    }

    fn sum(&self, more: i32) -> i32 {
        self.0 + self.1 + more
    }
}

trait Shape {
    fn area(&self) -> i32;
    fn unit() -> Self;
}

impl Shape for Pair {
    fn area(&self) -> i32 {
        self.0 * self.1
    }

    fn unit() -> Self {
        Pair(1, 1)
    }
}

pub fn case_methods() -> i32 {
    let new: fn(i32) -> Pair = Pair::new;
    let sum: fn(&Pair, i32) -> i32 = Pair::sum;
    let area: fn(&Pair) -> i32 = Pair::area;
    let unit: fn() -> Pair = Pair::unit;
    let p = new(5);
    sum(&p, 3) * 1000 + area(&p) + area(&unit())
}

pub fn case_references() -> i32 {
    fn first<'a>(xs: &'a [i32], _: &i32) -> &'a i32 {
        &xs[0]
    }
    fn longer(xs: &mut Vec<i32>) -> &mut i32 {
        xs.push(9);
        &mut xs[0]
    }
    let f: fn(&mut Vec<i32>) -> &mut i32 = longer;
    let mut xs = vec![1, 2];
    *f(&mut xs) += 10;
    *f(&mut xs) += 10;
    let sum = |a: &i32, b: &i32| *a + *b;
    let g: fn(&i32, &i32) -> i32 = sum;
    g(first(&xs, &0), &xs[3])
}

pub fn case_pointer_to_pointer() -> i32 {
    let f: fn(i32) -> i32 = same;
    let r = &f;
    let b = Box::new(f);
    let p = &raw const f;
    r(1) + b(20) + unsafe { (*p)(300) }
}

pub fn case_returned() -> i32 {
    fn choose(plus: bool) -> fn(i32, i32) -> i32 {
        if plus { add } else { sub }
    }
    fn early(plus: bool) -> fn(i32, i32) -> i32 {
        if plus {
            return add;
        }
        sub
    }
    choose(true)(5, 3) * 100 + choose(false)(5, 3) * 10 + early(true)(1, 1)
}

trait Run {
    fn run(&self) -> i32;
}

impl Run for fn() -> i32 {
    fn run(&self) -> i32 {
        self() + 1
    }
}

pub fn case_implementation() -> i32 {
    fn five() -> i32 {
        5
    }
    let f: fn() -> i32 = five;
    f.run() * 10 + f.clone()()
}
