// L. a reference to a closure or a function is a callable, too

fn apply<F: Fn(i32) -> i32>(f: F) -> i32 {
    f(1) + f(2)
}

fn apply_mut<F: FnMut(i32) -> i32>(mut f: F) -> i32 {
    f(1) + f(2)
}

fn apply_once<F: FnOnce(i32) -> i32>(f: F) -> i32 {
    f(3)
}

fn apply_twice<F: Fn(i32) -> i32>(f: F) -> i32 {
    apply(&f) + apply(&f) + f(1)
}

fn sum(n: i32, f: &dyn Fn(i32) -> i32) -> i32 {
    if n == 0 { f(0) } else { sum(n - 1, f) + f(n) }
}

fn add_one(x: i32) -> i32 {
    x + 1
}

pub fn case_shared() -> i32 {
    let k = 10;
    let f = |x: i32| x + k;
    apply(&f) + apply(f)
}

// The closure changes `k`, and is used again after the calls.
pub fn case_mutable() -> i32 {
    let mut k = 10;
    let mut f = |x: i32| {
        k += x;
        k
    };
    let a = apply_mut(&mut f);
    let b = apply_once(&mut f);
    (a * 100 + b) * 100 + f(1)
}

pub fn case_shared_as_mutable() -> i32 {
    let k = 10;
    let f = |x: i32| x + k;
    apply_mut(&f) + apply_once(&f)
}

pub fn case_function() -> i32 {
    apply(&add_one) + apply(add_one)
}

pub fn case_copied() -> i32 {
    let k = 10;
    let f = |x: i32| x + k;
    let g = &f;
    apply(g) + apply(g)
}

pub fn case_in_a_generic_function() -> i32 {
    let k = 1;
    apply_twice(|x| x * 2 + k)
}

pub fn case_object() -> i32 {
    let k = 3;
    sum(4, &|x| x + k)
}
