// L. what a closure captures is borrowed or moved while the closure lives

fn once<F: FnOnce() -> i32>(f: F) -> i32 {
    f()
}

fn keep<F: Fn() -> i32>(f: F) -> F {
    f
}

// expect: rejected E0506
pub fn case_captured_then_changed() -> i32 {
    let mut n = 1;
    let f = keep(|| n);
    n = 2;
    f()
}

// expect: rejected E0382
pub fn case_captured_by_value() -> i32 {
    let b = Box::new(1);
    once(move || *b) + *b
}

// expect: rejected E0597
pub fn case_outlives() -> i32 {
    let f;
    {
        let n = 1;
        f = keep(|| n);
    }
    f()
}

fn boxed<F: Fn() -> i32 + 'static>(f: F) -> Box<dyn Fn() -> i32> {
    Box::new(f)
}

// expect: rejected E0597
pub fn case_not_static() -> i32 {
    let n = 1;
    let r = &n;
    boxed(move || *r)()
}

fn immutable<F: FnMut()>(f: F) {
    f();
}

// expect: rejected E0596
pub fn case_not_mutable() -> i32 {
    immutable(|| ());
    1
}

// expect: rejected E0308
pub fn case_result() -> i32 {
    once(|| true)
}

fn call_twice<F: FnOnce() -> i32>(f: F) -> i32 {
    f() + f()
}

// expect: rejected E0382
pub fn case_called_twice() -> i32 {
    call_twice(|| 1)
}
