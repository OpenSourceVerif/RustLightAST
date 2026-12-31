// L. Closures in variables that are called in another way than they have to be

fn shared<F: Fn() -> i32>(f: F) -> i32 {
    f()
}

fn mutable<F: FnMut() -> i32>(mut f: F) -> i32 {
    f()
}

// expect: rejected E0525
pub fn case_assignment() -> i32 {
    let mut n = 0;
    let g = || {
        n += 1;
        n
    };
    shared(g)
}

// expect: rejected E0525
pub fn case_move() -> i32 {
    let v = vec![1];
    let g = || {
        let w = v;
        w[0]
    };
    mutable(g)
}

// expect: rejected E0525
pub fn case_dyn_fn() -> i32 {
    let mut n = 0;
    let g = || {
        n += 1;
        n
    };
    let f: Box<dyn Fn() -> i32> = Box::new(g);
    f()
}

// expect: rejected E0525
pub fn case_reference() -> i32 {
    let mut n = 0;
    let g = || {
        n += 1;
        n
    };
    mutable(&g)
}
