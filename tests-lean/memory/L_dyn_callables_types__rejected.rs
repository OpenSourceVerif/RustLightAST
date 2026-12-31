// L. `dyn FnMut` and `dyn FnOnce`, and closures that are called in another way than they have to
// be: types

fn shared<F: Fn() -> i32>(f: F) -> i32 {
    f()
}

fn mutable<F: FnMut() -> i32>(mut f: F) -> i32 {
    f()
}

// expect: rejected E0308
pub fn case_dyn_fn_mut_as_dyn_fn() -> i32 {
    let f: Box<dyn FnMut() -> i32> = Box::new(|| 1);
    let g: Box<dyn Fn() -> i32> = f;
    g()
}

// expect: rejected E0277
pub fn case_dyn_fn_mut_for_fn() -> i32 {
    let f: Box<dyn FnMut() -> i32> = Box::new(|| 1);
    shared(f)
}

// expect: rejected E0277
pub fn case_dyn_fn_once_for_fn_mut() -> i32 {
    let f: Box<dyn FnOnce() -> i32> = Box::new(|| 1);
    mutable(f)
}

// expect: rejected E0277
pub fn case_parameter() -> i32 {
    fn pass<F: FnMut() -> i32>(f: F) -> i32 {
        shared(f)
    }
    pass(|| 1)
}

// expect: rejected E0277
pub fn case_box_of_a_number() -> i32 {
    let f: Box<dyn FnMut() -> i32> = Box::new(1);
    1
}
