// L. `dyn FnMut` and `dyn FnOnce`, and closures that are called in another way than they have to
// be: borrows

fn shared<F: Fn() -> i32>(f: F) -> i32 {
    f()
}

fn mutable<F: FnMut() -> i32>(mut f: F) -> i32 {
    f()
}

// expect: rejected E0382
pub fn case_called_twice() -> i32 {
    let f: Box<dyn FnOnce() -> i32> = Box::new(|| 1);
    f() + f()
}

// expect: rejected E0596
pub fn case_not_mutable() -> i32 {
    let f: Box<dyn FnMut() -> i32> = Box::new(|| 1);
    f()
}

// expect: rejected E0596
pub fn case_shared_reference() -> i32 {
    fn call(f: &dyn FnMut() -> i32) -> i32 {
        f()
    }
    call(&|| 1)
}

// expect: rejected E0506
pub fn case_captured() -> i32 {
    let mut n = 0;
    let mut f: Box<dyn FnMut()> = Box::new(|| n += 1);
    n = 5;
    f();
    n
}

// expect: rejected E0499
pub fn case_borrowed_by_the_result() -> i32 {
    fn pusher<'a>(v: &'a mut Vec<i32>) -> Box<dyn FnMut(i32) + 'a> {
        Box::new(move |x| v.push(x))
    }
    let mut v = vec![];
    let mut f = pusher(&mut v);
    v.push(3);
    f(1);
    1
}

// expect: rejected E0594
pub fn case_assignment_in_fn() -> i32 {
    let mut n = 0;
    shared(|| {
        n = 1;
        n
    })
}

// expect: rejected E0596
pub fn case_borrow_in_fn() -> i32 {
    let mut v = vec![1];
    shared(|| {
        v.push(1);
        1
    })
}

// expect: rejected E0507
pub fn case_move_in_fn() -> i32 {
    let v = vec![1];
    shared(|| {
        let w = v;
        w[0]
    })
}

// expect: rejected E0507
pub fn case_move_in_fn_mut() -> i32 {
    let v = vec![1];
    mutable(|| {
        let w = v;
        w[0]
    })
}

// expect: rejected E0594
pub fn case_assignment_in_dyn_fn() -> i32 {
    let mut n = 0;
    let f: Box<dyn Fn() -> i32> = Box::new(|| {
        n = 1;
        n
    });
    f()
}

// expect: rejected E0594
pub fn case_assignment_in_a_field() -> i32 {
    struct Holder<'a> {
        f: Box<dyn Fn() + 'a>,
    }
    let mut n = 0;
    let h = Holder { f: Box::new(|| n = 1) };
    (h.f)();
    1
}
