// L. the callable that is a reference lasts as long as the reference

fn keep<F: FnMut(i32) -> i32>(f: F) -> F {
    f
}

fn apply_mut<F: FnMut(i32) -> i32>(mut f: F) -> i32 {
    f(1) + f(2)
}

// expect: rejected E0597
pub fn case_closure_ends() -> i32 {
    let mut g;
    {
        let f = |x: i32| x + 1;
        g = keep(&f);
    }
    g(1)
}

// expect: rejected E0499
pub fn case_called_beside_the_reference() -> i32 {
    let mut k = 3;
    let mut f = |x: i32| {
        k += x;
        k
    };
    let mut g = keep(&mut f);
    f(1);
    g(1)
}

// expect: rejected E0382
pub fn case_reference_used_twice() -> i32 {
    let mut k = 3;
    let mut f = |x: i32| {
        k += x;
        k
    };
    let g = keep(&mut f);
    apply_mut(g) + apply_mut(g)
}

// expect: rejected E0596
pub fn case_not_mutable() -> i32 {
    let mut k = 3;
    let f = |x: i32| {
        k += x;
        k
    };
    apply_mut(&mut f)
}
