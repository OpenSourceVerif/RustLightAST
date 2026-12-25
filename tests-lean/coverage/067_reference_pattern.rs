// 067. Pattern Matching / Pattern Kind / Reference: &x, &(a, b), &mut x

pub fn case_shared() -> i32 {
    let t = (3, 4);
    let r = &t;
    let &(a, b) = r;
    a * 10 + b
}

pub fn case_parameter() -> i32 {
    let f = |&x: &i32| x + 1;
    let n = 5;
    f(&n)
}

pub fn case_mutable() -> i32 {
    let mut n = 5;
    let &mut x = &mut n;
    x
}
