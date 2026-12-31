// L. Two closures never have the same type, and neither do two functions

fn one(x: i32) -> i32 {
    x
}

fn other(x: i32) -> i32 {
    x + 1
}

fn two<F: Fn(i32) -> i32>(a: F, b: F) -> i32 {
    a(1) + b(2)
}

// expect: rejected E0308
pub fn case_assigned() -> i32 {
    let a = 3;
    let mut f = |x: i32| x + a;
    f = |x: i32| x + a;
    f(1)
}

// expect: rejected E0308
pub fn case_two_closures() -> i32 {
    let a = 3;
    two(|x| x + a, |x| x + a)
}

// expect: rejected E0308
pub fn case_two_functions() -> i32 {
    two(one, other)
}

// expect: rejected E0308
pub fn case_function_assigned() -> i32 {
    let mut f = one;
    f = other;
    f(1)
}

// expect: rejected E0308
pub fn case_branches_with_captures() -> i32 {
    let a = 1;
    let f = if a == 1 { |x: i32| x + a } else { |x: i32| x + 1 };
    f(1)
}

// expect: rejected E0277
pub fn case_copy_bound() -> usize {
    fn both<F: Fn() -> usize + Copy>(f: F) -> usize {
        let g = f;
        f() + g()
    }
    let a = vec![3];
    both(move || a.len())
}
