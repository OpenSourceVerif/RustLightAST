// What does not become a function pointer, and calls that do not fit.

fn add(a: i32, b: i32) -> i32 {
    a + b
}

unsafe fn danger(a: i32) -> i32 {
    a
}

fn apply<F: Fn(i32) -> i32>(f: F) -> i32 {
    f(1)
}

struct Op {
    run: fn(i32) -> i32,
}

// expect: rejected E0308
pub fn case_captures() -> i32 {
    let k = 1;
    let f: fn(i32) -> i32 = |x| x + k;
    f(1)
}

// expect: rejected E0308
pub fn case_captures_in_field() -> i32 {
    let k = 1;
    let op = Op { run: |x| x + k };
    (op.run)(1)
}

// expect: rejected E0308
pub fn case_captures_in_variable() -> i32 {
    let k = String::from("a");
    let f = move |x| x + k.len() as i32;
    let g: fn(i32) -> i32 = f;
    g(1)
}

// expect: rejected E0133
pub fn case_unsafe_call() -> i32 {
    let f: unsafe fn(i32) -> i32 = danger;
    f(1)
}

// expect: rejected E0133
pub fn case_unsafe_call_of_variable() -> i32 {
    let f = danger;
    f(1)
}

// expect: rejected E0133
pub fn case_unsafe_call_in_closure() -> i32 {
    let f: unsafe fn(i32) -> i32 = |x| x;
    let g = |x| f(x);
    g(1)
}

// expect: rejected E0308
pub fn case_unsafe_as_safe() -> i32 {
    let f: fn(i32) -> i32 = danger;
    f(1)
}

// expect: rejected E0308
pub fn case_unsafe_pointer_as_safe() -> i32 {
    let f: unsafe fn(i32) -> i32 = danger;
    let g: fn(i32) -> i32 = f;
    g(1)
}

// expect: rejected E0277
pub fn case_unsafe_bound() -> i32 {
    let f: unsafe fn(i32) -> i32 = danger;
    apply(f)
}

// expect: rejected E0277
pub fn case_unsafe_function_bound() -> i32 {
    apply(danger)
}

// expect: rejected E0308
pub fn case_number_of_parameters() -> i32 {
    let f: fn(i32) -> i32 = add;
    f(1)
}

// expect: rejected E0308
pub fn case_type_of_parameter() -> i32 {
    let f: fn(i32, u8) -> i32 = add;
    f(1, 1)
}

// expect: rejected E0308
pub fn case_type_of_result() -> u8 {
    let f: fn(i32, i32) -> u8 = add;
    f(1, 1)
}

// expect: rejected E0061
pub fn case_number_of_arguments() -> i32 {
    let f: fn(i32, i32) -> i32 = add;
    f(1)
}

// expect: rejected E0308
pub fn case_type_of_argument() -> i32 {
    let f: fn(i32, i32) -> i32 = add;
    f(1, true)
}

// expect: rejected E0605
pub fn case_cast_of_function() -> i32 {
    let f = add as fn(i32) -> i32;
    f(1)
}

// expect: rejected E0605
pub fn case_cast_of_unsafe_function() -> i32 {
    let f = danger as fn(i32) -> i32;
    f(1)
}

// expect: rejected E0605
pub fn case_cast_of_integer() -> i32 {
    let f = 5usize as fn(i32) -> i32;
    f(1)
}

fn from_parameter<F: Fn(i32) -> i32>(f: F) -> i32 {
    let g: fn(i32) -> i32 = f;
    g(1)
}

// expect: rejected E0308
pub fn case_type_parameter() -> i32 {
    from_parameter(|x| x)
}

// expect: rejected E0599
pub fn case_field_as_method() -> i32 {
    let op = Op { run: |x| x };
    op.run(1)
}

// expect: rejected E0308
pub fn case_reference() -> i32 {
    let x = 1;
    let f: fn(i32) -> i32 = &x;
    f(1)
}

// expect: rejected E0505
pub fn case_result_borrows() -> i32 {
    fn first(xs: &Vec<i32>) -> &i32 {
        &xs[0]
    }
    let f: fn(&Vec<i32>) -> &i32 = first;
    let xs = vec![1];
    let r = f(&xs);
    drop(xs);
    *r
}

// expect: rejected E0499
pub fn case_result_borrows_twice() -> i32 {
    let f: fn(&mut i32) -> &mut i32 = |x| x;
    let mut n = 1;
    let a = f(&mut n);
    let b = f(&mut n);
    *a += 1;
    *b
}

// expect: rejected E0596
pub fn case_wrong_mode() -> i32 {
    let f: fn(&mut i32) = |x| *x += 1;
    let n = 1;
    f(&mut n);
    n
}
