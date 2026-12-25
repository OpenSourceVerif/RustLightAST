// I. conflicts with closures

// expect: rejected E0506
pub fn case_write_while_captured() -> i32 {
    let mut x: i32 = 5;
    let f = || x + 1;
    x = 6;
    f()
}

// expect: rejected E0503
pub fn case_read_while_captured_mutably() -> i32 {
    let mut x: i32 = 5;
    let mut f = || x += 1;
    let y: i32 = x;
    f();
    y
}

// expect: rejected E0499
pub fn case_two_closures_write() -> i32 {
    let mut x: i32 = 5;
    let mut f = || x += 1;
    let mut g = || x += 2;
    f();
    g();
    x
}

// expect: rejected E0505
pub fn case_move_while_captured() -> i32 {
    let a: Box<i32> = Box::new(5);
    let f = || *a + 1;
    let b: Box<i32> = a;
    f() + *b
}

// expect: rejected E0382
pub fn case_moved_into_the_closure() -> i32 {
    let a: Box<i32> = Box::new(5);
    let f = move || *a + 1;
    f() + *a
}

// The call changes what the closure holds.
// expect: rejected E0596
pub fn case_closure_not_mutable() -> i32 {
    let mut x: i32 = 5;
    let f = || x += 1;
    f();
    x
}

fn adder(x: i32) -> Box<dyn Fn(i32) -> i32> {
    Box::new(|a: i32| a + x)
}

// expect: rejected E0373
pub fn case_returned() -> i32 {
    let f: Box<dyn Fn(i32) -> i32> = adder(5);
    f(1)
}
