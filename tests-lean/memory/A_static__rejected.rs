// A. static memory

struct P {
    x: i32,
}

static N: i32 = 5;
static POINT: P = P { x: 5 };
static mut X: i32 = 1;

// expect: rejected E0133
pub fn case_static_mut_without_unsafe() -> i32 {
    X
}

// expect: rejected E0594
pub fn case_assign() -> i32 {
    N = 6;
    N
}

// expect: rejected E0596
pub fn case_borrow_mutably() -> i32 {
    let r: &mut i32 = &mut N;
    *r
}

// expect: rejected E0507
pub fn case_move_out() -> i32 {
    let p: P = POINT;
    p.x
}

// expect: rejected E0716
pub fn case_temporary_is_not_static() -> i32 {
    let x: i32 = 5;
    let r: &'static i32 = &(x + 1);
    *r
}
