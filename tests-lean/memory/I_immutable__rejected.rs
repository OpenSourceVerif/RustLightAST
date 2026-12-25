// I. writes to what is not mutable

struct P {
    x: i32,
}

fn parameter(x: i32) -> i32 {
    x = 6;
    x
}

// expect: rejected E0384
pub fn case_parameter() -> i32 {
    parameter(5)
}

// expect: rejected E0384
pub fn case_variable() -> i32 {
    let x: i32 = 5;
    let y: i32 = x;
    x = 6;
    x + y
}

// expect: rejected E0384
pub fn case_assigned_in_a_loop() -> i32 {
    let x: i32;
    let mut i: i32 = 0;
    while i < 2 {
        x = i;
        i += 1;
    }
    i
}

// expect: rejected E0594
pub fn case_field() -> i32 {
    let p: P = P { x: 5 };
    p.x = 6;
    p.x
}

// expect: rejected E0594
pub fn case_through_shared_reference() -> i32 {
    let mut x: i32 = 5;
    let r: &i32 = &x;
    *r = 6;
    x += 1;
    x
}

// expect: rejected E0596
pub fn case_borrow_variable() -> i32 {
    let x: i32 = 5;
    let r: &mut i32 = &mut x;
    *r = 6;
    x
}

// expect: rejected E0596
pub fn case_borrow_through_shared_reference() -> i32 {
    let mut p: P = P { x: 5 };
    let r: &P = &p;
    let s: &mut i32 = &mut r.x;
    *s = 6;
    p.x += 1;
    p.x
}
