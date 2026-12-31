// Closures that capture a part of what a pointer leads to.
pub fn case_disjoint_through_a_reference() -> i32 {
    let mut t = (1, 2); let x = &mut t;
    let mut c = || x.0 += 1; x.1 += 1; c();
    t.0 * 10 + t.1
}

pub fn case_pointer_made_before() -> i32 {
    let mut t = (1, 2); let x = &mut t;
    let p = &raw mut x.1;
    let mut c = || x.0 += 1;
    unsafe { *p += 1; } c();
    t.0 * 10 + t.1
}

pub fn case_box_part() -> i32 {
    let mut b = Box::new((1, 2));
    let p = &raw mut b.1;
    let mut c = || b.0 += 5;
    unsafe { *p += 1; } c();
    b.0 * 10 + b.1
}

pub fn case_move_a_pointer() -> i32 {
    let p = Box::into_raw(Box::new(4));
    let c = move || unsafe { *p += 1; drop(Box::from_raw(p)); 3 };
    c()
}

pub fn case_nested_references() -> i32 {
    let a = 1; let b = 2; let x = &(&a, &b);
    let c = || { let &(&y, _) = x; y };
    c() + *x.1
}
