// 084. Ownership & Drop / Move / Move by Assignment: let b = a; (a can no longer be used)

pub fn case_box() -> i32 {
    let a = Box::new(3);
    let b = a;
    *b
}

pub fn case_refill() -> i32 {
    let mut a = Box::new(3);
    let b = a;
    a = Box::new(4);
    *a * 10 + *b
}
