// 035. Expressions & Operations / Place / Dereference: *r, *b, **rr

pub fn case_reference() -> i32 {
    let x = 3;
    let r = &x;
    let rr = &r;
    *r + **rr
}

pub fn case_box() -> i32 {
    let mut b = Box::new(4);
    *b += 1;
    *b
}

pub fn case_box_in_reference() -> i32 {
    let mut b = Box::new(4);
    let r = &mut b;
    **r = 9;
    *b
}
