// 104. Borrowing & Lifetime / Reference in Data / Returning Reference: fn first(v: &[i32]) -> &i32

fn first(v: &[i32]) -> &i32 {
    &v[0]
}

fn larger<'a>(a: &'a mut i32, b: &'a mut i32) -> &'a mut i32 {
    if *a > *b { a } else { b }
}

pub fn case_element() -> i32 {
    let a = [7, 8];
    let r = first(&a);
    *r
}

pub fn case_mutable() -> i32 {
    let mut x = 1;
    let mut y = 2;
    *larger(&mut x, &mut y) = 9;
    x * 10 + y
}
