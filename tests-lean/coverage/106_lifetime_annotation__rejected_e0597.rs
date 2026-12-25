// 106. Borrowing & Lifetime / Lifetime / Lifetime Annotation: fn longest<'a>(a: &'a str, b: &'a str) -> &'a str
// expect: rejected E0597

fn larger<'a>(a: &'a i32, b: &'a i32) -> &'a i32 {
    if *a > *b { a } else { b }
}

pub fn case_too_short() -> i32 {
    let x = 3;
    let r: &i32;
    {
        let y = 8;
        r = larger(&x, &y);
    }
    *r
}
