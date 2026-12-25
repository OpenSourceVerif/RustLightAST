// 106. Borrowing & Lifetime / Lifetime / Lifetime Annotation: fn longest<'a>(a: &'a str, b: &'a str) -> &'a str

fn larger<'a>(a: &'a i32, b: &'a i32) -> &'a i32 {
    if *a > *b { a } else { b }
}

fn left<'a, 'b>(a: &'a i32, _b: &'b i32) -> &'a i32 {
    a
}

pub fn case_one_lifetime() -> i32 {
    let x = 3;
    let y = 8;
    *larger(&x, &y)
}

pub fn case_two_lifetimes() -> i32 {
    let x = 3;
    let r = {
        let y = 8;
        left(&x, &y)
    };
    *r
}
