// 135. Closures / Capture / By Shared Reference: let f = || x + 1;

pub fn case_read() -> i32 {
    let x = 4;
    let f = || x + 1;
    f() * 10 + x
}

pub fn case_two_closures() -> i32 {
    let b = Box::new(4);
    let f = || *b + 1;
    let g = || *b * 2;
    f() * 100 + g() * 10 + *b
}
