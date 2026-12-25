// A. Box::leak

fn counter() -> &'static mut i32 {
    Box::leak(Box::new(5))
}

pub fn case_write() -> i32 {
    let r: &'static mut i32 = counter();
    *r += 1;
    *r
}

pub fn case_each_is_a_new_one() -> i32 {
    let a: &'static mut i32 = counter();
    let b: &'static mut i32 = counter();
    *a = 1;
    *b = 2;
    *a * 10 + *b
}
