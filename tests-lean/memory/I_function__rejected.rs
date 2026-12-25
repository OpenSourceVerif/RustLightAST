// I. conflicts through the results of functions

fn larger<'a>(a: &'a i32, b: &'a i32) -> &'a i32 {
    if *a > *b { a } else { b }
}

fn same(r: &mut i32) -> &mut i32 {
    r
}

// expect: rejected E0506
pub fn case_write() -> i32 {
    let mut x: i32 = 5;
    let y: i32 = 6;
    let r: &i32 = larger(&x, &y);
    x = 7;
    *r
}

// expect: rejected E0499
pub fn case_two_mutable() -> i32 {
    let mut x: i32 = 5;
    let r: &mut i32 = same(&mut x);
    let s: &mut i32 = same(&mut x);
    *r = 1;
    *s = 2;
    x
}

// The result may be the second argument.
// expect: rejected E0597
pub fn case_second_argument_gone() -> i32 {
    let x: i32 = 5;
    let mut r: &i32 = &x;
    let a: i32 = *r;
    {
        let y: i32 = 6;
        r = larger(&x, &y);
    }
    a + *r
}
