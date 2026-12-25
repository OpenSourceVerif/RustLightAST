// I. functions with lifetimes

fn larger<'a>(a: &'a i32, b: &'a i32) -> &'a i32 {
    if *a > *b { a } else { b }
}

fn first<'a, 'b>(a: &'a i32, b: &'b i32) -> &'a i32 {
    if *b > 0 { a } else { a }
}

fn choose<'a>(c: bool, a: &'a mut i32, b: &'a mut i32) -> &'a mut i32 {
    if c { a } else { b }
}

pub fn case_larger() -> i32 {
    let x: i32 = 3;
    let y: i32 = 4;
    *larger(&x, &y)
}

// The result does not borrow from y.
pub fn case_result_outlives_the_second_argument() -> i32 {
    let x: i32 = 3;
    let mut r: &i32 = &x;
    let a: i32 = *r;
    {
        let y: i32 = 4;
        r = first(&x, &y);
    }
    a * 10 + *r
}

pub fn case_mutable() -> i32 {
    let mut x: i32 = 3;
    let mut y: i32 = 4;
    *choose(true, &mut x, &mut y) += 5;
    *choose(false, &mut x, &mut y) += 1;
    x * 10 + y
}
