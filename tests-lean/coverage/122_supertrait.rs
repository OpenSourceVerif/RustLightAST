// 122. Traits / Definition / Supertrait: trait Named: Shape { }

trait Shape {
    fn area(x: &Self) -> i32;
}

trait Named: Shape {
    fn name(x: &Self) -> i32;
}

struct Sq(i32);

impl Shape for Sq {
    fn area(x: &Sq) -> i32 {
        x.0 * x.0
    }
}

impl Named for Sq {
    fn name(_x: &Sq) -> i32 {
        5
    }
}

fn both<T: Named + Shape>(x: &T) -> i32 {
    <T as Shape>::area(x) * 10 + <T as Named>::name(x)
}

pub fn case_both() -> i32 {
    both(&Sq(3))
}
