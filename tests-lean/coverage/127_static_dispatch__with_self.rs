// 127. Traits / Dispatch / Static Dispatch: fn total<T: Shape>(x: &T) -> i32 { x.area() }
// part: with self

trait Shape {
    fn area(&self) -> i32;
}

struct Sq(i32);

impl Shape for Sq {
    fn area(&self) -> i32 {
        self.0 * self.0
    }
}

fn total<T: Shape>(x: &T) -> i32 {
    x.area()
}

pub fn case_method() -> i32 {
    total(&Sq(3))
}
