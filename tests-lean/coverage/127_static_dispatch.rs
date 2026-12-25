// 127. Traits / Dispatch / Static Dispatch: fn total<T: Shape>(x: &T) -> i32 { x.area() }

trait Shape {
    fn area(x: &Self) -> i32;
}

struct Sq(i32);
struct Rect(i32, i32);

impl Shape for Sq {
    fn area(x: &Sq) -> i32 {
        x.0 * x.0
    }
}

impl Shape for Rect {
    fn area(x: &Rect) -> i32 {
        x.0 * x.1
    }
}

fn total<T: Shape>(x: &T) -> i32 {
    <T as Shape>::area(x) + 1
}

pub fn case_generic() -> i32 {
    total(&Sq(3)) * 100 + total(&Rect(2, 5))
}
