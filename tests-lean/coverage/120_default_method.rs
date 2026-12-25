// 120. Traits / Definition / Default Method: trait Shape { fn twice(&self) -> i32 { 2 * self.area() } }

trait Shape {
    fn area(&self) -> i32;
    fn twice(&self) -> i32 {
        2 * self.area()
    }
}

struct A;
struct B;

impl Shape for A {
    fn area(&self) -> i32 {
        3
    }
}

impl Shape for B {
    fn area(&self) -> i32 {
        4
    }
    fn twice(&self) -> i32 {
        1
    }
}

pub fn case_default() -> i32 {
    A.twice() * 10 + B.twice()
}
