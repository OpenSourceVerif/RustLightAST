// 119. Traits / Definition / Trait: trait Shape { fn area(&self) -> i32; }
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

pub fn case_method() -> i32 {
    Sq(3).area()
}
