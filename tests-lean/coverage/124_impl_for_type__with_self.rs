// 124. Traits / Implementation / Impl for Type: impl Shape for Sq { fn area(&self) -> i32 { .. } }
// part: with self

trait Area {
    fn area(&self) -> i32;
}

struct Sq(i32);

impl Area for Sq {
    fn area(&self) -> i32 {
        self.0 * self.0
    }
}

pub fn case_method() -> i32 {
    let s = Sq(4);
    s.area()
}
