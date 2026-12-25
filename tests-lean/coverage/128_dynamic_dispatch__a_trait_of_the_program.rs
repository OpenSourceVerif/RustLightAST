// 128. Traits / Dispatch / Dynamic Dispatch: let s: &dyn Shape = &sq; s.area(); (through a vtable)
// part: a trait of the program

trait Shape {
    fn area(&self) -> i32;
}

struct Sq(i32);
struct Rect(i32, i32);

impl Shape for Sq {
    fn area(&self) -> i32 {
        self.0 * self.0
    }
}

impl Shape for Rect {
    fn area(&self) -> i32 {
        self.0 * self.1
    }
}

pub fn case_shapes() -> i32 {
    let sq = Sq(3);
    let r = Rect(2, 5);
    let mut s: &dyn Shape = &sq;
    let a = s.area();
    s = &r;
    a * 100 + s.area()
}
