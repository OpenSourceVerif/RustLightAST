// 019. Types / Trait Object / dyn Trait: &dyn Shape, &mut dyn Shape, Box<dyn Shape>
// part: a trait of the program

trait Shape {
    fn area(&self) -> i32;
    fn grow(&mut self);
}

struct Sq(i32);
struct Rect(i32, i32);

impl Shape for Sq {
    fn area(&self) -> i32 {
        self.0 * self.0
    }
    fn grow(&mut self) {
        self.0 += 1;
    }
}

impl Shape for Rect {
    fn area(&self) -> i32 {
        self.0 * self.1
    }
    fn grow(&mut self) {
        self.1 += 1;
    }
}

fn area(s: &dyn Shape) -> i32 {
    s.area()
}

fn grow(s: &mut dyn Shape) {
    s.grow()
}

pub fn case_reference() -> i32 {
    area(&Sq(3)) + area(&Rect(2, 5)) * 100
}

pub fn case_mutable() -> i32 {
    let mut s = Sq(3);
    grow(&mut s);
    s.0
}

pub fn case_boxed() -> i32 {
    let s: Box<dyn Shape> = Box::new(Rect(3, 4));
    s.area()
}
