// 122. Traits / Definition / Supertrait: trait Named: Shape { }
// part: the bound on the subtrait alone

trait Shape {
    fn area(&self) -> i32;
}

trait Named: Shape {
    fn name(&self) -> i32 {
        self.area() + 1
    }
}

struct Sq(i32);

impl Shape for Sq {
    fn area(&self) -> i32 {
        self.0 * self.0
    }
}

impl Named for Sq {}

fn both<T: Named>(x: &T) -> i32 {
    x.area() * 100 + x.name()
}

pub fn case_implied() -> i32 {
    both(&Sq(3))
}
