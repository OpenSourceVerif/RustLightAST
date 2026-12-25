// 119. Traits / Definition / Trait: trait Shape { fn area(&self) -> i32; }

trait Shape {
    fn area(x: &Self) -> i32;
    fn double(x: Self) -> Self;
}

struct Sq(i32);

impl Shape for Sq {
    fn area(x: &Sq) -> i32 {
        x.0 * x.0
    }
    fn double(x: Sq) -> Sq {
        Sq(x.0 * 2)
    }
}

pub fn case_functions() -> i32 {
    let s = <Sq as Shape>::double(Sq(3));
    <Sq as Shape>::area(&s)
}
