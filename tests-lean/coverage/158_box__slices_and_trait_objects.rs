// 158. Standard Library / Smart Pointer / Box<T>: Box::new(5), Box<[T]>, Box<dyn Trait>
// part: slices and trait objects

trait Shape {
    fn area(&self) -> usize;
}

impl Shape for u8 {
    fn area(&self) -> usize {
        *self as usize
    }
}

pub fn case_unsized() -> usize {
    let b: Box<[i32]> = Box::new([1, 2, 3]);
    let s: Box<dyn Shape> = Box::new(4u8);
    b.len() * 10 + s.area()
}
