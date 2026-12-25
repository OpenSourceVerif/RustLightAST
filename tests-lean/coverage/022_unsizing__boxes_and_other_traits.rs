// 022. Types / Conversion / Unsizing Coercion: &[T; N] → &[T], Box<[T; N]> → Box<[T]>, &T → &dyn Trait
// part: boxes and other traits

trait Named {
    fn id(&self) -> u8;
}

impl Named for u16 {
    fn id(&self) -> u8 {
        *self as u8
    }
}

pub fn case_boxed_slice() -> usize {
    let b: Box<[u8]> = Box::new([1, 2, 3]);
    b.len()
}

pub fn case_dyn() -> u8 {
    let x = 9u16;
    let d: &dyn Named = &x;
    d.id()
}
