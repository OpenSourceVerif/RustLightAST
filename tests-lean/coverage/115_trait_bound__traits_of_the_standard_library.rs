// 115. Generics / Constraint / Trait Bound: fn show<T: Display>(x: T), where T: Clone + Debug
// part: traits of the standard library

use std::fmt::{Debug, Display};

fn show<T: Display>(x: T) -> usize {
    x.to_string().len()
}

fn debug<T>(x: T) -> usize
where
    T: Clone + Debug,
{
    format!("{:?}", x.clone()).len()
}

pub fn case_std() -> usize {
    show(-12) * 10 + debug("ab")
}
