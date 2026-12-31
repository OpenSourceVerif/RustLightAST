impl ::std::cmp::PartialEq for INT { fn eq(&self, other: &INT) -> bool { *self == *other } }
impl ::std::cmp::Eq for INT {}
ORDERED
impl ::std::iter::Step for INT {
    fn forward(start: INT, count: usize) -> INT { start + count as INT }
    fn backward(start: INT, count: usize) -> INT { start - count as INT }
    fn steps_between(start: INT, end: INT) -> usize { (end as usize).wrapping_sub(start as usize) }
}
