pub trait Drop { fn drop(&mut self); }
pub trait Not { fn not(self) -> Self; }
impl Not for bool { fn not(self) -> bool { !self } }
// Their functions are found by themselves, see `Env.register_impl`.
pub trait Deref {}
pub trait DerefMut {}
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Range<T> { pub start: T, pub end: T }
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RangeInclusive<T> { start: T, end: T, exhausted: bool }
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RangeFrom<T> { pub start: T }
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RangeTo<T> { pub end: T }
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RangeToInclusive<T> { pub end: T }
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RangeFull {}
