pub trait PartialEq {
    fn eq(&self, other: &Self) -> bool;
    fn ne(&self, other: &Self) -> bool { !self.eq(other) }
}
pub trait Eq: PartialEq {}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Ordering { Less = -1, Equal = 0, Greater = 1 }

impl Ordering {
    pub fn is_eq(self) -> bool { self == ::std::cmp::Ordering::Equal }
    pub fn is_ne(self) -> bool { self != ::std::cmp::Ordering::Equal }
    pub fn is_lt(self) -> bool { self == ::std::cmp::Ordering::Less }
    pub fn is_gt(self) -> bool { self == ::std::cmp::Ordering::Greater }
    pub fn is_le(self) -> bool { self != ::std::cmp::Ordering::Greater }
    pub fn is_ge(self) -> bool { self != ::std::cmp::Ordering::Less }
    pub fn reverse(self) -> ::std::cmp::Ordering {
        match self {
            ::std::cmp::Ordering::Less => ::std::cmp::Ordering::Greater,
            ::std::cmp::Ordering::Equal => ::std::cmp::Ordering::Equal,
            ::std::cmp::Ordering::Greater => ::std::cmp::Ordering::Less,
        }
    }
    pub fn then(self, other: ::std::cmp::Ordering) -> ::std::cmp::Ordering {
        match self { ::std::cmp::Ordering::Equal => other, _ => self }
    }
    pub fn then_with<F: FnOnce() -> ::std::cmp::Ordering>(self, f: F) -> ::std::cmp::Ordering {
        match self { ::std::cmp::Ordering::Equal => f(), _ => self }
    }
}

pub trait PartialOrd: PartialEq {
    fn partial_cmp(&self, other: &Self) -> Option<::std::cmp::Ordering>;
    fn lt(&self, other: &Self) -> bool { match self.partial_cmp(other) { Some(o) => o.is_lt(), None => false } }
    fn le(&self, other: &Self) -> bool { match self.partial_cmp(other) { Some(o) => o.is_le(), None => false } }
    fn gt(&self, other: &Self) -> bool { match self.partial_cmp(other) { Some(o) => o.is_gt(), None => false } }
    fn ge(&self, other: &Self) -> bool { match self.partial_cmp(other) { Some(o) => o.is_ge(), None => false } }
}
pub trait Ord: Eq + PartialOrd {
    fn cmp(&self, other: &Self) -> ::std::cmp::Ordering;
    fn max(self, other: Self) -> Self { if other < self { self } else { other } }
    fn min(self, other: Self) -> Self { if other < self { other } else { self } }
}

pub fn max<T: Ord>(a: T, b: T) -> T { if b < a { a } else { b } }
pub fn min<T: Ord>(a: T, b: T) -> T { if b < a { b } else { a } }

// Slices of bytes are ordered as a whole: all that both have is read.
pub fn read_bytes<T>(a: &[T], b: &[T]) {
    if ::std::mem::size_of::<T>() == 1 {
        let mut i: usize = 0;
        while i < a.len() && i < b.len() {
            unsafe {
                let _left: u8 = ::std::ptr::read(a.as_ptr().add(i) as *const u8);
                let _right: u8 = ::std::ptr::read(b.as_ptr().add(i) as *const u8);
            }
            i += 1;
        }
    }
}
pub fn order_slices<T>(a: &[T], b: &[T]) -> ::std::cmp::Ordering {
    ::std::cmp::read_bytes(a, b);
    let mut i: usize = 0;
    while i < a.len() && i < b.len() {
        let o = a[i].cmp(&b[i]);
        if o.is_ne() { return o; }
        i += 1;
    }
    a.len().cmp(&b.len())
}
pub fn order_slices_partly<T>(a: &[T], b: &[T]) -> Option<::std::cmp::Ordering> {
    ::std::cmp::read_bytes(a, b);
    let mut i: usize = 0;
    while i < a.len() && i < b.len() {
        let o = a[i].partial_cmp(&b[i]);
        if o != Some(::std::cmp::Ordering::Equal) { return o; }
        i += 1;
    }
    a.len().partial_cmp(&b.len())
}

pub fn slices<T, U>(a: &[T], b: &[U]) -> bool {
    if a.len() != b.len() { return false; }
    let mut i: usize = 0;
    while i < a.len() {
        if a[i] != b[i] { return false; }
        i += 1;
    }
    true
}
// Slices of numbers are compared as a whole: all of them are read.
pub fn numbers<T>(a: &[T], b: &[T]) -> bool {
    if a.len() != b.len() { return false; }
    let mut same: bool = true;
    let mut i: usize = 0;
    while i < a.len() {
        if a[i] != b[i] { same = false; }
        i += 1;
    }
    same
}
// The same for `bool` and `char`, which are not looked at as such.
pub fn numbers_as<T, U>(a: &[T], b: &[T]) -> bool {
    unsafe {
        let left: &[U] = ::std::slice::from_raw_parts(a.as_ptr() as *const U, a.len());
        let right: &[U] = ::std::slice::from_raw_parts(b.as_ptr() as *const U, b.len());
        ::std::cmp::numbers(left, right)
    }
}
pub fn strings(a: &str, b: &str) -> bool { ::std::cmp::numbers(a.as_bytes(), b.as_bytes()) }
