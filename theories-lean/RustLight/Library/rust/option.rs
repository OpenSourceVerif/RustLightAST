#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Option<T> { None, Some(T) }

impl<T> Option<T> {
    pub fn is_some(&self) -> bool { match self { Some(_) => true, None => false } }
    pub fn is_none(&self) -> bool { match self { Some(_) => false, None => true } }
    pub fn unwrap(self) -> T {
        match self { Some(x) => x, None => panic!("called `Option::unwrap()` on a `None` value") }
    }
    pub fn expect(self, msg: &str) -> T { match self { Some(x) => x, None => ::std::intrinsics::panic_str(msg) } }
    pub fn unwrap_or(self, default: T) -> T { match self { Some(x) => x, None => default } }
    pub fn as_ref(&self) -> Option<&T> { match self { Some(x) => Some(x), None => None } }
    pub fn as_mut(&mut self) -> Option<&mut T> { match self { Some(x) => Some(x), None => None } }
    pub fn take(&mut self) -> Option<T> { ::std::mem::replace(self, None) }
    pub fn replace(&mut self, value: T) -> Option<T> { ::std::mem::replace(self, Some(value)) }
    pub fn insert(&mut self, value: T) -> &mut T {
        *self = Some(value);
        match self { Some(x) => x, None => unreachable!() }
    }
    pub fn map<U, F: FnOnce(T) -> U>(self, f: F) -> Option<U> { match self { Some(x) => Some(f(x)), None => None } }
    pub fn and_then<U, F: FnOnce(T) -> Option<U>>(self, f: F) -> Option<U> { match self { Some(x) => f(x), None => None } }
    pub fn unwrap_or_else<F: FnOnce() -> T>(self, f: F) -> T { match self { Some(x) => x, None => f() } }
    pub unsafe fn unwrap_unchecked(self) -> T {
        match self { Some(x) => x, None => unsafe { ::std::hint::unreachable_unchecked() } }
    }
    pub fn ok_or<E>(self, e: E) -> Result<T, E> { match self { Some(x) => Ok(x), None => Err(e) } }
    pub fn ok_or_else<E, F: FnOnce() -> E>(self, f: F) -> Result<T, E> { match self { Some(x) => Ok(x), None => Err(f()) } }
    pub fn is_some_and<F: FnOnce(T) -> bool>(self, f: F) -> bool { match self { Some(x) => f(x), None => false } }
    pub fn is_none_or<F: FnOnce(T) -> bool>(self, f: F) -> bool { match self { Some(x) => f(x), None => true } }
    pub fn map_or<U, F: FnOnce(T) -> U>(self, default: U, f: F) -> U { match self { Some(x) => f(x), None => default } }
    pub fn map_or_else<U, D: FnOnce() -> U, F: FnOnce(T) -> U>(self, default: D, f: F) -> U {
        match self { Some(x) => f(x), None => default() }
    }
    pub fn and<U>(self, other: Option<U>) -> Option<U> { match self { Some(_) => other, None => None } }
    pub fn or(self, other: Option<T>) -> Option<T> { match self { Some(x) => Some(x), None => other } }
    pub fn or_else<F: FnOnce() -> Option<T>>(self, f: F) -> Option<T> { match self { Some(x) => Some(x), None => f() } }
    pub fn xor(self, other: Option<T>) -> Option<T> {
        match (self, other) { (Some(a), None) => Some(a), (None, Some(b)) => Some(b), _ => None }
    }
    pub fn filter<P: FnOnce(&T) -> bool>(self, predicate: P) -> Option<T> {
        match self { Some(x) => if predicate(&x) { Some(x) } else { None }, None => None }
    }
    pub fn zip<U>(self, other: Option<U>) -> Option<(T, U)> { match (self, other) { (Some(a), Some(b)) => Some((a, b)), _ => None } }
    pub fn get_or_insert(&mut self, value: T) -> &mut T {
        if self.is_none() { *self = Some(value); }
        match self { Some(x) => x, None => unreachable!() }
    }
    pub fn get_or_insert_with<F: FnOnce() -> T>(&mut self, f: F) -> &mut T {
        if self.is_none() { *self = Some(f()); }
        match self { Some(x) => x, None => unreachable!() }
    }
    pub fn take_if<P: FnOnce(&mut T) -> bool>(&mut self, predicate: P) -> Option<T> {
        let taken: bool = match self { Some(x) => predicate(x), None => false };
        if taken { self.take() } else { None }
    }
    pub fn into_iter(self) -> IntoIter<T> { IntoIter { item: self } }
    pub fn iter(&self) -> IntoIter<&T> { self.as_ref().into_iter() }
    pub fn iter_mut(&mut self) -> IntoIter<&mut T> { self.as_mut().into_iter() }
    pub fn as_slice(&self) -> &[T] { match self { Some(x) => ::std::slice::from_ref(x), None => &[] } }
    pub fn as_mut_slice(&mut self) -> &mut [T] { match self { Some(x) => ::std::slice::from_mut(x), None => &mut [] } }
}

// Also what `iter` and `iter_mut` give, where the item is a reference.
pub struct IntoIter<T> { item: Option<T> }
impl<T> Iterator for IntoIter<T> {
    type Item = T;
    fn next(&mut self) -> Option<T> { self.item.take() }
    fn next_back(&mut self) -> Option<T> { self.item.take() }
    fn len(&self) -> usize { if self.item.is_some() { 1 } else { 0 } }
    fn size_hint(&self) -> (usize, Option<usize>) { (self.len(), Some(self.len())) }
    fn trusted_len(&self) -> Option<usize> { Some(self.len()) }
}
impl<T: Default> Option<T> {
    pub fn unwrap_or_default(self) -> T { match self { Some(x) => x, None => <T as Default>::default() } }
}
impl<T: Copy> Option<&T> {
    pub fn copied(self) -> Option<T> { match self { Some(x) => Some(*x), None => None } }
}
impl<T: Copy> Option<&mut T> {
    pub fn copied__2(self) -> Option<T> { match self { Some(x) => Some(*x), None => None } }
}
impl<T: Clone> Option<&T> {
    pub fn cloned(self) -> Option<T> { match self { Some(x) => Some(x.clone()), None => None } }
}
impl<T: Clone> Option<&mut T> {
    pub fn cloned__2(self) -> Option<T> { match self { Some(x) => Some(x.clone()), None => None } }
}
impl<T> Option<Option<T>> {
    pub fn flatten(self) -> Option<T> { match self { Some(x) => x, None => None } }
}
impl<T, E> Option<Result<T, E>> {
    pub fn transpose(self) -> Result<Option<T>, E> {
        match self { Some(Ok(x)) => Ok(Some(x)), Some(Err(e)) => Err(e), None => Ok(None) }
    }
}
impl<T, U> Option<(T, U)> {
    pub fn unzip(self) -> (Option<T>, Option<U>) { match self { Some((a, b)) => (Some(a), Some(b)), None => (None, None) } }
}

impl<T> Default for Option<T> { fn default() -> Option<T> { None } }
