// `clone_from` for the types whose `Clone` is not written, see `CheckInstance.settle_clone`.

pub fn any<T: Clone>(to: &mut T, source: &T) { *to = source.clone(); }
pub fn vec<T: Clone>(to: &mut Vec<T>, source: &Vec<T>) {
    to.truncate(source.len());
    let (init, tail): (&[T], &[T]) = source.split_at(to.len());
    to.clone_from_slice(init);
    to.extend_from_slice(tail);
}
pub fn string(to: &mut String, source: &String) { ::std::clone_from::vec(&mut to.vec, &source.vec) }
pub fn boxed<T: Clone>(to: &mut Box<T>, source: &Box<T>) { (**to).clone_from(&**source) }
pub fn array<T: Clone, const N: usize>(to: &mut [T; N], source: &[T; N]) { to.clone_from_slice(source) }
pub fn ref_cell<T: Clone>(to: &mut ::std::cell::RefCell<T>, source: &::std::cell::RefCell<T>) {
    to.get_mut().clone_from(&*source.borrow())
}
pub fn option<T: Clone>(to: &mut Option<T>, source: &Option<T>) {
    if let (Some(a), Some(b)) = (&mut *to, source) { a.clone_from(b); return; }
    *to = source.clone();
}
pub fn result<T: Clone, E: Clone>(to: &mut Result<T, E>, source: &Result<T, E>) {
    if let (Ok(a), Ok(b)) = (&mut *to, source) { a.clone_from(b); return; }
    if let (Err(a), Err(b)) = (&mut *to, source) { a.clone_from(b); return; }
    *to = source.clone();
}
