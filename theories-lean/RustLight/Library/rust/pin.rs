// `f__2`, `f__3` and `f__4` are the function `f` for other types: the first one that fits is taken.

#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct Pin<P> { pointer: P }

impl<P> Pin<P> {
    pub fn new(pointer: P) -> Pin<P> where P: ::std::marker::UnpinTarget { Pin { pointer } }
    pub unsafe fn new_unchecked(pointer: P) -> Pin<P> { Pin { pointer } }
    pub fn into_inner(pin: Pin<P>) -> P where P: ::std::marker::UnpinTarget { pin.pointer }
    pub unsafe fn into_inner_unchecked(pin: Pin<P>) -> P { pin.pointer }
}
impl<'a, T: ?Sized> Pin<&'a T> {
    pub fn get_ref(self) -> &'a T { self.pointer }
    pub unsafe fn map_unchecked<U, F: FnOnce(&T) -> &U>(self, func: F) -> Pin<&'a U> { Pin { pointer: func(self.pointer) } }
    pub fn as_ref(&self) -> Pin<&T> { Pin { pointer: &*self.pointer } }
    pub fn deref(&self) -> &T { &*self.pointer }
}
impl<'a, T: ?Sized> Pin<&'a mut T> {
    pub fn get_mut(self) -> &'a mut T where T: Unpin { self.pointer }
    pub unsafe fn get_unchecked_mut(self) -> &'a mut T { self.pointer }
    pub fn into_ref(self) -> Pin<&'a T> { Pin { pointer: self.pointer } }
    pub unsafe fn map_unchecked_mut<U, F: FnOnce(&mut T) -> &mut U>(self, func: F) -> Pin<&'a mut U> {
        Pin { pointer: func(self.pointer) }
    }
    pub fn deref__2(&self) -> &T { &*self.pointer }
    pub fn deref_mut(&mut self) -> &mut T { &mut *self.pointer }
    pub fn as_ref__2(&self) -> Pin<&T> { Pin { pointer: &*self.pointer } }
    pub fn as_mut(&mut self) -> Pin<&mut T> { Pin { pointer: &mut *self.pointer } }
}
impl<T: ?Sized> Pin<Box<T>> {
    pub fn deref__3(&self) -> &T { &*self.pointer }
    pub fn deref_mut__2(&mut self) -> &mut T { &mut *self.pointer }
    pub fn as_ref__3(&self) -> Pin<&T> { Pin { pointer: &*self.pointer } }
    pub fn as_mut__2(&mut self) -> Pin<&mut T> { Pin { pointer: &mut *self.pointer } }
}
impl<T: ?Sized> Pin<::std::rc::Rc<T>> {
    pub fn deref__4(&self) -> &T { &*self.pointer }
    pub fn as_ref__4(&self) -> Pin<&T> { Pin { pointer: &*self.pointer } }
}
impl<'a, T> Pin<&'a mut T> {
    pub fn set(&mut self, value: T) { *self.pointer = value; }
}
impl<T> Pin<Box<T>> {
    pub fn set__2(&mut self, value: T) { *self.pointer = value; }
}
