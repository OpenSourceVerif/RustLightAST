// The number of a variant.
#[derive(Debug)]
pub struct Discriminant<T> { number: isize, marker: ::std::marker::PhantomData<T> }
impl<T> PartialEq for Discriminant<T> { fn eq(&self, other: &Discriminant<T>) -> bool { self.number == other.number } }
impl<T> Eq for Discriminant<T> {}
impl<T> Clone for Discriminant<T> { fn clone(&self) -> Discriminant<T> { *self } }
impl<T> Copy for Discriminant<T> {}
pub fn discriminant<T>(v: &T) -> Discriminant<T> {
    Discriminant { number: ::std::intrinsics::variant_of(v), marker: ::std::marker::PhantomData }
}
pub fn drop<T>(_x: T) {}
pub fn take<T: Default>(dest: &mut T) -> T { ::std::mem::replace(dest, <T as Default>::default()) }

impl<T> MaybeUninit<T> {
    pub unsafe fn assume_init_read(&self) -> T { unsafe { ::std::ptr::read(self.as_ptr()) } }
    pub unsafe fn assume_init_drop(&mut self) { unsafe { ::std::ptr::drop_in_place(self.as_mut_ptr()) } }
}
impl<T> [::std::mem::MaybeUninit<T>] {
    pub unsafe fn assume_init_ref(&self) -> &[T] { unsafe { &*(self as *const [::std::mem::MaybeUninit<T>] as *const [T]) } }
    pub unsafe fn assume_init_mut(&mut self) -> &mut [T] { unsafe { &mut *(self as *mut [::std::mem::MaybeUninit<T>] as *mut [T]) } }
    pub fn write_copy_of_slice(&mut self, src: &[T]) -> &mut [T] where T: Copy {
        unsafe {
            self.copy_from_slice(::std::slice::from_raw_parts(src.as_ptr() as *const ::std::mem::MaybeUninit<T>, src.len()));
            self.assume_init_mut()
        }
    }
    pub fn write_clone_of_slice(&mut self, src: &[T]) -> &mut [T] where T: Clone {
        if self.len() != src.len() { panic!("destination and source slices have different lengths"); }
        let mut i: usize = 0;
        while i < src.len() {
            self[i].write(src[i].clone());
            i += 1;
        }
        unsafe { self.assume_init_mut() }
    }
}
