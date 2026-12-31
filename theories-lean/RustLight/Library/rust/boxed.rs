impl<T> Box<T> {
    pub fn pin(x: T) -> ::std::pin::Pin<Box<T>> { unsafe { ::std::pin::Pin::new_unchecked(Box::new(x)) } }
    pub fn new_uninit() -> Box<::std::mem::MaybeUninit<T>> { Box::new(::std::mem::MaybeUninit::uninit()) }
    pub fn new_zeroed() -> Box<::std::mem::MaybeUninit<T>> {
        let mut b: Box<::std::mem::MaybeUninit<T>> = Box::new(::std::mem::MaybeUninit::uninit());
        unsafe { ::std::ptr::write_bytes((*b).as_mut_ptr(), 0, 1); }
        b
    }
}
impl<T> Box<[T]> {
    pub fn new_uninit_slice(len: usize) -> Box<[::std::mem::MaybeUninit<T>]> {
        let mut v: Vec<::std::mem::MaybeUninit<T>> = Vec::with_capacity(len);
        unsafe { v.set_len(len); }
        v.into_boxed_slice()
    }
    pub fn new_zeroed_slice(len: usize) -> Box<[::std::mem::MaybeUninit<T>]> {
        let mut v: Box<[::std::mem::MaybeUninit<T>]> = Box::new_uninit_slice(len);
        unsafe { v.as_mut_ptr().write_bytes(0, len); }
        v
    }
}
impl<T> Box<::std::mem::MaybeUninit<T>> {
    pub unsafe fn assume_init(self) -> Box<T> { unsafe { Box::from_raw(Box::into_raw(self) as *mut T) } }
    pub fn write(mut boxed: Box<::std::mem::MaybeUninit<T>>, value: T) -> Box<T> {
        (*boxed).write(value);
        unsafe { boxed.assume_init() }
    }
}
impl<T> Box<[::std::mem::MaybeUninit<T>]> {
    pub unsafe fn assume_init__2(self) -> Box<[T]> { unsafe { Box::from_raw(Box::into_raw(self) as *mut [T]) } }
}
impl<T: ?Sized> Box<T> {
    pub fn into_pin(boxed: Box<T>) -> ::std::pin::Pin<Box<T>> { unsafe { ::std::pin::Pin::new_unchecked(boxed) } }
}
