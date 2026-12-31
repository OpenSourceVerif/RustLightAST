impl<T: ?Sized> Rc<T> {
    pub fn get_mut(this: &mut Rc<T>) -> Option<&mut T> {
        if Rc::strong_count(this) == 1 && Rc::weak_count(this) == 0 {
            Some(unsafe { ::std::intrinsics::rc_get_mut(this) })
        } else {
            None
        }
    }
    pub unsafe fn increment_strong_count(ptr: *const T) {
        unsafe {
            let rc: Rc<T> = Rc::from_raw(ptr);
            ::std::mem::forget(Rc::clone(&rc));
            ::std::mem::forget(rc);
        }
    }
    pub unsafe fn decrement_strong_count(ptr: *const T) { unsafe { drop(Rc::from_raw(ptr)); } }
}
impl<T> Rc<T> {
    pub fn try_unwrap(this: Rc<T>) -> Result<T, Rc<T>> {
        if Rc::strong_count(&this) != 1 { return Err(this); }
        unsafe {
            let value: T = ::std::ptr::read(Rc::as_ptr(&this));
            ::std::intrinsics::rc_leave(this);
            Ok(value)
        }
    }
    pub fn into_inner(this: Rc<T>) -> Option<T> { Rc::try_unwrap(this).ok() }
    pub fn pin(value: T) -> ::std::pin::Pin<Rc<T>> { unsafe { ::std::pin::Pin::new_unchecked(Rc::new(value)) } }
    pub fn new_uninit() -> Rc<::std::mem::MaybeUninit<T>> { Rc::new(::std::mem::MaybeUninit::uninit()) }
    pub fn new_zeroed() -> Rc<::std::mem::MaybeUninit<T>> {
        let mut rc: Rc<::std::mem::MaybeUninit<T>> = Rc::new_uninit();
        unsafe { ::std::ptr::write_bytes(::std::intrinsics::rc_get_mut(&mut rc), 0, 1); }
        rc
    }
}
impl<T> Rc<[T]> {
    pub fn new_uninit_slice(len: usize) -> Rc<[::std::mem::MaybeUninit<T>]> {
        ::std::convert::rc_box(<Box<[T]>>::new_uninit_slice(len))
    }
    pub fn new_zeroed_slice(len: usize) -> Rc<[::std::mem::MaybeUninit<T>]> {
        ::std::convert::rc_box(<Box<[T]>>::new_zeroed_slice(len))
    }
}
impl<T> Rc<::std::mem::MaybeUninit<T>> {
    pub unsafe fn assume_init(self) -> Rc<T> { unsafe { Rc::from_raw(Rc::into_raw(self) as *const T) } }
}
impl<T> Rc<[::std::mem::MaybeUninit<T>]> {
    pub unsafe fn assume_init__2(self) -> Rc<[T]> { unsafe { Rc::from_raw(Rc::into_raw(self) as *const [T]) } }
}
impl<T: Clone> Rc<T> {
    pub fn make_mut(this: &mut Rc<T>) -> &mut T {
        if Rc::strong_count(this) != 1 {
            let copy: Rc<T> = if ::std::intrinsics::is_copy::<T>() {
                unsafe { ::std::intrinsics::rc_copy(this) }
            } else {
                Rc::new((**this).clone())
            };
            *this = copy;
        } else if Rc::weak_count(this) != 0 {
            unsafe {
                let copy: Rc<T> = ::std::intrinsics::rc_copy(this);
                ::std::intrinsics::rc_leave(::std::mem::replace(this, copy));
            }
        }
        unsafe { ::std::intrinsics::rc_get_mut(this) }
    }
}
impl<T: Clone> Rc<T> {
    pub fn unwrap_or_clone(this: Rc<T>) -> T { match Rc::try_unwrap(this) { Ok(value) => value, Err(rc) => (*rc).clone() } }
}
impl<T: ?Sized> Weak<T> {
    pub fn upgrade(&self) -> Option<Rc<T>> {
        if self.strong_count() == 0 { None } else { Some(unsafe { ::std::intrinsics::weak_upgrade(self) }) }
    }
    pub fn weak_count(&self) -> usize { match self.upgrade() { Some(rc) => Rc::weak_count(&rc), None => 0 } }
    pub fn into_raw(self) -> *const T {
        let ptr: *const T = self.as_ptr();
        ::std::mem::forget(self);
        ptr
    }
    pub fn ptr_eq(&self, other: &Weak<T>) -> bool { self.as_ptr() == other.as_ptr() }
}
