pub struct BorrowError;
pub struct BorrowMutError;

impl<T: ?Sized> RefCell<T> {
    pub fn try_borrow(&self) -> Result<Ref<T>, BorrowError> {
        if ::std::intrinsics::ref_cell_state(self) < 0 { Err(BorrowError) } else { Ok(self.borrow()) }
    }
    pub fn try_borrow_mut(&self) -> Result<RefMut<T>, BorrowMutError> {
        if ::std::intrinsics::ref_cell_state(self) != 0 { Err(BorrowMutError) } else { Ok(self.borrow_mut()) }
    }
}
impl<T> RefCell<T> {
    pub fn replace(&self, t: T) -> T { ::std::mem::replace(&mut *self.borrow_mut(), t) }
    pub fn swap(&self, other: &RefCell<T>) { ::std::mem::swap(&mut *self.borrow_mut(), &mut *other.borrow_mut()); }
    pub fn replace_with<F: FnOnce(&mut T) -> T>(&self, f: F) -> T {
        let mut guard: RefMut<T> = self.borrow_mut();
        let place: &mut T = &mut *guard;
        let replacement: T = f(place);
        ::std::mem::replace(place, replacement)
    }
}
impl<T: Default> RefCell<T> {
    pub fn take(&self) -> T { self.replace(<T as Default>::default()) }
}
impl<'b, T: ?Sized> Ref<'b, T> {
    pub fn clone(orig: &Ref<'b, T>) -> Ref<'b, T> {
        let (value, count): (*mut T, *mut isize) = ::std::intrinsics::ref_parts(orig);
        unsafe { *count += 1; }
        ::std::intrinsics::ref_from_parts(value as *const T, count)
    }
    pub fn map<U: ?Sized, F: FnOnce(&T) -> &U>(orig: Ref<'b, T>, f: F) -> Ref<'b, U> {
        let value: *const U = f(&*orig) as *const U;
        let (_, count): (*mut T, *mut isize) = ::std::intrinsics::ref_parts(&orig);
        ::std::mem::forget(orig);
        ::std::intrinsics::ref_from_parts(value, count)
    }
    pub fn filter_map<U: ?Sized, F: FnOnce(&T) -> Option<&U>>(orig: Ref<'b, T>, f: F) -> Result<Ref<'b, U>, Ref<'b, T>> {
        let value: *const U = match f(&*orig) { Some(value) => value as *const U, None => { return Err(orig); } };
        Ok(Ref::map(orig, |_| unsafe { &*value }))
    }
    pub fn map_split<U: ?Sized, V: ?Sized, F: FnOnce(&T) -> (&U, &V)>(orig: Ref<'b, T>, f: F) -> (Ref<'b, U>, Ref<'b, V>) {
        let (a, b): (&U, &V) = f(&*orig);
        let (a, b): (*const U, *const V) = (a as *const U, b as *const V);
        let other: Ref<'b, T> = Ref::clone(&orig);
        (Ref::map(other, |_| unsafe { &*a }), Ref::map(orig, |_| unsafe { &*b }))
    }
}
impl<'b, T: ?Sized> RefMut<'b, T> {
    pub fn map<U: ?Sized, F: FnOnce(&mut T) -> &mut U>(mut orig: RefMut<'b, T>, f: F) -> RefMut<'b, U> {
        let value: *mut U = f(&mut *orig) as *mut U;
        let (_, count): (*mut T, *mut isize) = ::std::intrinsics::ref_mut_parts(&orig);
        ::std::mem::forget(orig);
        ::std::intrinsics::ref_mut_from_parts(value, count)
    }
    pub fn filter_map<U: ?Sized, F: FnOnce(&mut T) -> Option<&mut U>>(mut orig: RefMut<'b, T>, f: F)
        -> Result<RefMut<'b, U>, RefMut<'b, T>> {
        let value: *mut U = match f(&mut *orig) { Some(value) => value as *mut U, None => { return Err(orig); } };
        let (_, count): (*mut T, *mut isize) = ::std::intrinsics::ref_mut_parts(&orig);
        ::std::mem::forget(orig);
        Ok(::std::intrinsics::ref_mut_from_parts(value, count))
    }
    pub fn map_split<U: ?Sized, V: ?Sized, F: FnOnce(&mut T) -> (&mut U, &mut V)>(mut orig: RefMut<'b, T>, f: F)
        -> (RefMut<'b, U>, RefMut<'b, V>) {
        let (a, b): (&mut U, &mut V) = f(&mut *orig);
        let (a, b): (*mut U, *mut V) = (a as *mut U, b as *mut V);
        let (_, count): (*mut T, *mut isize) = ::std::intrinsics::ref_mut_parts(&orig);
        unsafe { *count -= 1; }
        ::std::mem::forget(orig);
        (::std::intrinsics::ref_mut_from_parts(a, count), ::std::intrinsics::ref_mut_from_parts(b, count))
    }
}
impl<T: ?Sized> Cell<T> {
    pub fn from_mut(t: &mut T) -> &Cell<T> { unsafe { &*(t as *mut T as *const Cell<T>) } }
}
impl<T: ?Sized> UnsafeCell<T> {
    pub fn from_mut(value: &mut T) -> &mut UnsafeCell<T> { unsafe { &mut *(value as *mut T as *mut UnsafeCell<T>) } }
    pub fn raw_get(this: *const UnsafeCell<T>) -> *mut T { this as *const T as *mut T }
}
impl<T: Default> Cell<T> {
    pub fn take(&self) -> T { self.replace(<T as Default>::default()) }
}
impl<T: Copy> Cell<T> {
    pub fn update<F: FnOnce(T) -> T>(&self, f: F) { self.set(f(self.get())); }
}
impl<T> Cell<[T]> {
    pub fn as_slice_of_cells(&self) -> &[Cell<T>] { unsafe { &*(self as *const Cell<[T]> as *const [Cell<T>]) } }
}
impl<T, const N: usize> Cell<[T; N]> {
    pub fn as_array_of_cells(&self) -> &[Cell<T>; N] { unsafe { &*(self as *const Cell<[T; N]> as *const [Cell<T>; N]) } }
}

pub fn unsize<T, const N: usize>(cell: &Cell<[T; N]>) -> &Cell<[T]> {
    unsafe { &*(cell as *const Cell<[T; N]> as *const [T; N] as *const [T] as *const Cell<[T]>) }
}

pub struct OnceCell<T> { inner: UnsafeCell<Option<T>> }

impl<T> OnceCell<T> {
    pub fn new() -> OnceCell<T> { OnceCell { inner: UnsafeCell::new(None) } }
    pub fn from_value(value: T) -> OnceCell<T> { OnceCell { inner: UnsafeCell::new(Some(value)) } }
    pub fn get(&self) -> Option<&T> { unsafe { (*self.inner.get()).as_ref() } }
    pub fn get_mut(&mut self) -> Option<&mut T> { self.inner.get_mut().as_mut() }
    pub fn set(&self, value: T) -> Result<(), T> {
        if self.get().is_some() { return Err(value); }
        unsafe { *self.inner.get() = Some(value); }
        Ok(())
    }
    pub fn get_or_init<F: FnOnce() -> T>(&self, f: F) -> &T {
        if self.get().is_none() {
            let value: T = f();
            if self.set(value).is_err() { panic!("reentrant init"); }
        }
        self.get().unwrap()
    }
    pub fn into_inner(self) -> Option<T> { self.inner.into_inner() }
    pub fn take(&mut self) -> Option<T> { ::std::mem::take(self).into_inner() }
}
impl<T> Default for OnceCell<T> { fn default() -> OnceCell<T> { OnceCell::new() } }
