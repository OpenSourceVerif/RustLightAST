use std::cell::{Cell, UnsafeCell};
use std::marker::PhantomData;
use std::ops::Deref;
use std::ptr::NonNull;

struct RcBox<T> {
    strong: Cell<usize>,
    value: T,
}

struct MyRc<T> {
    ptr: NonNull<RcBox<T>>,
    phantom: PhantomData<RcBox<T>>,
}

impl<T> MyRc<T> {
    fn new(value: T) -> MyRc<T> {
        let boxed = Box::new(RcBox { strong: Cell::new(1), value });
        MyRc { ptr: unsafe { NonNull::new_unchecked(Box::into_raw(boxed)) }, phantom: PhantomData }
    }
    fn count(this: &Self) -> usize {
        unsafe { this.ptr.as_ref().strong.get() }
    }
    fn get_mut(this: &mut Self) -> Option<&mut T> {
        if MyRc::count(this) == 1 { unsafe { Some(&mut (*this.ptr.as_ptr()).value) } } else { None }
    }
}

impl<T> Clone for MyRc<T> {
    fn clone(&self) -> Self {
        let inner = unsafe { self.ptr.as_ref() };
        inner.strong.set(inner.strong.get() + 1);
        MyRc { ptr: self.ptr, phantom: PhantomData }
    }
}

impl<T> Deref for MyRc<T> {
    type Target = T;
    fn deref(&self) -> &T {
        unsafe { &self.ptr.as_ref().value }
    }
}

impl<T> Drop for MyRc<T> {
    fn drop(&mut self) {
        unsafe {
            let n = self.ptr.as_ref().strong.get() - 1;
            self.ptr.as_ref().strong.set(n);
            if n == 0 {
                drop(Box::from_raw(self.ptr.as_ptr()));
            }
        }
    }
}

struct MyCell<T> {
    value: UnsafeCell<T>,
}

impl<T: Copy> MyCell<T> {
    const fn new(value: T) -> Self {
        MyCell { value: UnsafeCell::new(value) }
    }
    fn get(&self) -> T {
        unsafe { *self.value.get() }
    }
    fn set(&self, v: T) {
        unsafe { *self.value.get() = v; }
    }
    fn update<F: FnOnce(T) -> T>(&self, f: F) {
        self.set(f(self.get()));
    }
}

pub fn case_rc() -> usize {
    let a = MyRc::new(Box::new(5usize));
    let b = a.clone();
    let c = b.clone();
    let n = MyRc::count(&a);
    drop(b);
    n * 10 + MyRc::count(&c) + **a
}

pub fn case_get_mut() -> i32 {
    let mut a = MyRc::new(5);
    if let Some(x) = MyRc::get_mut(&mut a) {
        *x += 1;
    }
    let b = a.clone();
    let none = MyRc::get_mut(&mut a).is_none();
    *b + none as i32
}

pub fn case_cell() -> i32 {
    let c = MyCell::new(3);
    let r = &c;
    let s = &c;
    r.set(4);
    s.update(|x| x * 10);
    c.get() + r.get()
}
