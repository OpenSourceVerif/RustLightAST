#[derive(Clone, Copy, Debug)]
pub struct TryFromSliceError(());

pub fn repeat<T: Clone, const N: usize>(val: T) -> [T; N] {
    let mut val: Option<T> = Some(val);
    ::std::array::from_fn(|i: usize| if i + 1 == N { val.take().unwrap() } else {
        match &val { Some(x) => x.clone(), None => unreachable!() }
    })
}

// Elements that are dropped if a function panics while an array is made.
pub struct Rest<T> { ptr: *mut T, start: usize, end: usize }
impl<T> Drop for Rest<T> {
    fn drop(&mut self) {
        while self.start < self.end {
            let p: *mut T = unsafe { self.ptr.add(self.start) };
            self.start += 1;
            unsafe { ::std::ptr::drop_in_place(p); }
        }
    }
}

pub fn from_fn<T, const N: usize, F: FnMut(usize) -> T>(mut f: F) -> [T; N] {
    let mut array: ::std::mem::MaybeUninit<[T; N]> = ::std::mem::MaybeUninit::uninit();
    let mut done: Rest<T> = Rest { ptr: array.as_mut_ptr() as *mut T, start: 0, end: 0 };
    while done.end < N {
        let x: T = f(done.end);
        unsafe { ::std::ptr::write(done.ptr.add(done.end), x); }
        done.end += 1;
    }
    ::std::mem::forget(done);
    unsafe { array.assume_init() }
}

impl<T, const N: usize> [T; N] {
    pub fn map<U, F: FnMut(T) -> U>(self, mut f: F) -> [U; N] {
        let mut old: ::std::mem::ManuallyDrop<[T; N]> = ::std::mem::ManuallyDrop::new(self);
        let mut rest: Rest<T> = Rest { ptr: (&raw mut *old) as *mut T, start: 0, end: N };
        ::std::array::from_fn(|i| {
            let x: T = unsafe { ::std::ptr::read(rest.ptr.add(i)) };
            rest.start = i + 1;
            f(x)
        })
    }
    pub fn each_ref(&self) -> [&T; N] {
        let p: *const T = self as *const [T; N] as *const T;
        ::std::array::from_fn(|i| unsafe { &*p.add(i) })
    }
    pub fn each_mut(&mut self) -> [&mut T; N] {
        let p: *mut T = self as *mut [T; N] as *mut T;
        ::std::array::from_fn(|i| unsafe { &mut *p.add(i) })
    }
}
