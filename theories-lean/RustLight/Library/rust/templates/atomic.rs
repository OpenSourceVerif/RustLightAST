pub fn new(v: VALUE) -> NAME { ATOMIC { v: ::std::cell::UnsafeCell::new(v) } }
pub unsafe fn from_ptr<'a>(ptr: *mut VALUE) -> &'a NAME { unsafe { &*(ptr as *const NAME) } }
pub fn as_ptr(&self) -> *mut VALUE { self.v.get() }
pub fn get_mut(&mut self) -> &mut VALUE { self.v.get_mut() }
pub fn into_inner(self) -> VALUE { self.v.into_inner() }
pub fn load(&self, order: Ordering) -> VALUE {
    match order {
        Ordering::Release => panic!("there is no such thing as a release load"),
        Ordering::AcqRel => panic!("there is no such thing as an acquire-release load"),
        _ => unsafe { ::std::ptr::read(self.v.get()) },
    }
}
pub fn store(&self, val: VALUE, order: Ordering) {
    match order {
        Ordering::Acquire => panic!("there is no such thing as an acquire store"),
        Ordering::AcqRel => panic!("there is no such thing as an acquire-release store"),
        _ => unsafe { ::std::ptr::write(self.v.get(), val) },
    }
}
pub fn swap(&self, val: VALUE, order: Ordering) -> VALUE { unsafe { ::std::ptr::replace(self.v.get(), val) } }
pub fn compare_exchange(&self, current: VALUE, new: VALUE, success: Ordering, failure: Ordering) -> Result<VALUE, VALUE> {
    match failure {
        Ordering::Release => panic!("there is no such thing as a release failure ordering"),
        Ordering::AcqRel => panic!("there is no such thing as an acquire-release failure ordering"),
        _ => {}
    }
    let old: VALUE = unsafe { ::std::ptr::read(self.v.get()) };
    if old == current { unsafe { ::std::ptr::write(self.v.get(), new); } Ok(old) } else { Err(old) }
}
pub fn compare_exchange_weak(&self, current: VALUE, new: VALUE, success: Ordering, failure: Ordering) -> Result<VALUE, VALUE> {
    self.compare_exchange(current, new, success, failure)
}
pub fn fetch_update<F: FnMut(VALUE) -> Option<VALUE>>(&self, set: Ordering, fetch: Ordering, mut f: F) -> Result<VALUE, VALUE> {
    let old: VALUE = self.load(fetch);
    match f(old) {
        Some(new) => { self.swap(new, set); Ok(old) }
        None => Err(old),
    }
}
