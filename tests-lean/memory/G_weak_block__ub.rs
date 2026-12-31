// The bytes of an Rc after the last Weak.
use std::rc::{Rc, Weak};

// expect: ub dangling
pub fn case_without_weak() -> u32 {
    let a: Rc<u32> = Rc::new(5);
    let p: *const u32 = Rc::as_ptr(&a);
    let w: Weak<u32> = Rc::downgrade(&a);
    drop(a);
    drop(w);
    unsafe { *p }
}
