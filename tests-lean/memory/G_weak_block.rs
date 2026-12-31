// The value of an Rc has been dropped, but its bytes are there as long as there is a Weak.
use std::rc::{Rc, Weak};

// expect: u32 5
pub fn case_read() -> u32 {
    let a: Rc<u32> = Rc::new(5);
    let p: *const u32 = Rc::as_ptr(&a);
    let _w: Weak<u32> = Rc::downgrade(&a);
    drop(a);
    unsafe { *p }
}

// expect: u32 7
pub fn case_write() -> u32 {
    let a: Rc<u32> = Rc::new(5);
    let w: Weak<u32> = Rc::downgrade(&a);
    drop(a);
    let p: *mut u32 = w.as_ptr().cast_mut();
    unsafe { *p = 7; *p }
}
