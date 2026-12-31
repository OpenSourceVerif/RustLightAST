// `Rc::make_mut` calls `clone` if the type is not `Copy`
use std::rc::{Rc, Weak};

#[repr(C)]
#[derive(Clone)]
pub struct Q { a: u8, b: u32 }

// expect: ub uninit
pub fn case_with_an_rc_not_copy() -> u8 {
    let mut a: Rc<Q> = Rc::new(Q { a: 1, b: 2 });
    let _b: Rc<Q> = Rc::clone(&a);
    unsafe {
        *(Rc::as_ptr(&a) as *mut u8).add(1) = 7;
        let q: *mut Q = &raw mut *Rc::make_mut(&mut a);
        *(q as *mut u8).add(1)
    }
}
