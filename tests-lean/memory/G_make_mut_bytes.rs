// `Rc::make_mut` copies all bytes of the block
use std::rc::{Rc, Weak};

#[repr(C)]
#[derive(Clone, Copy)]
pub struct P { a: u8, b: u32 }

// expect: u8 7
pub fn case_with_a_weak() -> u8 {
    let mut a: Rc<P> = Rc::new(P { a: 1, b: 2 });
    let _w: Weak<P> = Rc::downgrade(&a);
    unsafe {
        *(Rc::as_ptr(&a) as *mut u8).add(1) = 7;
        let q: *mut P = &raw mut *Rc::make_mut(&mut a);
        *(q as *mut u8).add(1)
    }
}

// expect: u8 7
pub fn case_with_an_rc() -> u8 {
    let mut a: Rc<P> = Rc::new(P { a: 1, b: 2 });
    let _b: Rc<P> = Rc::clone(&a);
    unsafe {
        *(Rc::as_ptr(&a) as *mut u8).add(1) = 7;
        let q: *mut P = &raw mut *Rc::make_mut(&mut a);
        *(q as *mut u8).add(1)
    }
}

// expect: u8 3
pub fn case_not_a_value() -> u8 {
    let mut a: Rc<bool> = Rc::new(true);
    let _w: Weak<bool> = Rc::downgrade(&a);
    unsafe {
        *(Rc::as_ptr(&a) as *mut u8) = 3;
        *(&raw mut *Rc::make_mut(&mut a) as *mut u8)
    }
}
