// A `Ref` or a `RefMut` for a part that is gone, or that somebody else has written.
use std::cell::{Ref, RefCell, RefMut};

use std::mem;

// expect: ub dangling
pub fn case_target_gone() -> u32 {
    let c = RefCell::new(Some(Box::new(4u32)));
    let r = Ref::map(c.borrow(), |o| match o { Some(b) => &**b, None => &0 });
    unsafe { *c.as_ptr() = None; }
    *r
}

// expect: ub dangling
pub fn case_cell_gone() -> u32 {
    let c = Box::new(RefCell::new(vec![1u32]));
    let p = Box::into_raw(c);
    let r = Ref::map(unsafe { (*p).borrow() }, |v| &v[0]);
    unsafe { drop(Box::from_raw(p)); }
    mem::drop(r);
    0
}

// expect: ub alias
pub fn case_reference_into_the_part() -> u32 {
    let c = RefCell::new((1u32, 2u32));
    let mut r = RefMut::map(c.borrow_mut(), |p| &mut p.0);
    let x: &mut u32 = &mut *r;
    unsafe { *c.as_ptr() = (3, 4); }
    *x += 1;
    *x
}
