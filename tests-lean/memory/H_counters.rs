// The functions of an `Rc` that use its counters read the value, but not what is in a cell. Those of a `Weak` do not.

use std::cell::Cell;
use std::rc::Rc;

pub fn case_cell() -> u64 {
    unsafe {
        let a: Rc<Cell<u32>> = Rc::new(Cell::new(1));
        let r: &mut u32 = &mut *(Rc::as_ptr(&a) as *mut u32);
        *r = 2;
        let n = Rc::strong_count(&a) as u64;
        *r = 3;
        n + a.get() as u64
    }
}

pub fn case_beside_cell() -> u64 {
    unsafe {
        let a: Rc<(u32, Cell<u32>)> = Rc::new((1, Cell::new(1)));
        let r: &mut u32 = &mut *a.1.as_ptr();
        *r = 2;
        let n = Rc::strong_count(&a) as u64;
        *r = 3;
        n + a.1.get() as u64
    }
}

pub fn case_weak_upgrade() -> u64 {
    unsafe {
        let a: Rc<u32> = Rc::new(1);
        let w = Rc::downgrade(&a);
        let r: &mut u32 = &mut *(Rc::as_ptr(&a) as *mut u32);
        *r = 2;
        let b = w.upgrade();
        let n = w.strong_count() as u64;
        *r = 3;
        n + *a as u64
    }
}

pub fn case_reserved() -> u64 {
    unsafe {
        let a: Rc<u32> = Rc::new(1);
        let r: &mut u32 = &mut *(Rc::as_ptr(&a) as *mut u32);
        let n = Rc::strong_count(&a) as u64;
        *r = 3;
        n + *a as u64
    }
}
