// J. a &mut to what is inside a Cell

use std::cell::Cell;

// expect: ub alias
pub fn case_set_while_borrowed_mutably() -> i32 {
    let c: Cell<i32> = Cell::new(1);
    let a: &mut i32 = unsafe { &mut *c.as_ptr() };
    *a = 2;
    c.set(3);
    *a
}

// expect: ub alias
pub fn case_set_while_borrowed() -> i32 {
    let c: Cell<i32> = Cell::new(1);
    let r: &i32 = unsafe { &*c.as_ptr() };
    c.set(3);
    *r
}
