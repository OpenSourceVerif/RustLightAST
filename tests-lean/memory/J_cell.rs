// J. a Cell behind & may be written by others

use std::cell::Cell;

fn write_beside(c: &Cell<i32>, p: *mut i32) -> i32 {
    let x: i32 = c.get();
    unsafe {
        *p = 5;
    }
    x * 10 + c.get()
}

pub fn case_two_references_in_turn() -> i32 {
    let c: Cell<i32> = Cell::new(1);
    let r: &Cell<i32> = &c;
    let s: &Cell<i32> = &c;
    r.set(2);
    s.set(s.get() + 1);
    r.set(r.get() + 1);
    s.get()
}

pub fn case_pointer_beside_a_reference() -> i32 {
    let c: Cell<i32> = Cell::new(1);
    let r: &Cell<i32> = &c;
    let p: *mut i32 = c.as_ptr();
    unsafe {
        *p = 2;
    }
    r.set(r.get() + 1);
    unsafe { *p }
}

pub fn case_parameter() -> i32 {
    let c: Cell<i32> = Cell::new(1);
    write_beside(&c, c.as_ptr())
}
