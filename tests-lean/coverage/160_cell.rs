// 160. Standard Library / Interior Mutability / Cell<T>: c.get(), c.set(5)

use std::cell::Cell;

fn bump(c: &Cell<i32>) {
    c.set(c.get() + 1);
}

pub fn case_shared_write() -> i32 {
    let c = Cell::new(3);
    let r = &c;
    let s = &c;
    bump(r);
    bump(s);
    c.get()
}
