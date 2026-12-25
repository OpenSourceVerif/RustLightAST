// D. UnsafeCell

use std::cell::UnsafeCell;

struct MyCell {
    v: UnsafeCell<i32>,
}

fn set(c: &MyCell, x: i32) {
    unsafe {
        *c.v.get() = x;
    }
}

fn get(c: &MyCell) -> i32 {
    unsafe { *c.v.get() }
}

pub fn case_write_through_shared_reference() -> i32 {
    let c: UnsafeCell<i32> = UnsafeCell::new(5);
    let r: &UnsafeCell<i32> = &c;
    unsafe {
        *r.get() += 1;
        *c.get()
    }
}

pub fn case_own_cell() -> i32 {
    let c: MyCell = MyCell {
        v: UnsafeCell::new(1),
    };
    let r: &MyCell = &c;
    set(&c, 2);
    set(r, get(r) + 5);
    get(&c)
}
