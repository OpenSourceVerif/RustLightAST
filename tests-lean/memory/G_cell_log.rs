// G. drop with a reference in the value

use std::cell::Cell;

struct D<'a> {
    n: i32,
    log: &'a Cell<i32>,
}

impl<'a> Drop for D<'a> {
    fn drop(&mut self) {
        self.log.set(self.log.get() * 10 + self.n);
    }
}

pub fn case_locals() -> i32 {
    let log: Cell<i32> = Cell::new(0);
    {
        let _a: D = D { n: 1, log: &log };
        let _b: D = D { n: 2, log: &log };
    }
    log.get()
}

pub fn case_field_changed_before_the_drop() -> i32 {
    let log: Cell<i32> = Cell::new(0);
    {
        let mut a: D = D { n: 1, log: &log };
        let _b: D = D { n: 2, log: &log };
        a.n = 7;
    }
    log.get()
}
