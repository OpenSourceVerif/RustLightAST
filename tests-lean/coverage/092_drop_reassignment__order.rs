// 092. Ownership & Drop / Drop / Drop on Reassignment: s = String::from("new"); (the old value is dropped first)
// part: order

use std::cell::Cell;
struct D<'a>(i32, &'a Cell<i32>);

impl<'a> Drop for D<'a> {
    fn drop(&mut self) {
        self.1.set(self.1.get() * 10 + self.0);
    }
}

pub fn case_order() -> i32 {
    let log = Cell::new(0);
    {
        let mut _d = D(1, &log);
        _d = D(2, &log);
        log.set(log.get() * 10 + 5);
    }
    log.get()
}
