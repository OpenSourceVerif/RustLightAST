// 091. Ownership & Drop / Drop / Drop Order: locals in reverse order of declaration; fields in declaration order

use std::cell::Cell;
struct D<'a>(i32, &'a Cell<i32>);

impl<'a> Drop for D<'a> {
    fn drop(&mut self) {
        self.1.set(self.1.get() * 10 + self.0);
    }
}

pub fn case_locals() -> i32 {
    let log = Cell::new(0);
    {
        let _a = D(1, &log);
        let _b = D(2, &log);
        let _ = D(3, &log);
    }
    log.get()
}

pub fn case_fields() -> i32 {
    let log = Cell::new(0);
    {
        let _t = (D(1, &log), D(2, &log));
    }
    log.get()
}
