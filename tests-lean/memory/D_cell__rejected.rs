// D. what cells do not allow

use std::cell::{Cell, Ref, RefCell};

struct Counter {
    n: Cell<i32>,
    step: i32,
}

// expect: rejected E0594
pub fn case_field_that_is_no_cell() -> i32 {
    let mut c: Counter = Counter {
        n: Cell::new(1),
        step: 3,
    };
    let r: &Counter = &c;
    r.step = 4;
    c.step = 5;
    c.n.get()
}

// expect: rejected E0596
pub fn case_get_mut_through_shared_reference() -> i32 {
    let mut c: Cell<i32> = Cell::new(1);
    let r: &Cell<i32> = &c;
    *r.get_mut() = 2;
    *c.get_mut()
}

// expect: rejected E0597
pub fn case_guard_outlives_the_cell() -> i32 {
    let d: RefCell<i32> = RefCell::new(1);
    let mut r: Ref<i32> = d.borrow();
    {
        let c: RefCell<i32> = RefCell::new(2);
        r = c.borrow();
    }
    *r
}
