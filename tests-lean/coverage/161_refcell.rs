// 161. Standard Library / Interior Mutability / RefCell<T>: r.borrow(), r.borrow_mut() (panics if already borrowed)

use std::cell::RefCell;

pub fn case_write() -> i32 {
    let r = RefCell::new(Box::new(3));
    **r.borrow_mut() += 1;
    let b = r.borrow();
    **b
}

pub fn case_borrowed_twice() -> i32 {
    let r = RefCell::new(3);
    let _b = r.borrow();
    *r.borrow_mut() = 4;
    0
}
