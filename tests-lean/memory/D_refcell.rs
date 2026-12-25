// D. RefCell

use std::cell::{Ref, RefCell, RefMut};
use std::rc::Rc;

pub fn case_borrow_and_borrow_mut() -> i32 {
    let c: RefCell<i32> = RefCell::new(5);
    *c.borrow_mut() += 1;
    *c.borrow_mut() += 1;
    let x: i32 = *c.borrow();
    x
}

pub fn case_guard_ends_with_its_block() -> i32 {
    let c: RefCell<i32> = RefCell::new(5);
    {
        let mut r: RefMut<i32> = c.borrow_mut();
        *r = 6;
    }
    let s: Ref<i32> = c.borrow();
    *s
}

pub fn case_guard_dropped() -> i32 {
    let c: RefCell<i32> = RefCell::new(5);
    let r: Ref<i32> = c.borrow();
    let x: i32 = *r;
    drop(r);
    *c.borrow_mut() = 7;
    x * 10 + c.into_inner()
}

pub fn case_try_borrow() -> bool {
    let c: RefCell<i32> = RefCell::new(5);
    let a: bool = c.try_borrow_mut().is_ok();
    let _r: Ref<i32> = c.borrow();
    a && c.try_borrow().is_ok() && c.try_borrow_mut().is_err()
}

pub fn case_shared_by_two_owners() -> i32 {
    let a: Rc<RefCell<i32>> = Rc::new(RefCell::new(1));
    let b: Rc<RefCell<i32>> = Rc::clone(&a);
    *a.borrow_mut() += 1;
    *b.borrow_mut() *= 5;
    let x: i32 = *a.borrow();
    x
}

fn copy(from: &RefCell<i32>, to: &RefCell<i32>) {
    let r: Ref<i32> = from.borrow();
    *to.borrow_mut() = *r;
}

pub fn case_reader_after_writer() -> i32 {
    let c: RefCell<i32> = RefCell::new(5);
    let _r: RefMut<i32> = c.borrow_mut();
    let s: Ref<i32> = c.borrow();
    *s
}

pub fn case_writer_after_reader() -> i32 {
    let c: RefCell<i32> = RefCell::new(5);
    copy(&c, &c);
    c.into_inner()
}

// The guard of the right side lives until the end of the statement.
pub fn case_within_a_statement() -> i32 {
    let c: RefCell<i32> = RefCell::new(5);
    *c.borrow_mut() = *c.borrow() + 1;
    c.into_inner()
}
