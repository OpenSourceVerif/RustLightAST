// H. Weak

use std::rc::{Rc, Weak};

pub fn case_upgrade() -> i32 {
    let a: Rc<i32> = Rc::new(5);
    let w: Weak<i32> = Rc::downgrade(&a);
    match w.upgrade() {
        Some(b) => *b * 10 + Rc::strong_count(&a) as i32,
        None => 0,
    }
}

pub fn case_upgrade_after_the_last_owner() -> bool {
    let a: Rc<i32> = Rc::new(5);
    let w: Weak<i32> = Rc::downgrade(&a);
    drop(a);
    w.upgrade().is_none()
}

pub fn case_counts() -> usize {
    let a: Rc<i32> = Rc::new(5);
    let w: Weak<i32> = Rc::downgrade(&a);
    let _v: Weak<i32> = w.clone();
    Rc::strong_count(&a) * 10 + Rc::weak_count(&a)
}
