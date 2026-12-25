// 159. Standard Library / Smart Pointer / Rc<T> & Weak<T>: Rc::new(x), Rc::clone(&a), Rc::strong_count(&a), Rc::downgrade(&a)
// part: counts and Weak

use std::rc::{Rc, Weak};

pub fn case_counts() -> usize {
    let a = Rc::new(5);
    let b = Rc::clone(&a);
    let w = Rc::downgrade(&a);
    let n = Rc::strong_count(&b) * 100 + Rc::weak_count(&a) * 10;
    n + w.upgrade().is_some() as usize
}

pub fn case_weak_ends() -> bool {
    let w: Weak<i32>;
    {
        let a = Rc::new(5);
        w = Rc::downgrade(&a);
    }
    w.upgrade().is_none()
}
