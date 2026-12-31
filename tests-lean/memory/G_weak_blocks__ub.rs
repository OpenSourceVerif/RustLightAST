// The block of an Rc after the last Weak, and an owner more where there is none.
use std::cell::{Cell, RefCell};

use std::rc::{Rc, Weak};

struct Node { me: RefCell<Weak<Node>>, v: Cell<u32> }

impl Drop for Node {
    fn drop(&mut self) {
        let w: Weak<Node> = self.me.borrow().clone();
        self.v.set(self.v.get() + 1 + w.strong_count() as u32 * 10 + if w.upgrade().is_some() { 100 } else { 0 });
    }
}

// expect: ub dangling
pub fn case_value_after_weak() -> u32 {
    let a: Rc<Node> = Rc::new(Node { me: RefCell::new(Weak::new()), v: Cell::new(1) });
    let w: Weak<Node> = Rc::downgrade(&a);
    let v: *const Cell<u32> = &raw const a.v;
    drop(a);
    drop(w);
    unsafe { (*v).get() }
}

// expect: ub dangling
pub fn case_two_weaks_gone() -> u32 {
    let a: Rc<u32> = Rc::new(5);
    let v: Weak<u32> = Rc::downgrade(&a);
    let w: Weak<u32> = v.clone();
    let p: *const u32 = w.as_ptr();
    drop(v);
    drop(a);
    drop(w);
    unsafe { *p }
}

// expect: ub dangling
pub fn case_box_in_block_used() -> u32 {
    let a: Rc<Box<u32>> = Rc::new(Box::new(5));
    let w: Weak<Box<u32>> = Rc::downgrade(&a);
    drop(a);
    unsafe { **w.as_ptr() }
}

// expect: ub other
pub fn case_count_without_owner() -> usize {
    let a: Rc<u32> = Rc::new(5);
    let w: Weak<u32> = Rc::downgrade(&a);
    drop(a);
    unsafe { Rc::increment_strong_count(w.as_ptr()); }
    w.strong_count()
}
