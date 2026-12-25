// H. owners in a cycle

use std::cell::RefCell;
use std::rc::{Rc, Weak};

struct Parent {
    value: i32,
    child: RefCell<Option<Rc<Child>>>,
}

struct Child {
    value: i32,
    parent: RefCell<Weak<Parent>>,
}

struct Ring {
    value: i32,
    next: RefCell<Option<Rc<Ring>>>,
}

pub fn case_child_knows_its_parent() -> i32 {
    let child: Rc<Child> = Rc::new(Child {
        value: 2,
        parent: RefCell::new(Weak::new()),
    });
    let parent: Rc<Parent> = Rc::new(Parent {
        value: 1,
        child: RefCell::new(None),
    });
    *child.parent.borrow_mut() = Rc::downgrade(&parent);
    *parent.child.borrow_mut() = Some(Rc::clone(&child));
    let up: i32 = match child.parent.borrow().upgrade() {
        Some(p) => p.value,
        None => 0,
    };
    let down: i32 = match &*parent.child.borrow() {
        Some(c) => c.value,
        None => 0,
    };
    drop(parent);
    let gone: bool = child.parent.borrow().upgrade().is_none();
    if gone { up * 10 + down } else { 0 }
}

// Two owners that own each other are never freed.
pub fn case_cycle() -> i32 {
    let a: Rc<Ring> = Rc::new(Ring {
        value: 1,
        next: RefCell::new(None),
    });
    let b: Rc<Ring> = Rc::new(Ring {
        value: 2,
        next: RefCell::new(Some(Rc::clone(&a))),
    });
    *a.next.borrow_mut() = Some(Rc::clone(&b));
    let w: Weak<Ring> = Rc::downgrade(&a);
    let n: i32 = b.value;
    drop(a);
    drop(b);
    match w.upgrade() {
        Some(a) => n * 10 + a.value,
        None => 0,
    }
}
