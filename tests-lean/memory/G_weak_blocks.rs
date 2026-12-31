// The block of an Rc stays as long as there is a Weak; its value has been dropped or moved out.
use std::cell::{Cell, RefCell};

use std::rc::{Rc, Weak};

struct Node { me: RefCell<Weak<Node>>, v: Cell<u32> }

impl Drop for Node {
    fn drop(&mut self) {
        let w: Weak<Node> = self.me.borrow().clone();
        self.v.set(self.v.get() + 1 + w.strong_count() as u32 * 10 + if w.upgrade().is_some() { 100 } else { 0 });
    }
}

pub fn case_make_mut() -> u32 {
    let mut a: Rc<Box<u32>> = Rc::new(Box::new(5));
    let w: Weak<Box<u32>> = Rc::downgrade(&a);
    **Rc::make_mut(&mut a) += 1;
    let gone: bool = w.upgrade().is_none();
    **a * 10 + gone as u32 + w.strong_count() as u32 * 100
}

pub fn case_try_unwrap() -> u32 {
    let a: Rc<Box<u32>> = Rc::new(Box::new(5));
    let w: Weak<Box<u32>> = Rc::downgrade(&a);
    let b: Box<u32> = match Rc::try_unwrap(a) { Ok(b) => b, Err(_) => return 0 };
    let p: *const usize = w.as_ptr() as *const usize;
    let same: bool = unsafe { *p } == &raw const *b as usize;
    *b * 10 + same as u32 + if w.upgrade().is_none() { 100 } else { 0 }
}

pub fn case_weak_to_itself() -> u32 {
    let a: Rc<Node> = Rc::new(Node { me: RefCell::new(Weak::new()), v: Cell::new(1) });
    *a.me.borrow_mut() = Rc::downgrade(&a);
    a.v.get() + Rc::weak_count(&a) as u32
}

pub fn case_value_after_drop() -> u32 {
    let a: Rc<Node> = Rc::new(Node { me: RefCell::new(Weak::new()), v: Cell::new(1) });
    let w: Weak<Node> = Rc::downgrade(&a);
    let v: *const Cell<u32> = &raw const a.v;
    drop(a);
    let n: u32 = unsafe { (*v).get() };
    n * 10 + w.strong_count() as u32
}

pub fn case_two_weaks() -> u32 {
    let a: Rc<u32> = Rc::new(5);
    let v: Weak<u32> = Rc::downgrade(&a);
    let w: Weak<u32> = v.clone();
    let p: *const u32 = v.into_raw();
    drop(a);
    let n: u32 = unsafe { *p };
    let v: Weak<u32> = unsafe { Weak::from_raw(p) };
    drop(v);
    let m: u32 = unsafe { *w.as_ptr() };
    n * 10 + m
}

pub fn case_box_in_block() -> usize {
    let a: Rc<Box<u32>> = Rc::new(Box::new(5));
    let w: Weak<Box<u32>> = Rc::downgrade(&a);
    let n: usize = &raw const **a as usize;
    drop(a);
    (unsafe { *(w.as_ptr() as *const usize) } == n) as usize
}

pub fn case_get_mut() -> u32 {
    let mut a: Rc<u32> = Rc::new(5);
    let w: Weak<u32> = Rc::downgrade(&a);
    let first: bool = Rc::get_mut(&mut a).is_none();
    drop(w);
    let second: bool = Rc::get_mut(&mut a).is_some();
    first as u32 * 10 + second as u32
}

pub fn case_panic_in_drop() -> u32 {
    struct D(u32);
    impl Drop for D { fn drop(&mut self) { self.0 += 1; } }
    let a: Rc<D> = Rc::new(D(3));
    let w: Weak<D> = Rc::downgrade(&a);
    let b: Rc<D> = a.clone();
    drop(a);
    let one: u32 = unsafe { (*w.as_ptr()).0 };
    drop(b);
    one * 10 + unsafe { (*w.as_ptr()).0 }
}
