// L. `Deref` gives a reference to a part of what it borrows

use std::ops::{Deref, DerefMut};

struct Shared(i32);

impl Deref for Shared {
    type Target = i32;
    fn deref(&self) -> &i32 {
        &self.0
    }
}

struct Owner(Box<i32>, Vec<i32>);

impl Deref for Owner {
    type Target = Vec<i32>;
    fn deref(&self) -> &Vec<i32> {
        &self.1
    }
}

impl DerefMut for Owner {
    fn deref_mut(&mut self) -> &mut Vec<i32> {
        &mut self.1
    }
}

// expect: rejected E0594
pub fn case_no_deref_mut() -> i32 {
    let mut s = Shared(1);
    *s = 2;
    *s
}

// expect: rejected E0596
pub fn case_borrow_without_deref_mut() -> i32 {
    let mut s = Shared(1);
    let r = &mut *s;
    *r = 2;
    *s
}

// expect: rejected E0596
pub fn case_not_mutable() -> usize {
    let o = Owner(Box::new(1), Vec::new());
    o.push(1);
    o.len()
}

// expect: rejected E0502
pub fn case_push_while_borrowed() -> i32 {
    let mut o = Owner(Box::new(1), vec![1]);
    let r = &o[0];
    o.push(2);
    *r
}

// expect: rejected E0502
pub fn case_whole_borrowed() -> i32 {
    let mut o = Owner(Box::new(1), vec![1]);
    let r = &o.0;
    o.push(2);
    **r
}

// expect: rejected E0507
pub fn case_move_out() -> usize {
    let o = Owner(Box::new(1), vec![1]);
    let v = *o;
    v.len()
}

// expect: rejected E0505
pub fn case_moved_while_borrowed() -> i32 {
    let o = Owner(Box::new(1), vec![1]);
    let r = &o[0];
    drop(o);
    *r
}

// expect: rejected E0502
pub fn case_no_two_phases() -> usize {
    let mut o = Owner(Box::new(1), vec![1]);
    o.push(o.len() as i32);
    o.len()
}

struct Plain(i32);

// expect: rejected E0614
pub fn case_no_deref() -> i32 {
    let p = Plain(1);
    *p
}
