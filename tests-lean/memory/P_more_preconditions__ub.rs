// Functions of the library that are called although what they ask for does not hold, and owners made twice
use std::mem::ManuallyDrop;

use std::rc::{Rc, Weak};

// expect: ub other
pub fn case_vec_length_over_capacity() -> u32 {
    let mut v: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(vec![1, 2, 3]);
    let w: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(unsafe { Vec::from_raw_parts(v.as_mut_ptr(), 3, 2) });
    w.len() as u32
}

// expect: ub other
pub fn case_split_at_unchecked() -> u32 {
    let a: [u32; 3] = [1, 2, 3];
    let (x, _y): (&[u32], &[u32]) = unsafe { a.split_at_unchecked(4) };
    x.len() as u32
}

// expect: ub other
pub fn case_split_at_mut_unchecked() -> u32 {
    let mut a: [u32; 3] = [1, 2, 3];
    let (x, _y): (&mut [u32], &mut [u32]) = unsafe { a.split_at_mut_unchecked(4) };
    x.len() as u32
}

// expect: ub other
pub fn case_unwrap_unchecked() -> u32 {
    let a: Option<u32> = None;
    unsafe { a.unwrap_unchecked() }
}

// expect: ub bounds
pub fn case_from_raw_parts_too_long() -> u32 {
    let a: [u32; 3] = [1, 2, 3];
    unsafe { std::slice::from_raw_parts(a.as_ptr(), 4).len() as u32 }
}

// expect: ub free
pub fn case_vec_of_shorter_block() -> u32 {
    let mut v: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(vec![1, 2, 3]);
    let mut w: Vec<u32> = unsafe { Vec::from_raw_parts(v.as_mut_ptr(), 3, 4) };
    w[0] = 4;
    w[0]
}

// expect: ub dangling
pub fn case_rc_from_raw_twice() -> u32 {
    let a: Rc<u32> = Rc::new(3);
    let p: *const u32 = Rc::into_raw(a);
    let b: Rc<u32> = unsafe { Rc::from_raw(p) };
    let x: u32 = *b;
    drop(b);
    let c: Rc<u32> = unsafe { Rc::from_raw(p) };
    drop(c);
    x
}

// expect: ub bounds
pub fn case_rc_from_box() -> u32 {
    let p: *mut u32 = Box::into_raw(Box::new(3));
    let c: Rc<u32> = unsafe { Rc::from_raw(p) };
    *c
}

// expect: ub dangling
pub fn case_weak_after_value() -> u32 {
    let a: Rc<u32> = Rc::new(3);
    let w: Weak<u32> = Rc::downgrade(&a);
    let p: *const u32 = w.as_ptr();
    drop(a);
    drop(w);
    unsafe { *p }
}
