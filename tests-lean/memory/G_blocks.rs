// `Box`, `Vec` and `Rc` of values without bytes, and what is in front of the value of an `Rc`. What is in a `ManuallyDrop`
// is not borrowed again by a move.
use std::mem::ManuallyDrop;

use std::rc::Rc;

struct Loud;

impl Drop for Loud { fn drop(&mut self) {} }

pub fn case_unit_box_twice() -> i32 {
    let p: *mut () = Box::into_raw(Box::new(()));
    unsafe { drop(Box::from_raw(p)); drop(Box::from_raw(p)); }
    1
}

pub fn case_unit_box_copied() -> i32 {
    let b: Box<()> = Box::new(());
    unsafe { let c: Box<()> = std::ptr::read(&b); drop(b); drop(c); }
    1
}

pub fn case_box_of_a_local() -> i32 {
    let mut u: () = ();
    unsafe { drop(Box::from_raw(&raw mut u)); }
    2
}

pub fn case_leaked_unit() -> i32 {
    let _p: *mut () = Box::into_raw(Box::new(()));
    3
}

pub fn case_unit_boxes_equal() -> bool {
    let p: *mut () = Box::into_raw(Box::new(()));
    let q: *mut () = Box::into_raw(Box::new(()));
    p == q
}

pub fn case_unit_rcs_differ() -> bool {
    let a: Rc<()> = Rc::new(());
    let b: Rc<()> = Rc::new(());
    Rc::as_ptr(&a) == Rc::as_ptr(&b)
}

pub fn case_rc_alignment() -> usize {
    let a: Rc<u8> = Rc::new(1);
    Rc::as_ptr(&a) as usize % 8
}

pub fn case_wide_read_of_rc_bytes() -> u32 {
    let a: Rc<[u8; 4]> = Rc::new([1, 2, 3, 4]);
    unsafe { *(Rc::as_ptr(&a) as *const u32) }
}

pub fn case_units_capacity() -> bool {
    let v: Vec<()> = vec![(), ()];
    v.capacity() == usize::MAX
}

pub fn case_units_from_raw() -> usize {
    let mut v: Vec<()> = vec![(), (), ()];
    let p: *mut () = v.as_mut_ptr();
    let n: usize = v.len();
    let c: usize = v.capacity();
    std::mem::forget(v);
    let w: Vec<()> = unsafe { Vec::from_raw_parts(p, n, c) };
    w.len()
}

pub fn case_empty_vec_pointer() -> bool {
    let v: Vec<u64> = Vec::new();
    v.as_ptr() as usize == 8
}

pub fn case_loud_box_round_trip() -> i32 {
    let p: *mut Loud = Box::into_raw(Box::new(Loud));
    unsafe { drop(Box::from_raw(p)); }
    4
}

pub fn case_dropped_box_moved() -> i32 {
    let mut b: ManuallyDrop<Box<i32>> = ManuallyDrop::new(Box::new(1));
    unsafe { ManuallyDrop::drop(&mut b); }
    let c: ManuallyDrop<Box<i32>> = b;
    let _d: ManuallyDrop<Box<i32>> = c;
    1
}

pub fn case_moved_box() -> i32 {
    let mut m: ManuallyDrop<Box<i32>> = ManuallyDrop::new(Box::new(1));
    let p: *mut i32 = &raw mut **m;
    let mut n: ManuallyDrop<Box<i32>> = m;
    unsafe {
        **n = 3;
        let r: i32 = *p;
        ManuallyDrop::drop(&mut n);
        r
    }
}
