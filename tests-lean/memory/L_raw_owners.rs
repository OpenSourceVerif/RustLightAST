// A `Vec` or an `Rc` from a pointer that does not own all of a block, or has another type
use std::alloc::{alloc, Layout};

use std::cell::Cell;

use std::mem::{self, MaybeUninit, ManuallyDrop};

use std::rc::Rc;

// expect: u32 3
pub fn case_vec_of_a_shared_reference_read() -> u32 {
    let v: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(vec![1, 2]);
    let r: &[u32] = &v[..];
    let w: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(unsafe { Vec::from_raw_parts(r.as_ptr() as *mut u32, 2, 2) });
    w[0] + w[1]
}

// expect: u32 1
pub fn case_rc_from_as_ptr() -> u32 {
    let a: Rc<u32> = Rc::new(1);
    let r: *const u32 = Rc::as_ptr(&a);
    unsafe { let b: Rc<u32> = Rc::from_raw(r); mem::forget(Rc::clone(&b)); mem::forget(b); }
    *a
}

// expect: u32 1
pub fn case_rc_from_cell_reference() -> u32 {
    let a: Rc<Cell<u32>> = Rc::new(Cell::new(1));
    let r: &Cell<u32> = &*a;
    unsafe { let b: Rc<Cell<u32>> = Rc::from_raw(r); mem::forget(Rc::clone(&b)); mem::forget(b); }
    a.get()
}

// expect: u32 3
pub fn case_vec_wrong_capacity_forgotten() -> u32 {
    let mut v: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(vec![1, 2, 3]);
    let w: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(unsafe { Vec::from_raw_parts(v.as_mut_ptr(), 2, 2) });
    w[0] + w[1]
}

// expect: u32 5
pub fn case_vec_part_of_block() -> u32 {
    let mut v: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(vec![1, 2, 3]);
    let w: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(unsafe { Vec::from_raw_parts(v.as_mut_ptr().add(1), 2, 2) });
    w[0] + w[1]
}

// expect: u32 6
pub fn case_vec_on_stack() -> u32 {
    let mut a: [u32; 3] = [1, 2, 3];
    let w: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(unsafe { Vec::from_raw_parts(a.as_mut_ptr(), 3, 3) });
    w[0] + w[1] + w[2]
}

// expect: u32 33
pub fn case_vec_of_boxes_erased() -> u32 {
    let v: Vec<Box<u32>> = vec![Box::new(11), Box::new(22)];
    let mut v: ManuallyDrop<Vec<Box<u32>>> = ManuallyDrop::new(v);
    let e: Vec<usize> = unsafe { Vec::from_raw_parts(v.as_mut_ptr() as *mut usize, v.len(), v.capacity()) };
    let mut e: ManuallyDrop<Vec<usize>> = ManuallyDrop::new(e);
    let w: Vec<Box<u32>> = unsafe { Vec::from_raw_parts(e.as_mut_ptr() as *mut Box<u32>, 2, 2) };
    *w[0] + *w[1]
}

// expect: u32 9
pub fn case_vec_uninit_boxes() -> u32 {
    let mut v: Vec<MaybeUninit<Box<u32>>> = Vec::with_capacity(2);
    v.push(MaybeUninit::new(Box::new(4)));
    v.push(MaybeUninit::new(Box::new(5)));
    let mut v: ManuallyDrop<Vec<MaybeUninit<Box<u32>>>> = ManuallyDrop::new(v);
    let mut w: Vec<Box<u32>> = unsafe { Vec::from_raw_parts(v.as_mut_ptr() as *mut Box<u32>, 2, v.capacity()) };
    w.push(Box::new(1));
    *w[0] + *w[1]
}

// expect: u32 8
pub fn case_rc_uninit_box() -> u32 {
    let mut b: Rc<MaybeUninit<Box<u32>>> = Rc::new(MaybeUninit::uninit());
    Rc::get_mut(&mut b).unwrap().write(Box::new(3));
    let c: Rc<Box<u32>> = unsafe { Rc::from_raw(Rc::into_raw(b) as *const Box<u32>) };
    let d: Rc<Box<u32>> = Rc::clone(&c);
    **c + **d + Rc::strong_count(&d) as u32
}

// expect: u32 6
pub fn case_rc_weak_other_type() -> u32 {
    let b: Rc<u32> = Rc::new(3);
    let c: Rc<[u16; 2]> = unsafe { Rc::from_raw(Rc::into_raw(b) as *const [u16; 2]) };
    let w: std::rc::Weak<[u16; 2]> = Rc::downgrade(&c);
    let d: Rc<[u16; 2]> = w.upgrade().unwrap();
    d[0] as u32 + c[0] as u32
}
