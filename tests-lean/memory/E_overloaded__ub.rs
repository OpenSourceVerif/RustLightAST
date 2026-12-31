// Places behind `Deref::deref` and `Index::index`: a pointer made from one ends when the next is written through
use std::cell::Cell;

use std::mem::ManuallyDrop;

use std::rc::Rc;

// expect: ub alias
pub fn case_manual() -> u32 {
    let mut m: ManuallyDrop<u32> = ManuallyDrop::new(5);
    let q: *mut u32 = &raw mut *m;
    *m = 6;
    unsafe { *q }
}

// expect: ub alias
pub fn case_vec() -> u32 {
    let mut m: Vec<u32> = vec![5, 6];
    let q: *mut u32 = &raw mut m[0];
    m[0] = 6;
    unsafe { *q }
}

// expect: ub alias
pub fn case_slice_range_write() -> u32 {
    let mut m: [u32; 2] = [5, 6];
    let q: *mut [u32] = &raw mut m[0..1];
    m[0] = 6;
    unsafe { (*q)[0] }
}

// expect: ub alias
pub fn case_vec_field() -> u32 {
    let mut m: Vec<(u32, u32)> = vec![(5, 6)];
    let q: *mut u32 = &raw mut m[0].0;
    m[0].0 = 7;
    unsafe { *q }
}

// expect: ub alias
pub fn case_ref_mut() -> u32 {
    let c: std::cell::RefCell<u32> = std::cell::RefCell::new(5);
    let mut m: std::cell::RefMut<'_, u32> = c.borrow_mut();
    let q: *mut u32 = &raw mut *m;
    *m = 6;
    unsafe { *q }
}

// expect: ub alias
pub fn case_rc_read_only() -> u32 {
    let m: Rc<u32> = Rc::new(5);
    let q: *const u32 = &raw const *m;
    unsafe { *(q as *mut u32) = 6; }
    *m
}

// expect: ub alias
pub fn case_shared_vec() -> u32 {
    let m: Vec<u32> = vec![5, 6];
    let q: *const u32 = &raw const m[0];
    unsafe { *(q as *mut u32) = 6; }
    m[0]
}

// expect: ub alias
pub fn case_shared_manual() -> u32 {
    let m: ManuallyDrop<u32> = ManuallyDrop::new(5);
    let q: *const u32 = &raw const *m;
    unsafe { *(q as *mut u32) = 6; }
    *m
}
