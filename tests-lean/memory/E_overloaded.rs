// Places behind `Deref::deref` and `Index::index`: these make new references
use std::cell::Cell;

use std::mem::ManuallyDrop;

use std::rc::Rc;

// expect: u32 5
pub fn case_vec_other() -> u32 {
    let mut m: Vec<u32> = vec![5, 6];
    let q: *mut u32 = &raw mut m[0];
    m[1] = 6;
    unsafe { *q }
}

// expect: u32 5
pub fn case_vec_range() -> u32 {
    let mut m: Vec<u32> = vec![5, 6];
    let q: *mut [u32] = &raw mut m[0..1];
    m[1] = 6;
    unsafe { (*q)[0] }
}

// expect: u32 5
pub fn case_slice_range() -> u32 {
    let mut m: [u32; 2] = [5, 6];
    let q: *mut [u32] = &raw mut m[0..1];
    m[1] = 6;
    unsafe { (*q)[0] }
}

// expect: u32 6
pub fn case_box() -> u32 {
    let mut m: Box<u32> = Box::new(5);
    let q: *mut u32 = &raw mut *m;
    *m = 6;
    unsafe { *q }
}

// expect: u32 6
pub fn case_manual_box() -> u32 {
    let mut m: ManuallyDrop<Box<u32>> = ManuallyDrop::new(Box::new(5));
    let q: *mut u32 = &raw mut **m;
    unsafe { *q = 3; }
    **m = 6;
    let r: u32 = unsafe { *q };
    unsafe { ManuallyDrop::drop(&mut m); }
    r
}

// expect: u32 6
pub fn case_rc_cell() -> u32 {
    let m: Rc<Cell<u32>> = Rc::new(Cell::new(5));
    let q: *const Cell<u32> = &raw const *m;
    unsafe { *(q as *mut u32) = 6; }
    m.get()
}
