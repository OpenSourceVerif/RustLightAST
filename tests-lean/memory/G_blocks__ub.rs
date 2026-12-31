// Blocks of `Rc` and of `Box` are not the same; moved references.
use std::rc::Rc;

use std::mem::ManuallyDrop;

use std::alloc::{Layout, dealloc};

// expect: ub free
pub fn case_box_of_rc() -> u64 {
    let p: *const u64 = Rc::into_raw(Rc::new(5));
    unsafe { *Box::from_raw(p as *mut u64) }
}

// expect: ub free
pub fn case_dealloc_rc() -> u64 {
    let p: *const u64 = Rc::into_raw(Rc::new(5));
    unsafe { dealloc(p as *mut u8, Layout::new::<u64>()); }
    0
}

// expect: ub bounds
pub fn case_rc_of_box() -> u64 {
    let p: *mut u64 = Box::into_raw(Box::new(5));
    unsafe { let r: Rc<u64> = Rc::from_raw(p); *r }
}

// expect: ub bounds
pub fn case_behind_rc_of_unit() -> u8 {
    let r: Rc<()> = Rc::new(());
    unsafe { *(Rc::as_ptr(&r) as *const u8) }
}

// expect: ub alias
pub fn case_moved_reference() -> i32 {
    let mut x: i32 = 1;
    let p: *mut i32 = &raw mut x;
    let m: ManuallyDrop<&mut i32> = ManuallyDrop::new(unsafe { &mut *p });
    unsafe { *p = 2; }
    let n: ManuallyDrop<&mut i32> = m;
    **n
}
