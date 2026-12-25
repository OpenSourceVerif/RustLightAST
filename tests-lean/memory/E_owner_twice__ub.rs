// E. values with two owners

use std::mem::ManuallyDrop;
use std::ptr;

// expect: ub free
pub fn case_read_and_keep() -> i32 {
    let a: Box<i32> = Box::new(5);
    let b: Box<i32> = unsafe { ptr::read(&a) };
    *a + *b
}

// expect: ub free
pub fn case_drop_in_place_and_keep() {
    let mut a: Box<i32> = Box::new(5);
    unsafe {
        ptr::drop_in_place(&raw mut a);
    }
}

// expect: ub free
pub fn case_manually_dropped_twice() {
    let mut a: ManuallyDrop<Box<i32>> = ManuallyDrop::new(Box::new(5));
    unsafe {
        ManuallyDrop::drop(&mut a);
        ManuallyDrop::drop(&mut a);
    }
}

// expect: ub dangling
pub fn case_read_after_manual_drop() -> i32 {
    let mut a: ManuallyDrop<Box<i32>> = ManuallyDrop::new(Box::new(5));
    let p: *const i32 = &raw const **a;
    unsafe {
        ManuallyDrop::drop(&mut a);
        *p
    }
}
