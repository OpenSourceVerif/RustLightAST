// An owner is dropped twice.
use std::mem::ManuallyDrop;

use std::rc::Rc;

// expect: ub free
pub fn case_box() -> u32 {
    unsafe {
        let mut b: ManuallyDrop<Box<u32>> = ManuallyDrop::new(Box::new(3));
        ManuallyDrop::drop(&mut b);
        ManuallyDrop::drop(&mut b);
        1
    }
}

// expect: ub dangling
pub fn case_vec() -> u32 {
    unsafe {
        let mut b: ManuallyDrop<Vec<u32>> = ManuallyDrop::new(vec![1, 2]);
        ManuallyDrop::drop(&mut b);
        ManuallyDrop::drop(&mut b);
        1
    }
}

// expect: ub dangling
pub fn case_rc() -> u32 {
    unsafe {
        let mut b: ManuallyDrop<Rc<u32>> = ManuallyDrop::new(Rc::new(1));
        ManuallyDrop::drop(&mut b);
        ManuallyDrop::drop(&mut b);
        1
    }
}
