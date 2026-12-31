// A `Weak` that is dropped twice frees the block.
use std::mem::ManuallyDrop;

use std::rc::{Rc, Weak};

// expect: ub dangling
pub fn case_value_after_it() -> u32 {
    let a: Rc<u32> = Rc::new(1);
    unsafe {
        let mut w: ManuallyDrop<Weak<u32>> = ManuallyDrop::new(Rc::downgrade(&a));
        ManuallyDrop::drop(&mut w);
        ManuallyDrop::drop(&mut w);
    }
    *a
}

// expect: ub dangling
pub fn case_only_the_drop_after_it() -> u32 {
    let a: Rc<u32> = Rc::new(1);
    unsafe {
        let mut w: ManuallyDrop<Weak<u32>> = ManuallyDrop::new(Rc::downgrade(&a));
        ManuallyDrop::drop(&mut w);
        ManuallyDrop::drop(&mut w);
    }
    1
}
