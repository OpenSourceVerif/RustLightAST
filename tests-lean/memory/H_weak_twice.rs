// Dropping a `Weak` twice is right if another one was forgotten.
use std::mem::ManuallyDrop;

use std::rc::{Rc, Weak};

pub fn case_with_another_weak() -> u32 {
    let a: Rc<u32> = Rc::new(1);
    let w2: Weak<u32> = Rc::downgrade(&a);
    unsafe {
        let mut w: ManuallyDrop<Weak<u32>> = ManuallyDrop::new(Rc::downgrade(&a));
        ManuallyDrop::drop(&mut w);
        ManuallyDrop::drop(&mut w);
        std::mem::forget(w2);
    }
    *a
}
