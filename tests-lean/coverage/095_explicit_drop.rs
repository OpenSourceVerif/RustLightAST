// 095. Ownership & Drop / Drop / Explicit Drop & Forget: drop(x), std::mem::forget(x), ManuallyDrop<T>

use std::rc::Rc;

pub fn case_drop() -> usize {
    let a = Rc::new(1);
    let b = a.clone();
    drop(b);
    Rc::strong_count(&a)
}

pub fn case_forget() -> usize {
    let a = Rc::new(1);
    let b = a.clone();
    std::mem::forget(b);
    Rc::strong_count(&a)
}

pub fn case_manually_drop() -> i32 {
    let mut m = std::mem::ManuallyDrop::new(Box::new(4));
    **m += 1;
    let n = **m;
    unsafe { std::mem::ManuallyDrop::drop(&mut m) };
    n
}
