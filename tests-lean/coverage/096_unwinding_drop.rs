// 096. Ownership & Drop / Drop / Drop During Unwinding: locals are dropped while a panic unwinds the stack

use std::rc::Rc;

pub fn case_unwind() -> usize {
    let a = Rc::new(1);
    let b = a.clone();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
        let _keep = b;
        panic!("unwind");
    }));
    Rc::strong_count(&a) * 10 + r.is_err() as usize
}
