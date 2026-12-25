// 090. Ownership & Drop / Drop / Scope-End Drop: { let b = Box::new(1); } (freed at })
// part: counted

use std::rc::Rc;

pub fn case_count() -> usize {
    let a = Rc::new(1);
    let n = {
        let _b = a.clone();
        Rc::strong_count(&a)
    };
    n * 10 + Rc::strong_count(&a)
}
