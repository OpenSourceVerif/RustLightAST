// 090. Ownership & Drop / Drop / Scope-End Drop: { let b = Box::new(1); } (freed at })

use std::rc::Rc;

pub fn case_scope() -> i32 {
    let mut n = 0;
    {
        let b = Box::new(1);
        n += *b;
    }
    n
}

pub fn case_temporaries() -> i32 {
    let x = *Box::new(4) + *Box::new(5);
    x
}

pub fn case_shared() -> i32 {
    let a = Rc::new(Box::new(6));
    {
        let b = a.clone();
        let _ = **b;
    }
    **a
}
