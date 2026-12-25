// 159. Standard Library / Smart Pointer / Rc<T> & Weak<T>: Rc::new(x), Rc::clone(&a), Rc::strong_count(&a), Rc::downgrade(&a)

use std::rc::Rc;

pub fn case_shared() -> i32 {
    let a = Rc::new(Box::new(5));
    let b = a.clone();
    let c = (b.clone(), 1);
    drop_first(a);
    **b * 10 + **c.0 + c.1
}

fn drop_first(r: Rc<Box<i32>>) -> i32 {
    **r
}
