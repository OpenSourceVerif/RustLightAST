// 149. Error Handling / Panic / Implicit Panic: a[10] out of bounds, x / 0, i32::MIN / -1, None.unwrap(), a RefCell borrowed twice
// part: standard library

pub fn case_unwrap_none() -> i32 {
    let o: Option<i32> = None;
    o.unwrap()
}

pub fn case_refcell() -> i32 {
    let r = std::cell::RefCell::new(1);
    let _a = r.borrow_mut();
    let b = r.borrow();
    *b
}
