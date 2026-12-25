// H. pointers into an Rc

use std::rc::Rc;

// expect: ub dangling
pub fn case_last_owner_gone() -> i32 {
    let a: Rc<i32> = Rc::new(5);
    let p: *const i32 = Rc::as_ptr(&a);
    drop(a);
    unsafe { *p }
}

// expect: ub alias
pub fn case_written_while_borrowed() -> i32 {
    let a: Rc<i32> = Rc::new(5);
    let r: &i32 = &*a;
    let p: *mut i32 = Rc::as_ptr(&a) as *mut i32;
    unsafe {
        *p = 6;
    }
    *r
}

// The count is too small by one, so the first drop frees the value.
// expect: ub dangling
pub fn case_count_too_small() -> i32 {
    let a: Rc<i32> = Rc::new(5);
    let b: Rc<i32> = Rc::clone(&a);
    unsafe {
        Rc::decrement_strong_count(Rc::as_ptr(&a));
    }
    drop(b);
    let x: i32 = *a;
    std::mem::forget(a);
    x
}
