// H. Rc: writing when there is one owner

use std::rc::Rc;

pub fn case_get_mut() -> i32 {
    let mut a: Rc<i32> = Rc::new(5);
    match Rc::get_mut(&mut a) {
        Some(r) => *r = 6,
        None => {}
    }
    let b: Rc<i32> = Rc::clone(&a);
    let shared: bool = Rc::get_mut(&mut a).is_none();
    if shared { *b } else { 0 }
}

// The value is copied when there is another owner, and only then.
pub fn case_make_mut() -> i32 {
    let mut a: Rc<i32> = Rc::new(1);
    *Rc::make_mut(&mut a) += 1;
    let b: Rc<i32> = Rc::clone(&a);
    *Rc::make_mut(&mut a) += 5;
    *a * 10 + *b
}

pub fn case_try_unwrap() -> i32 {
    let a: Rc<i32> = Rc::new(5);
    let b: Rc<i32> = Rc::clone(&a);
    match Rc::try_unwrap(a) {
        Ok(_) => 0,
        Err(a) => {
            drop(b);
            match Rc::try_unwrap(a) {
                Ok(x) => x,
                Err(_) => 1,
            }
        }
    }
}
