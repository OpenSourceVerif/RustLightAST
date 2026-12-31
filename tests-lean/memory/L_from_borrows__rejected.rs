// L. `T::from(x)` and `x.into()`: moves and borrows

use std::ptr::NonNull;
use std::rc::Rc;

// expect: rejected E0382
pub fn case_moved() -> usize {
    let v = vec![1, 2];
    let r: Rc<[i32]> = v.into();
    r.len() + v.len()
}

// expect: rejected E0382
pub fn case_moved_by_path() -> usize {
    let v = vec![1, 2];
    let r: Rc<[i32]> = Rc::from(v);
    r.len() + v.len()
}

// expect: rejected E0505
pub fn case_borrowed() -> i32 {
    let v = vec![1, 2];
    let first = &v[0];
    let b: Box<[i32]> = v.into();
    *first + b[0]
}

// expect: rejected E0597
pub fn case_reference_inside() -> i32 {
    let r: Rc<[&i32]>;
    {
        let x = 3;
        r = vec![&x].into();
    }
    *r[0]
}
