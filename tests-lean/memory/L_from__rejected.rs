// L. `T::from(x)` and `x.into()` without an implementation, or without the type that is wanted

use std::rc::Rc;

// expect: rejected E0308
pub fn case_reference_to_an_array() -> i32 {
    let a = [1, 2, 3];
    let r: Rc<[i32]> = Rc::from(&a);
    r[0]
}

struct Plain(i32);

// expect: rejected E0308
pub fn case_without_clone() -> i32 {
    let a = [Plain(1), Plain(2)];
    let r: Rc<[Plain]> = Rc::from(&a[..]);
    r[0].0
}

// expect: rejected E0282
pub fn case_two_types() -> i32 {
    let r = Rc::from(vec![1]);
    r[0]
}

// expect: rejected E0277
pub fn case_larger_number() -> i32 {
    3i64.into()
}

// expect: rejected E0277
pub fn case_number_with_another_sign() -> i32 {
    i32::from(3u32)
}

// expect: rejected E0277
pub fn case_usize() -> usize {
    let a: usize = 3u32.into();
    a
}

// expect: rejected E0283
pub fn case_no_type() -> i32 {
    let a = 3i32.into();
    4
}

// expect: rejected E0277
pub fn case_no_implementation() -> i32 {
    let v: Vec<i32> = 3i32.into();
    v[0]
}
