// L. `Pin`: values that may not move

use std::marker::PhantomPinned;
use std::pin::Pin;

struct Pinned {
    n: i32,
    _pin: PhantomPinned,
}

// expect: rejected E0277
pub fn case_new() -> i32 {
    let mut x = PhantomPinned;
    let p = Pin::new(&mut x);
    1
}

// expect: rejected E0277
pub fn case_get_mut() -> i32 {
    let mut b = Box::pin(Pinned { n: 1, _pin: PhantomPinned });
    b.as_mut().get_mut().n = 2;
    b.n
}

// expect: rejected E0277
pub fn case_into_inner() -> i32 {
    let b = Box::pin(Pinned { n: 1, _pin: PhantomPinned });
    Pin::into_inner(b).n
}

// expect: rejected E0277
pub fn case_option() -> i32 {
    let mut x = Some([Pinned { n: 1, _pin: PhantomPinned }]);
    let p = Pin::new(&mut x);
    1
}

// expect: rejected E0133
pub fn case_unsafe() -> i32 {
    let mut x = 1;
    *Pin::new_unchecked(&mut x)
}
