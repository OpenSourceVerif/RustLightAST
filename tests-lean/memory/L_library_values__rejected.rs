// L. `Discriminant` and `OnceCell`: types

use std::cell::OnceCell;
use std::mem::discriminant;

enum A {
    X,
}

enum B {
    X,
}

// expect: rejected E0308
pub fn case_two_enums() -> bool {
    discriminant(&A::X) == discriminant(&B::X)
}

// expect: rejected E0369
pub fn case_order() -> bool {
    discriminant(&A::X) < discriminant(&A::X)
}

// expect: rejected E0308
pub fn case_once_cell() -> i32 {
    let o: OnceCell<i32> = OnceCell::new();
    *o.get_or_init(|| "a")
}
