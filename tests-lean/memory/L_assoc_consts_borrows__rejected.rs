// L. References to associated constants that end too early
use std::cell::Cell;

struct S;
impl S {
    const LIST: Vec<i32> = Vec::new();
    const CELL: Cell<i32> = Cell::new(1);
}

// expect: rejected E0716
pub fn case_with_a_drop() -> usize {
    let r: &'static Vec<i32> = &S::LIST;
    r.len()
}

// expect: rejected E0716
pub fn case_with_a_cell() -> i32 {
    let r: &'static Cell<i32> = &S::CELL;
    r.get()
}

trait Tr {
    const NONE: Option<Vec<i32>>;
}
impl Tr for S {
    const NONE: Option<Vec<i32>> = None;
}

// The value of the constant of a trait does not count, only its type.
// expect: rejected E0716
pub fn case_of_a_trait() -> bool {
    let r: &'static Option<Vec<i32>> = &S::NONE;
    r.is_none()
}
