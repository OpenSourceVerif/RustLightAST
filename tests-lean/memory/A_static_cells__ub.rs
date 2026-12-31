// A static that is not `mut` is written beside its cells.
use std::sync::atomic::{AtomicI32, Ordering};

struct Both { n: i32, c: AtomicI32 }

static X: Both = Both { n: 1, c: AtomicI32::new(2) };

static P: (i32, AtomicI32) = (0, AtomicI32::new(1));

// expect: ub alias
pub fn case_write_beside_the_cell() -> i32 {
    let p = &raw const X.n;
    unsafe { p.cast_mut().write(4); }
    X.n
}

// expect: ub alias
pub fn case_write_all() -> i32 {
    let p = &raw const P;
    unsafe { p.cast_mut().write((1, AtomicI32::new(0))); }
    1
}
